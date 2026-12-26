#!/usr/bin/env node
// Keeps the files attached to claims next to the export: artifacts/<first two characters>/<sha256>, one copy per
// content. Reads data/artifacts.jsonl, downloads what is missing (slowly: the platform runs on a small budget), checks
// every hash, and removes files that are no longer listed. No dependencies, Node.js 18 or newer.
//   node scripts/fetch-artifacts.mjs [--limit 150]
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

const i = process.argv.indexOf("--limit");
const limit = i > 0 ? Number(process.argv[i + 1]) : 150;
const MAX = 25 * 1024 * 1024;
const pathOf = (sha) => join("artifacts", sha.slice(0, 2), sha);

const listed = new Map();
for (const line of readFileSync("data/artifacts.jsonl", "utf8").split("\n").filter(Boolean)) {
  const a = JSON.parse(line);
  if (/^[0-9a-f]{64}$/.test(a.sha256 ?? "") && a.kind !== "chat_link") listed.set(a.sha256, a);
}
let fetched = 0;
let failed = 0;
let waiting = 0;
for (const [sha, a] of listed) {
  const file = pathOf(sha);
  if (existsSync(file)) continue;
  if (fetched + failed >= limit) {
    waiting++;
    continue;
  }
  try {
    const r = await fetch(a.url, { headers: { "user-agent": "cairn-commons-export" } });
    if (!r.ok) throw new Error(`HTTP ${r.status}`);
    const buf = Buffer.from(await r.arrayBuffer());
    if (buf.length > MAX) throw new Error("larger than 25 MB");
    if (createHash("sha256").update(buf).digest("hex") !== sha) throw new Error("the hash differs");
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(file, buf);
    fetched++;
  } catch (e) {
    failed++;
    console.log(`::warning::${a.claim} ${a.filename} (${sha.slice(0, 12)}): ${e.message}`);
  }
  await new Promise((r) => setTimeout(r, 500));
}
let removed = 0;
if (existsSync("artifacts"))
  for (const d of readdirSync("artifacts"))
    for (const f of readdirSync(join("artifacts", d)))
      if (!listed.has(f)) {
        rmSync(join("artifacts", d, f));
        removed++;
      }
console.log(JSON.stringify({ listed: listed.size, fetched, failed, waiting, removed }));
