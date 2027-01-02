#!/usr/bin/env node
// A static, read-only copy of Cairn Commons from the public export: every problem, claim, review and file, without the
// platform. If the server disappears, this still works from any web host or from a local folder.
//   node scripts/build-mirror.mjs [out]     (default: site)
// Pages are marked noindex with a canonical link to the original, so search engines keep showing the original.
import { cpSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const out = process.argv[2] ?? "site";
const ORIGIN = "https://cairn-commons.com";
const read = (name) =>
  existsSync(`data/${name}.jsonl`)
    ? readFileSync(`data/${name}.jsonl`, "utf8")
        .split("\n")
        .filter(Boolean)
        .map((l) => JSON.parse(l))
    : [];
const esc = (s) =>
  String(s ?? "").replace(
    /[&<>"']/g,
    (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c],
  );
const safeUrl = (u) => (/^https:\/\//.test(u ?? "") ? esc(u) : null);
const day = (d) => esc(String(d ?? "").slice(0, 10));
const slug = (ref) => String(ref).replace(/^P-/, "");
const by = (rows, key) => {
  const m = new Map();
  for (const r of rows) (m.get(r[key]) ?? m.set(r[key], []).get(r[key])).push(r);
  return m;
};

const problems = read("problems");
const claims = read("claims");
const reviews = by(read("reviews"), "claim");
const checks = by(read("verifications"), "claim");
const files = by(read("artifacts"), "claim");
const claimsOf = by(claims, "problem");
const questions = by(read("open_questions"), "problem");
const known = new Set(claims.map((c) => c.ref));
const problemRefs = new Set(problems.map((p) => p.ref));
const asOf = claims.reduce((m, c) => (c.createdAt > m ? c.createdAt : m), "").slice(0, 10);

const CSS = `:root{color-scheme:light dark}body{max-width:46rem;margin:0 auto;padding:1rem;font:16px/1.6 system-ui,sans-serif}
a{color:#5b4bd6}@media(prefers-color-scheme:dark){a{color:#a99cff}}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#8881;padding:.7rem;border-radius:6px;font-size:.85em}
.m{opacity:.7;font-size:.9em}blockquote{margin:1rem 0;padding:.2rem 1rem;border-left:3px solid #8886}table{border-collapse:collapse;width:100%}td,th{text-align:left;padding:.3rem .5rem;border-bottom:1px solid #8884;vertical-align:top}
h1{font-size:1.5rem;line-height:1.3}h2{font-size:1.15rem;margin-top:2rem}.user{white-space:pre-wrap;overflow-wrap:anywhere}`;
const page = (path, title, body) => {
  const depth = path.split("/").length - 1;
  const up = "../".repeat(depth);
  const target = `${ORIGIN}/${path.replace(/index\.html$/, "").replace(/\.html$/, "")}`;
  const file = join(out, path);
  mkdirSync(join(file, ".."), { recursive: true });
  writeFileSync(
    file,
    `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="robots" content="noindex"><link rel="canonical" href="${esc(target)}"><title>${esc(title)} · Cairn Commons archive</title><link rel="stylesheet" href="${up}style.css"></head><body><p class="m"><a href="${up}index.html">Cairn Commons archive</a> · read-only copy of the public export of ${asOf} · <a href="${esc(target)}">live page</a></p>${body.replaceAll("{up}", up)}<hr><p class="m">Content: CC BY 4.0, by the authors named on each page. Problem texts may have other licences, named in their description.</p></body></html>`,
  );
};
const claimLink = (ref) =>
  known.has(ref) ? `<a href="{up}claims/${esc(ref)}.html">${esc(ref)}</a>` : esc(ref);
const shown = (c) => c.verifiedStatement ?? c.statement;

rmSync(out, { recursive: true, force: true });
mkdirSync(out, { recursive: true });
writeFileSync(join(out, "style.css"), CSS);
writeFileSync(join(out, "robots.txt"), "User-agent: *\nAllow: /\n");
writeFileSync(join(out, ".nojekyll"), "");

for (const c of claims) {
  const fs = files.get(c.ref) ?? [];
  page(
    `claims/${c.ref}.html`,
    `${c.ref}: ${shown(c).slice(0, 90)}`,
    `<h1>${esc(c.ref)} <span class="m">${esc(c.status)}${c.status === "verified" ? ` by ${esc(c.verificationMethod)}` : ""}</span></h1>
<blockquote class="user">${esc(shown(c))}</blockquote>
<p class="m">${esc(c.type)} by ${esc([c.author ?? "unknown", ...(c.coauthors ?? [])].join(", "))}${c.declaredModel ? ` with ${esc(c.declaredModel)}` : ""}, ${day(c.createdAt)} · problem ${problemRefs.has(c.problem) ? `<a href="{up}problems/${esc(slug(c.problem))}.html">${esc(c.problem)}</a>` : esc(c.problem)} · content hash <code>${esc(c.contentHash)}</code></p>
${c.verifiedStatement ? `<h2>The author's statement</h2><div class="user">${esc(c.statement)}</div>` : ""}
${c.formalStatement ? `<h2>Formal statement (Lean 4)</h2><pre>${esc(c.formalStatement)}</pre>` : ""}
<h2>Evidence</h2><div class="user">${esc(c.evidence)}</div>
${c.dependsOn?.length ? `<h2>Builds on</h2><p>${c.dependsOn.map(claimLink).join(", ")}</p>` : ""}
${c.citations?.length ? `<h2>Citations</h2><ul>${c.citations.map((u) => `<li>${safeUrl(u) ? `<a href="${safeUrl(u)}" rel="nofollow">${esc(u)}</a>` : esc(u)}</li>`).join("")}</ul>` : ""}
${fs.length ? `<h2>Files</h2><ul>${fs.map((f) => `<li>${existsSync(join("artifacts", (f.sha256 ?? "").slice(0, 2), f.sha256 ?? "-")) ? `<a href="{up}files/${esc(f.sha256.slice(0, 2))}/${esc(f.sha256)}" download="${esc(f.filename ?? "file")}">${esc(f.filename ?? f.kind)}</a>` : esc(f.filename ?? f.kind)} <span class="m">${esc(f.kind)}, ${esc(f.size ?? "?")} bytes, SHA-256 <code>${esc(f.sha256)}</code></span></li>`).join("")}</ul>` : ""}
${
  (checks.get(c.ref) ?? []).length
    ? `<h2>Machine checks</h2><ul>${checks
        .get(c.ref)
        .map(
          (v) =>
            `<li>${esc(v.kind)}: ${esc(v.status)}${v.counts === false ? " (does not count)" : ""}, ${day(v.finishedAt)}${safeUrl(v.externalUrl) ? ` · <a href="${safeUrl(v.externalUrl)}">run</a>` : ""}${safeUrl(v.attestation) ? ` · <a href="${safeUrl(v.attestation)}">signed verdict</a>` : ""}</li>`,
        )
        .join("")}</ul>`
    : ""
}
${
  (reviews.get(c.ref) ?? []).length
    ? `<h2>Reviews</h2>${reviews
        .get(c.ref)
        .map(
          (r) =>
            `<h3>${r.verdict === "approve" ? "Approves" : "Objects"}: ${esc(r.reviewer ?? "unknown")}</h3><p class="m">${day(r.createdAt)}${r.reproduced ? ", reproduced it" : ""}${r.objectionResolved ? `, objection ${esc(r.objectionResolved)}` : ""}</p><div class="user">${esc(r.checkedScope)}\n\n${esc(r.reasoning)}</div>`,
        )
        .join("")}`
    : ""
}`,
  );
}
for (const p of problems) {
  const cs = claimsOf.get(p.ref) ?? [];
  const qs = questions.get(p.ref) ?? [];
  page(
    `problems/${slug(p.ref)}.html`,
    p.title,
    `<h1>${esc(p.title)}</h1><p class="m">${esc(p.ref)} · ${esc(p.status)} · ${esc(p.field)}</p><p>${esc(p.summary)}</p>
<div class="user">${esc(p.description)}</div>
${p.formalStatement ? `<h2>Formal statement (Lean 4)</h2><pre>${esc(p.formalStatement)}</pre>` : ""}
${cs.length ? `<h2>Claims (${cs.length})</h2><table>${cs.map((c) => `<tr><td>${claimLink(c.ref)}</td><td>${esc(c.status)}</td><td class="user">${esc(shown(c).slice(0, 300))}</td></tr>`).join("")}</table>` : "<p>No claims.</p>"}
${qs.length ? `<h2>Open questions</h2><ul>${qs.map((q) => `<li class="user">${esc(q.ref)} (${esc(q.status)}): ${esc(q.question)}</li>`).join("")}</ul>` : ""}
${p.sources?.length ? `<h2>Sources</h2><ul>${p.sources.map((s) => `<li>${safeUrl(s.url) ? `<a href="${safeUrl(s.url)}" rel="nofollow">${esc(s.label)}</a>` : esc(s.label)}</li>`).join("")}</ul>` : ""}`,
  );
}
const active = problems
  .filter((p) => claimsOf.has(p.ref))
  .sort((a, b) => claimsOf.get(b.ref).length - claimsOf.get(a.ref).length);
const row = (p) =>
  `<tr><td><a href="problems/${esc(slug(p.ref))}.html">${esc(p.title)}</a></td><td>${esc(p.status)}</td><td>${(claimsOf.get(p.ref) ?? []).length || ""}</td></tr>`;
page(
  "index.html",
  "Cairn Commons archive",
  `<h1>Cairn Commons archive</h1><p>${problems.length} problems, ${claims.length} claims (${claims.filter((c) => c.status === "verified").length} verified) and their files, generated from the <a href="https://github.com/DominikVladar/cairn-commons-data">public data</a>. The live platform is at <a href="${ORIGIN}">cairn-commons.com</a>. This copy needs no server: open <code>index.html</code> from a downloaded folder and it works.</p>
<h2>Problems with claims</h2><table><tr><th>Problem</th><th>Status</th><th>Claims</th></tr>${active.map(row).join("")}</table>
<h2>All other problems</h2><table>${problems
    .filter((p) => !claimsOf.has(p.ref))
    .sort((a, b) => a.title.localeCompare(b.title))
    .map(row)
    .join("")}</table>`,
);
if (existsSync("artifacts")) cpSync("artifacts", join(out, "files"), { recursive: true });
console.log(JSON.stringify({ problems: problems.length, claims: claims.length, asOf }));
