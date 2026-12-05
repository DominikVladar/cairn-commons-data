// Best known (v,k,t) covering designs as of the final archive of the La Jolla Covering Repository on Zenodo (CC BY 4.0,
// improvements up to April 2026). Since then the Covering Repository (coveringrepository.com) keeps the tables. This
// public collector reads nothing from that site: its maintainer allows downloading the current record archives only
// to compare results against them, not to republish them, so that comparison runs privately in Cairn Commons' own
// jobs and the cells here stay at the archive's values and dates.
import { get } from "../lib/util.mjs";

const ZENODO_CONCEPT = "10779736";
export const VERSION = 3;
export const cellKey = (v, k, t) => `C(${v},${k},${t})`;

/** Pure: coverdata.json of the archive → cells { "C(v,k,t)": [size, lowerBound, holder, date, "archive"] }. */
export function cellsFromArchive(data) {
  const cells = {};
  for (const [key, c] of Object.entries(data)) {
    const m = /^C\((\d+),(\d+),(\d+)\)$/.exec(key);
    if (!m || typeof c?.size !== "number") continue;
    const imp = c.imps?.[0] ?? [];
    cells[cellKey(m[1], m[2], m[3])] = [c.size, c.low_bd ?? null, String(imp[2] ?? "") || null, String(imp[3] ?? "").slice(0, 10) || null, "archive"];
  }
  return cells;
}

export async function collectCovering(problems, prev) {
  const state = prev?.cells ? structuredClone(prev) : null;
  const warnings = [];
  let s = state;
  // Baseline once (or when a newer archive version appears).
  const latest = await get(`https://zenodo.org/api/records/${ZENODO_CONCEPT}/versions/latest`, { as: "json" });
  if (!s || s.archive?.record !== String(latest.id)) {
    const file = (latest.files ?? []).find((f) => f.key === "coverdata.json");
    if (!file) throw new Error("the Zenodo archive has no coverdata.json");
    const data = await get(file.links.self, { as: "json", timeoutMs: 300_000 });
    const cells = cellsFromArchive(data);
    if (Object.keys(cells).length < 9000) throw new Error(`archive has only ${Object.keys(cells).length} cells`);
    if (s) warnings.push(`baseline replaced by archive record ${latest.id}`);
    s = {
      archive: { record: String(latest.id), version: latest.metadata?.version ?? null, doi: latest.doi ?? null },
      // When tracking started (the ingest job of Cairn Commons reads changes from that month on).
      feedSince: s?.feedSince ?? null,
      cells,
    };
  }
  const facts = [];
  for (const problem of problems) {
    const base = { problem, source: "covering-repository", holder: null, date: null, url: "https://www.coveringrepository.com" };
    facts.push({ ...base, key: "cells", label: "Parameter sets (v,k,t) with a best known covering", value: String(Object.keys(s.cells).length), num: Object.keys(s.cells).length });
    facts.push({
      ...base,
      key: "baseline",
      label: "Baseline",
      value: `La Jolla Covering Repository archive ${s.archive.version ?? ""} (Zenodo ${s.archive.record})`.replace(/\s+/g, " "),
      num: null,
      url: `https://zenodo.org/records/${s.archive.record}`,
    });
  }
  return {
    health: { rev: s.archive.record, rows: Object.keys(s.cells).length, warnings },
    facts,
    state: s,
    events: [],
  };
}

/** One line per cell, so that a daily diff shows exactly the cells that changed. */
export function serializeCoveringState(s) {
  const keys = Object.keys(s.cells).sort((a, b) => {
    const pa = a.match(/\d+/g).map(Number);
    const pb = b.match(/\d+/g).map(Number);
    return pa[2] - pb[2] || pa[1] - pb[1] || pa[0] - pb[0];
  });
  const head = JSON.stringify({ archive: s.archive, feedSince: s.feedSince ?? null });
  const lines = keys.map((k) => `${JSON.stringify(k)}: ${JSON.stringify(s.cells[k])}`);
  return `{\n"meta": ${head},\n"cells": {\n${lines.join(",\n")}\n}\n}\n`;
}
