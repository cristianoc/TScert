#!/usr/bin/env node
/*
 * Enforces the strictly acyclic architectural layers of lean/Verification/:
 *   0. Verification.Util                (zero non-Util Verification.* imports)
 *   1. Verification.Model.Operational   (untyped JS calculus & CFG machine; zero worlds/types/footprints)
 *   2. Verification.Model.Denotational  (step-indexed worlds, safety, type denotations, footprints, framing)
 *   3. Verification.Verifier            (subtyping rules/checkers, fact solvers, single-pass verifier)
 *   4. Verification.Source              (lowering, synthesis, JSON/wire codecs, CLI claims)
 *   5. Verification.Tests               (axiom check & unit tests)
 *
 * No module in layer k may import any module in layer > k.
 */
import { readdirSync, readFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";

const ROOT = resolve(import.meta.dirname, "../lean");

const LAYERS: readonly { prefix: string; rank: number }[] = [
  { prefix: "Verification.Util.", rank: 0 },
  { prefix: "Verification.Model.Operational.", rank: 1 },
  { prefix: "Verification.Model.Denotational.", rank: 2 },
  { prefix: "Verification.Verifier.", rank: 3 },
  { prefix: "Verification.Source.", rank: 4 },
  { prefix: "Verification.Tests.", rank: 5 },
];

function layerOf(mod: string): { prefix: string; rank: number } | undefined {
  return LAYERS.find((entry) => mod.startsWith(entry.prefix));
}

function collectModules(dir: string): string[] {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) return collectModules(path);
    if (!entry.name.endsWith(".lean")) return [];
    return [relative(ROOT, path).slice(0, -".lean".length).split("/").join(".")];
  });
}

function stripLeanComments(source: string): string {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  while (i < source.length) {
    const a = source[i];
    const b = source[i + 1];
    if (blockDepth > 0) {
      if (a === "/" && b === "-") {
        blockDepth++;
        i += 2;
      } else if (a === "-" && b === "/") {
        blockDepth--;
        out += " ";
        i += 2;
      } else {
        i++;
      }
      continue;
    }
    if (a === "/" && b === "-") {
      blockDepth = 1;
      i += 2;
      continue;
    }
    if (a === "-" && b === "-") {
      while (i < source.length && source[i] !== "\n") i++;
      continue;
    }
    out += a;
    i++;
  }
  return out;
}

function importsOf(mod: string): string[] {
  const tokens = stripLeanComments(readFileSync(join(ROOT, ...mod.split(".")) + ".lean", "utf8"))
    .trimStart()
    .split(/\s+/)
    .filter((t) => t.length > 0);
  const found: string[] = [];
  let i = 0;
  if (tokens[i] === "module") i++;
  if (tokens[i] === "prelude") i++;
  while (i < tokens.length) {
    while (tokens[i] === "public" || tokens[i] === "meta") i++;
    if (tokens[i] !== "import") break;
    i++;
    if (tokens[i] === "all") i++;
    const target = tokens[i];
    if (target === undefined) break;
    if (target.startsWith("Verification.")) found.push(target);
    i++;
  }
  return found;
}

const modules = collectModules(join(ROOT, "Verification")).sort();
const violations: string[] = [];
const counts = new Map<string, number>();

for (const mod of modules) {
  const srcLayer = layerOf(mod);
  if (!srcLayer) {
    violations.push(`${mod}: does not belong to any declared Verification layer`);
    continue;
  }
  counts.set(srcLayer.prefix, (counts.get(srcLayer.prefix) ?? 0) + 1);
  for (const imp of importsOf(mod)) {
    const dstLayer = layerOf(imp);
    if (!dstLayer) {
      violations.push(`${mod} -> ${imp}: imported module outside declared Verification layers`);
      continue;
    }
    if (dstLayer.rank > srcLayer.rank) {
      violations.push(`${mod} (layer ${srcLayer.rank}) -> ${imp} (layer ${dstLayer.rank})`);
    }
  }
}

if (violations.length > 0) {
  process.stderr.write(`Layer boundary violations (${violations.length}):\n`);
  for (const v of violations) process.stderr.write(`  ${v}\n`);
  process.exit(1);
}

const summary = LAYERS.map((l) => `${l.prefix.slice("Verification.".length, -1)}=${counts.get(l.prefix) ?? 0}`).join(
  ", ",
);
process.stdout.write(`Layer boundaries: ${modules.length} modules clean (${summary})\n`);
