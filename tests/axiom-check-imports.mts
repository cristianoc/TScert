#!/usr/bin/env node
/*
 * lean/Verification/Tests/AxiomCheck.lean checks every safe declaration of the
 * modules it imports. This check enforces that it imports every other module
 * under Verification. Lake replays a module whose imports are unchanged, so a
 * module added without its import is caught here, where nothing is replayed.
 */
import { readdirSync, readFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";

const ROOT = resolve(import.meta.dirname, "../lean");
const CHECK = "Verification.Tests.AxiomCheck";

function modules(dir: string): string[] {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) return modules(path);
    if (!entry.name.endsWith(".lean")) return [];
    return [relative(ROOT, path).slice(0, -".lean".length).split("/").join(".")];
  });
}

function imports(module: string): Set<string> {
  const text = readFileSync(join(ROOT, ...module.split(".")) + ".lean", "utf8");
  return new Set([...text.matchAll(/^(?:(?:public|meta)\s+)*import\s+all\s+(\S+)/gm)].map((m) => m[1] ?? ""));
}

const library = modules(join(ROOT, "Verification")).filter((module) => module !== CHECK);
const imported = imports(CHECK);
const missing = library.filter((module) => !imported.has(module));
if (missing.length > 0) {
  process.stderr.write(`${CHECK} does not \`import all\` ${missing.length} module(s) of Verification:\n`);
  for (const module of missing) process.stderr.write(`  ${module}\n`);
  process.exit(1);
}
process.stdout.write(`${CHECK} imports all ${library.length} other modules of Verification\n`);
