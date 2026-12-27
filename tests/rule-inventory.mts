/**
 * Rule signature snapshot check, backed directly by `verifier --export rules catalog`
 * (the Lean kernel declarations).
 *
 * `dev/generated-sections.mts --check` keeps `docs/RULES.md` and
 * `docs/REQUEST-PROTOCOL.md` synchronized with the Lean declarations. This check
 * adds a signature snapshot (`tests/rule-inventory.snap`) over every
 * rule-bearing inductive (`HasTyWith`, `Rule`, `CallArrow`, `ArrowCert`,
 * `StepEvidence`) so a changed premise, conclusion, or certificate field
 * produces a diff prompting prose review; regenerate with `UPDATE_EXPECT=1`.
 */
import { readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { present } from "../tools/files.mts";
import {
  loadRuleCatalog,
  type CatalogInductiveRule,
  type CatalogOverloadHelper,
  type CatalogOverloadRule,
} from "../tools/rule-catalog.mts";

const ROOT = resolve(import.meta.dirname, "..");
const VERIFIER = join(ROOT, "lean/.lake/build/bin/verifier");
const SNAP = join(ROOT, "tests", "rule-inventory.snap");

function formatRuleSig(r: CatalogInductiveRule): string {
  const parts: string[] = [r.name];
  if (r.fields.length > 0) {
    parts.push(r.fields.map((f) => `(${f.name} : ${f.type})`).join(" "));
  }
  if (r.premises.length > 0 || r.conclusion !== "") {
    parts.push(":", [...r.premises, r.conclusion].filter((s) => s !== "").join(" → "));
  }
  return `  ${parts.join(" ")}`;
}

function formatOverloadSig(r: CatalogOverloadRule): string {
  const base = `  ${r.rank}. ${r.name} [${r.implementations.join(", ")}]`;
  if (r.conclusion === "") return base;
  const formal = [...r.premises, r.conclusion].filter((s) => s !== "").join(" → ");
  return `${base} : ${formal}`;
}

function formatOverloadHelperSig(h: CatalogOverloadHelper): string {
  const op = h.isConst ? "=" : "≜";
  return `  [${h.group}] ${h.lhs} ${op} ${h.rhs}`;
}

const cat = loadRuleCatalog(VERIFIER);
const families: readonly [string, readonly CatalogInductiveRule[]][] = [
  ["HasTyWith", cat.typing],
  ["Rule", cat.evidence],
  ["CallArrow", cat.arrow],
  ["ArrowCert", cat.arrowCert],
  ["StepEvidence", cat.step],
];

const overloadGroups: [string, CatalogOverloadRule[]][] = [];
for (const r of cat.overload) {
  const title = r.inductive.split(".").slice(-2).join(".");
  const existing = overloadGroups.find(([t]) => t === title);
  if (existing !== undefined) existing[1].push(r);
  else overloadGroups.push([title, [r]]);
}

const sections: string[] = [
  ...families.map(([title, rules]) => `${title}\n${rules.map(formatRuleSig).join("\n")}`),
  ...overloadGroups.map(([title, rules]) => `${title}\n${rules.map(formatOverloadSig).join("\n")}`),
  `OverloadHelpers\n${cat.overloadHelpers.map(formatOverloadHelperSig).join("\n")}`,
];
const snapshot = sections.join("\n\n") + "\n";

const total =
  families.reduce((n, [, rs]) => n + rs.length, 0) +
  overloadGroups.reduce((n, [, rs]) => n + rs.length, 0) +
  cat.overloadHelpers.length;
const inductiveCount = families.length + overloadGroups.length;

if (process.env.UPDATE_EXPECT === "1") {
  writeFileSync(SNAP, snapshot);
  console.log(`rule-inventory: wrote ${total} signatures to tests/rule-inventory.snap`);
} else if (!present(SNAP)) {
  process.stderr.write("rule-inventory: tests/rule-inventory.snap does not exist; regenerate with UPDATE_EXPECT=1\n");
  process.exitCode = 1;
} else if (readFileSync(SNAP, "utf8") !== snapshot) {
  process.stderr.write("rule-inventory: tests/rule-inventory.snap is stale: a rule's signature changed, so re-read its prose (UPDATE_EXPECT=1)\n");
  process.exitCode = 1;
} else {
  console.log(`rule-inventory: ${total} signatures across ${inductiveCount} inductives + ${cat.overloadHelpers.length} helpers match tests/rule-inventory.snap`);
}
