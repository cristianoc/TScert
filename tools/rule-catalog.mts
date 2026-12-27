/** Zero-dependency decoder and lookup helpers for the verifier's compile-time
 * rule catalog (`verifier --export rules catalog`), shared by CLI `--rule` /
 * `--rules` (`pipeline/inspect-cli.mts`), documentation generation
 * (`dev/generated-sections.mts`), and signature snapshots
 * (`tests/rule-inventory.mts`). */
import { spawnSync } from "node:child_process";

export type CatalogField = { name: string; type: string };

export type CatalogInductiveRule = {
  family: string;
  inductive: string;
  name: string;
  declaration: string;
  soundness: string;
  doc: string;
  params: CatalogField[];
  fields: CatalogField[];
  premises: string[];
  conclusion: string;
};

export type CatalogArithRule = {
  family: "arithmetic";
  name: string;
  declaration: string;
  display: string;
  operation: string;
  evidence: { kind: "proved"; proof: string } | { kind: "assumed"; contracts: string[] };
  lemmas: string[];
  variables: { var: string; role: string; sort: string }[];
  constant: string | null;
  premises: string[];
  conclusion: string[];
  atoms: string[];
  effect: string[];
  allocates: boolean;
};

export type CatalogCertLink = {
  evidence: string;
  typing?: string;
  derived?: string;
  note: string;
};

export type CatalogOverloadRule = {
  family: "overload";
  group: string;
  groupTitle: string;
  inductive: string;
  orderDef: string;
  dispatcher: string;
  rank: number;
  name: string;
  declaration: string;
  trust: string;
  implementations: string[];
  premises: string[];
  conclusion: string;
  doc: string;
};

export type CatalogOverloadHelper = {
  group: string;
  name: string;
  declaration: string;
  lhs: string;
  rhs: string;
  isConst: boolean;
  doc: string;
};

export type RuleCatalog = {
  typing: CatalogInductiveRule[];
  evidence: CatalogInductiveRule[];
  arrow: CatalogInductiveRule[];
  arrowCert: CatalogInductiveRule[];
  step: CatalogInductiveRule[];
  certLinks: CatalogCertLink[];
  overload: CatalogOverloadRule[];
  overloadHelpers: CatalogOverloadHelper[];
  arithmetic: CatalogArithRule[];
  arithmeticMarkdown: string;
};

function isObj(v: unknown): v is Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function strField(o: Record<string, unknown>, k: string): string {
  const v = o[k];
  return typeof v === "string" ? v : "";
}

function optStrField(o: Record<string, unknown>, k: string): string | null {
  const v = o[k];
  return typeof v === "string" ? v : null;
}

function boolField(o: Record<string, unknown>, k: string): boolean {
  return o[k] === true;
}

function arrField(o: Record<string, unknown>, k: string): unknown[] {
  const v = o[k];
  return Array.isArray(v) ? v : [];
}

function strArrField(o: Record<string, unknown>, k: string): string[] {
  return arrField(o, k).filter((x): x is string => typeof x === "string");
}

function decodeCatalogFields(raw: readonly unknown[]): CatalogField[] {
  const out: CatalogField[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({ name: strField(item, "name"), type: strField(item, "type") });
  }
  return out;
}

function decodeInductiveRules(raw: readonly unknown[]): CatalogInductiveRule[] {
  const out: CatalogInductiveRule[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      family: strField(item, "family"),
      inductive: strField(item, "inductive"),
      name: strField(item, "name"),
      declaration: strField(item, "declaration"),
      soundness: strField(item, "soundness"),
      doc: strField(item, "doc"),
      params: decodeCatalogFields(arrField(item, "params")),
      fields: decodeCatalogFields(arrField(item, "fields")),
      premises: strArrField(item, "premises"),
      conclusion: strField(item, "conclusion"),
    });
  }
  return out;
}

function decodeCertLinks(raw: readonly unknown[]): CatalogCertLink[] {
  const out: CatalogCertLink[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    const typing = optStrField(item, "typing");
    const derived = optStrField(item, "derived");
    const link: CatalogCertLink = {
      evidence: strField(item, "evidence"),
      note: strField(item, "note"),
    };
    if (typing !== null) link.typing = typing;
    if (derived !== null) link.derived = derived;
    out.push(link);
  }
  return out;
}

function decodeArithRules(raw: readonly unknown[]): CatalogArithRule[] {
  const out: CatalogArithRule[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    const evRaw = item["evidence"];
    const evidence: CatalogArithRule["evidence"] =
      isObj(evRaw) && strField(evRaw, "kind") === "proved"
        ? { kind: "proved", proof: strField(evRaw, "proof") }
        : { kind: "assumed", contracts: isObj(evRaw) ? strArrField(evRaw, "contracts") : [] };
    const variables: { var: string; role: string; sort: string }[] = [];
    for (const v of arrField(item, "variables")) {
      if (!isObj(v)) continue;
      variables.push({ var: strField(v, "var"), role: strField(v, "role"), sort: strField(v, "sort") });
    }
    out.push({
      family: "arithmetic",
      name: strField(item, "name"),
      declaration: strField(item, "declaration"),
      display: strField(item, "display"),
      operation: strField(item, "operation"),
      evidence,
      lemmas: strArrField(item, "lemmas"),
      variables,
      constant: optStrField(item, "constant"),
      premises: strArrField(item, "premises"),
      conclusion: strArrField(item, "conclusion"),
      atoms: strArrField(item, "atoms"),
      effect: strArrField(item, "effect"),
      allocates: boolField(item, "allocates"),
    });
  }
  return out;
}

function numField(o: Record<string, unknown>, k: string): number {
  const v = o[k];
  return typeof v === "number" ? v : 0;
}

function decodeOverloadRules(raw: readonly unknown[]): CatalogOverloadRule[] {
  const out: CatalogOverloadRule[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      family: "overload",
      group: strField(item, "group"),
      groupTitle: strField(item, "groupTitle"),
      inductive: strField(item, "inductive"),
      orderDef: strField(item, "orderDef"),
      dispatcher: strField(item, "dispatcher"),
      rank: numField(item, "rank"),
      name: strField(item, "name"),
      declaration: strField(item, "declaration"),
      trust: strField(item, "trust"),
      implementations: strArrField(item, "implementations"),
      premises: strArrField(item, "premises"),
      conclusion: strField(item, "conclusion"),
      doc: strField(item, "doc"),
    });
  }
  return out;
}

function decodeOverloadHelpers(raw: readonly unknown[]): CatalogOverloadHelper[] {
  const out: CatalogOverloadHelper[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      group: strField(item, "group"),
      name: strField(item, "name"),
      declaration: strField(item, "declaration"),
      lhs: strField(item, "lhs"),
      rhs: strField(item, "rhs"),
      isConst: boolField(item, "isConst"),
      doc: strField(item, "doc"),
    });
  }
  return out;
}

const ruleCatalogCache = new Map<string, RuleCatalog>();

/** Invoke `verifier --export rules catalog` and decode the complete rule catalog
 * (memoized by `verifierPath` for the lifetime of the process). */
export function loadRuleCatalog(verifierPath: string): RuleCatalog {
  const cached = ruleCatalogCache.get(verifierPath);
  if (cached !== undefined) return cached;
  const res = spawnSync(verifierPath, ["--export", "rules", "catalog"], {
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.status !== 0) {
    throw new Error(`verifier --export rules catalog failed (exit ${res.status ?? -1}): ${(res.stderr || "").trim()}`);
  }
  const parsed: unknown = JSON.parse(res.stdout);
  if (!isObj(parsed)) throw new Error("verifier --export rules catalog did not return a JSON object");
  const catalog: RuleCatalog = {
    typing: decodeInductiveRules(arrField(parsed, "typing")),
    evidence: decodeInductiveRules(arrField(parsed, "evidence")),
    arrow: decodeInductiveRules(arrField(parsed, "arrow")),
    arrowCert: decodeInductiveRules(arrField(parsed, "arrowCert")),
    step: decodeInductiveRules(arrField(parsed, "step")),
    certLinks: decodeCertLinks(arrField(parsed, "certLinks")),
    overload: decodeOverloadRules(arrField(parsed, "overload")),
    overloadHelpers: decodeOverloadHelpers(arrField(parsed, "overloadHelpers")),
    arithmetic: decodeArithRules(arrField(parsed, "arithmetic")),
    arithmeticMarkdown: strField(parsed, "arithmeticMarkdown"),
  };
  ruleCatalogCache.set(verifierPath, catalog);
  return catalog;
}

/** Paired certificate constructors for a `HasTyWith` or `CallArrow` rule, using
 * both 1:1 name matching and the compile-time-verified `certLinks` table. */
export function pairedCertificatesFor(
  cat: RuleCatalog,
  rule: CatalogInductiveRule,
): { cert: CatalogInductiveRule; note?: string }[] {
  if (rule.family === "arrow") {
    const match = cat.arrowCert.find((c) => c.name === rule.name);
    return match !== undefined ? [{ cert: match }] : [];
  }
  if (rule.family !== "typing") return [];
  const evByName = new Map(cat.evidence.map((e) => [e.name, e]));
  const out: { cert: CatalogInductiveRule; note?: string }[] = [];
  const direct = evByName.get(rule.name);
  if (direct !== undefined) out.push({ cert: direct });
  for (const link of cat.certLinks) {
    if (link.typing === rule.name) {
      const ev = evByName.get(link.evidence);
      if (ev !== undefined && !out.some((x) => x.cert.name === ev.name)) {
        out.push({ cert: ev, note: link.note });
      }
    }
  }
  return out;
}
