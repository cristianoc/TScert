// Progressive human-readable CLI inspection for TScert (`docs/drafts/cli-inspection.md`):
//   --explain / --human           per-unit verdict, effects, and deterministic work summary
//   --lang / --help-calculus      reference card of the lowered core calculus
//   --fn <a,b> / --select <a,b>   focus checking and dumps on named function(s)
//   -dlowering                    source-level execution CFG & operand evaluation plans
//   -dcalculus                    lowered core calculus (Tm + Continuation + live slots + TS spans)
//   -dfacts                       per-node facts gained/dropped, implications, dead edges, refusal node
//   -deffects                     published interfaces, frames/effects, ensures, guards, callee assumptions
//   -dwork                        deterministic UnitWork operation counts alongside CPU time
//   -dcontracts                   external/library/host contracts relied on by the verdict
//   -dall / --dump=a,b            composable combinations of the sections above
// Pure presentation and orchestration; carries no soundness authority.
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import type { Json } from "../tools/calculus.mts";
import { decodeFlowDocument, type BindingPlan, type ExecutionOperation, type ExecutionPlan } from "../tools/source-flow.mts";
import { readInvocationLog, type AttemptRecord, type UnitWork } from "./stages.mts";

export type DumpSection = "lowering" | "calculus" | "facts" | "effects" | "work" | "contracts";

export const allDumpSections: readonly DumpSection[] = [
  "lowering",
  "calculus",
  "facts",
  "effects",
  "work",
  "contracts",
];

export type ParsedCliInspect = {
  explain: boolean;
  json: boolean;
  lang: boolean;
  color: "auto" | "always" | "never";
  select: string[] | null;
  dumps: Set<DumpSection>;
  contractsFormat: "text" | "ts" | null;
  rest: string[];
  error: string | null;
};

const dumpNameMap: Readonly<Record<string, readonly DumpSection[]>> = {
  lowering: ["lowering"],
  calculus: ["calculus"],
  lambda: ["calculus"],
  facts: ["facts"],
  implications: ["facts"],
  effects: ["effects"],
  work: ["work"],
  ops: ["work"],
  contracts: ["contracts"],
  all: allDumpSections,
};

/** Parse progressive inspection flags (`--explain`, `--lang`, `--fn`, `-d*`,
 * `--dump=...`, `--json`, `--color`, `--no-color`) while leaving all existing
 * CLI flags untouched. */
export function parseInspectArgs(rawArgs: readonly string[]): ParsedCliInspect {
  let explain = false;
  let json = false;
  let lang = false;
  let color: "auto" | "always" | "never" = "auto";
  let select: string[] | null = null;
  const dumps = new Set<DumpSection>();
  let contractsFormat: "text" | "ts" | null = null;
  const rest: string[] = [];

  for (let i = 0; i < rawArgs.length; i++) {
    const arg = rawArgs[i];
    if (arg === undefined) continue;
    if (arg === "--explain" || arg === "--human") {
      explain = true;
    } else if (arg === "--json") {
      json = true;
    } else if (arg === "--lang" || arg === "--help-calculus") {
      lang = true;
    } else if (arg === "--color" || arg === "--color=always") {
      color = "always";
    } else if (arg === "--no-color" || arg === "--color=never") {
      color = "never";
    } else if (arg === "--color=auto") {
      color = "auto";
    } else if (arg === "--fn" || arg === "--select") {
      const next = rawArgs[i + 1];
      if (next === undefined || next.startsWith("-")) {
        return { explain, json, lang, color, select, dumps, contractsFormat, rest, error: `${arg} expects a comma-separated list of function names` };
      }
      const names = next.split(",").map((s) => s.trim()).filter((s) => s !== "");
      select = select === null ? names : [...select, ...names];
      i++;
    } else if (arg.startsWith("--fn=") || arg.startsWith("--select=")) {
      const value = arg.slice(arg.indexOf("=") + 1);
      const names = value.split(",").map((s) => s.trim()).filter((s) => s !== "");
      select = select === null ? names : [...select, ...names];
    } else if (arg === "--contracts") {
      contractsFormat = "text";
      rest.push(arg);
    } else if (arg === "--contracts=ts") {
      contractsFormat = "ts";
      rest.push(arg);
    } else if (arg === "-dcontracts") {
      dumps.add("contracts");
      if (contractsFormat === null) contractsFormat = "text";
    } else if (arg.startsWith("-d") && arg.length > 2) {
      const key = arg.slice(2);
      const mapped = dumpNameMap[key];
      if (mapped === undefined) {
        return { explain, json, lang, color, select, dumps, contractsFormat, rest, error: `unknown dump flag '${arg}' (expected -dlowering, -dcalculus, -dfacts, -deffects, -dwork, -dcontracts, -dall)` };
      }
      for (const s of mapped) dumps.add(s);
      if (mapped.includes("contracts") && contractsFormat === null) contractsFormat = "text";
    } else if (arg.startsWith("--dump=")) {
      const items = arg.slice("--dump=".length).split(",").map((s) => s.trim()).filter((s) => s !== "");
      if (items.length === 0) {
        return { explain, json, lang, color, select, dumps, contractsFormat, rest, error: "--dump= expects at least one section (lowering,calculus,facts,effects,work,contracts,all)" };
      }
      for (const item of items) {
        const mapped = dumpNameMap[item];
        if (mapped === undefined) {
          return { explain, json, lang, color, select, dumps, contractsFormat, rest, error: `unknown --dump section '${item}' (expected lowering, calculus, facts, effects, work, contracts, all)` };
        }
        for (const s of mapped) dumps.add(s);
        if (mapped.includes("contracts") && contractsFormat === null) contractsFormat = "text";
      }
    } else {
      rest.push(arg);
    }
  }

  return { explain, json, lang, color, select, dumps, contractsFormat, rest, error: null };
}

/** Whether ANSI color escapes should be emitted for human-readable output. */
export function shouldColorize(parsed: ParsedCliInspect): boolean {
  if (parsed.color === "always") return true;
  if (parsed.color === "never") return false;
  if (process.env["NO_COLOR"] !== undefined && process.env["NO_COLOR"] !== "") return false;
  const force = process.env["FORCE_COLOR"];
  if (force !== undefined && force !== "" && force !== "0") return true;
  return process.stdout.isTTY === true && process.env["TERM"] !== "dumb";
}

/** Whether the CLI invocation requests Lean's read-only `inspect-unit` pass. */
export function needsUnitInspection(parsed: ParsedCliInspect): boolean {
  return parsed.explain || parsed.dumps.has("calculus") || parsed.dumps.has("facts") || parsed.dumps.has("effects");
}

/** Whether the CLI should print human-readable output instead of default JSON. */
export function wantsHumanOutput(parsed: ParsedCliInspect): boolean {
  return !parsed.json && (parsed.explain || parsed.dumps.size > 0);
}

/** Reference card for `--lang` / `--help-calculus` explaining the lowered core calculus. */
export function calculusLanguageReference(): string {
  return [
    "TScert Lowered Core Calculus Reference (`-dcalculus`, `-dfacts`, `-deffects`)",
    "===========================================================================",
    "",
    "TScert lowers each TypeScript function into an explicit control-flow graph of",
    "core calculus nodes (`ControlFlow.Node`), then verifies every node in a single",
    "proved Lean pass (`SinglePass`) over normalized types, heap facts, and frames.",
    "",
    "1. Slots, Nodes & Value Names",
    "   #i           Context slot i (aligned with `#i:varName` from the TS source map).",
    "   nL           CFG node ID L (entry marked `▸`, jump targets `→ nL`, `yes → nA`).",
    "   vK           SSA-like value name K created by the walk; facts are stated over vK.",
    "   vK@entry     Value of name vK at function entry (used in `@ensures` and framing).",
    "",
    "2. Core Calculus Terms (`Tm`)",
    "   null | undefined | true | false | 42 | \"s\" | 1n | sym(id)",
    "                Closed literal values.",
    "   { k: e, … }  Fresh object literal; `merge(a, b)` for object spread / assign.",
    "   [e1, …]      Fresh array literal; `...a` for spread.",
    "   a.k          Property read; `a[k]` dynamic index read; `a.k := v` property write.",
    "   a[i]         Checked dense/typed-array element read; `a[i] := v` element write.",
    "   len(a)       Array or typed-array length (`a.length`).",
    "   f.call(r, …) Function or method call with explicit receiver `r`; `new f(…)` construct.",
    "   test(T, e)   Runtime tag/value test (e.g. `===\"k0\"`, `===null`, `typeof===string`).",
    "   (a op b)     Primitive arithmetic / comparison / bitwise operator (`+`, `<`, `===`, …).",
    "   throw e      Explicit throw (transfers to the node's `handler → nH` if present).",
    "   goto[N]      Nested closure / lambda execution graph of N calculus nodes.",
    "",
    "3. Node Continuations (`Continuation`)",
    "   return                       Exit function normally with the node's value.",
    "   → nJ                         Evaluate for effect, continue at node nJ.",
    "   bind → nJ                    Push node result as a new slot and continue at nJ.",
    "   yes → nA, no → nB            Branch on boolean result (with `bind;` when saved).",
    "   bind; test T: yes → nA, no → nB",
    "                                Branch on runtime tag test `T`, narrowing on each edge.",
    "   handler → nH                 Exceptional edge when the step may throw.",
    "   nJ[i0, i1, …]                Target slot remapping (dropping dead slots / loop merges).",
    "",
    "4. Facts & Implications (`-dfacts`)",
    "   + / -                        Facts gained / dropped by executing this node.",
    "   v1 < len(v0), v1 ≤ v2        Linear arithmetic & array-bounds inequalities.",
    "   int(vK), index(vK)           Safe-integer and non-negative array-index proofs.",
    "   [if vC] F / [unless vC] F    Conditional fact: F holds when boolean vC is true / false.",
    "   ⇒ if vTest: vTarget : T      Type-predicate / guard implication carried along edges.",
    "   v0.f ∈ S / cell v0.f ∈ S     Known field or mutable-cell value sets.",
    "   apart(vA.p, vB.q)            Heap-separation / non-aliasing proof between paths.",
    "   [pruned/unreachable]         CFG edge whose narrowed context is unsatisfiable.",
    "",
    "5. Effects & Frames (`-deffects`)",
    "   pure ({})                    No observable heap or spine mutations.",
    "   values / spines / views      Closed class footprints (`keep`, `scalar`, `grow`, `any`).",
    "   Effects<P, T>                Stated frame `P` (e.g. `\"c.i\": \"scalar\"`, `\"xs[*]\": \"any\"`).",
    "   certified / stated / sameFile / ordinary",
    "                                How each callee's effect & `@ensures` were assumed.",
    "",
    "6. Deterministic Work (`-dwork`)",
    "   heartbeats                   Deterministic Lean runtime heartbeats (0% noise across runs).",
    "   steps (runs)                 CFG node visits across SinglePass graph runs (e.g. `22 (1×)`).",
    "   subtype (core, fast%)        Total subtype queries `S <: T`, how many entered the recursive",
    "                                core solver (`core`), and % resolved on the fast path (`fast%`).",
    "   narrow / prop / elab / rows  Union-narrow slices, proposal passes, elaborations, RowTable rows.",
    "",
    "Try: tscert file.ts --explain -dcalculus -dfacts -dwork",
    "     tscert file.ts --fn myFunc -dall",
    "",
  ].join("\n");
}

// ── Minimal JSON narrowing helpers (zero `any`, zero `as`, zero `!`) ────────

type Obj = Readonly<Record<string, unknown>>;

function isObj(v: unknown): v is Obj {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function strField(o: Obj, k: string, fallback: string = ""): string {
  const v = o[k];
  return typeof v === "string" ? v : fallback;
}

function optStrField(o: Obj, k: string): string | null {
  const v = o[k];
  return typeof v === "string" ? v : null;
}

function boolField(o: Obj, k: string, fallback: boolean = false): boolean {
  const v = o[k];
  return typeof v === "boolean" ? v : fallback;
}

function numField(o: Obj, k: string, fallback: number = 0): number {
  const v = o[k];
  return typeof v === "number" ? v : fallback;
}

function optNumField(o: Obj, k: string): number | null {
  const v = o[k];
  return typeof v === "number" ? v : null;
}

function arrField(o: Obj, k: string): readonly unknown[] {
  const v = o[k];
  return Array.isArray(v) ? v : [];
}

function strArrField(o: Obj, k: string): string[] {
  const out: string[] = [];
  for (const x of arrField(o, k)) {
    if (typeof x === "string") out.push(x);
  }
  return out;
}

function numArrField(o: Obj, k: string): number[] | null {
  const v = o[k];
  if (!Array.isArray(v)) return null;
  const out: number[] = [];
  for (const x of v) {
    if (typeof x === "number") out.push(x);
  }
  return out;
}

function spanField(o: Obj, k: string): readonly [number, number] | null {
  const v = o[k];
  if (!Array.isArray(v) || v.length !== 2) return null;
  const a = v[0];
  const b = v[1];
  return typeof a === "number" && typeof b === "number" ? [a, b] : null;
}

// ── Source line/snippet helpers ────────────────────────────────────────────

class SourceIndex {
  private readonly lineStarts: number[];
  private readonly source: string;

  constructor(source: string) {
    this.source = source;
    this.lineStarts = [0];
    for (let i = 0; i < source.length; i++) {
      if (source[i] === "\n") this.lineStarts.push(i + 1);
    }
  }

  lineOf(offset: number): number {
    let lo = 0;
    let hi = this.lineStarts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      const start = this.lineStarts[mid] ?? 0;
      if (start <= offset) lo = mid;
      else hi = mid - 1;
    }
    return lo + 1;
  }

  snippet(span: readonly [number, number], maxLen: number = 64): string {
    const raw = this.source.slice(span[0], span[1]).replace(/\s+/g, " ").trim();
    return raw.length > maxLen ? `${raw.slice(0, maxLen)}…` : raw;
  }

  located(span: readonly [number, number], maxLen: number = 60): string {
    return `line ${this.lineOf(span[0])}: ${this.snippet(span, maxLen)}`;
  }
}

function formatCompactCount(n: number): string {
  if (n >= 1_000_000_000) return `${(n / 1_000_000_000).toFixed(2)}G`;
  if (n >= 1_000_000) return `${(n / 1_000_000).toFixed(2)}M`;
  if (n >= 1_000) return `${(n / 1_000).toFixed(1)}k`;
  return String(n);
}

function matchesSelection(unitOrName: string, select: readonly string[] | null): boolean {
  if (select === null || select.length === 0) return true;
  const base = unitOrName.includes("@") ? unitOrName.slice(0, unitOrName.indexOf("@")) : unitOrName;
  return select.includes(unitOrName) || select.includes(base);
}

// ── Decoded inspection types ───────────────────────────────────────────────

type InspectFactData = { kind: string; text: string; conditional: boolean };
type InspectImplData = { test: number; target: number; type: string };
type InspectEdgeData = { source: number; target: string; pushed: boolean; meets: boolean; carried: InspectImplData[] };
type InspectWalkNodeData = {
  id: number;
  term: string;
  continuation: string;
  handler: string | null;
  liveSlots: number[] | null;
  visited: boolean;
  slotsAfter: [number, number][];
  resultType: string | null;
  factsAdded: InspectFactData[];
  factsDropped: InspectFactData[];
  factsAfter: InspectFactData[];
  implies: InspectImplData[];
  bounded: boolean;
  returned: boolean;
};
type InspectWalkData = {
  nodeCount: number;
  visited: number;
  stopNode: number | null;
  stopReason: string | null;
  nodes: InspectWalkNodeData[];
  edges: InspectEdgeData[];
};
type StaticNodeData = {
  id: number;
  term: string;
  continuation: string;
  handler: string | null;
  sourceSpan: readonly [number, number] | null;
  role: string | null;
  slotNames: string[];
};
type StaticCodeData = { index: number; arity: number; start: number; nodes: StaticNodeData[] };
type InspectMemberData = {
  name: string;
  unit: string;
  namePos: readonly [number, number] | null;
  start: number;
  cuts: number[];
  inputs: string[];
  goal: string;
  footprint: string;
  onThrow: boolean;
  fresh: boolean;
  entryIndices: string[];
  ensures: string[];
  assertions: { label: number; facts: string[] }[];
  nodes: StaticNodeData[];
  codes: StaticCodeData[];
  error: string | null;
};
type InspectInterfaceEntry =
  | { kind: "function"; name: string; unit: string; certified: boolean; effect: unknown; ensures: string[]; guard: string | null; rowTableRows: number }
  | { kind: "binding"; name: string; bindingKind: string; ownedCell: boolean };
type InspectCalleeEntry = {
  name: string;
  kind: string;
  unit: string;
  effect: unknown;
  ensures: string[];
  guard: string | null;
  rowTableRows: number;
};
export type UnitInspectionData = {
  unit: string;
  accepted: boolean;
  members: InspectMemberData[];
  interface: InspectInterfaceEntry[];
  callees: InspectCalleeEntry[];
  walks: InspectWalkData[];
  work: UnitWork | null;
  error: string | null;
};

function decodeStaticNodes(raw: readonly unknown[]): StaticNodeData[] {
  const out: StaticNodeData[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      id: numField(item, "id"),
      term: strField(item, "term", "?"),
      continuation: strField(item, "continuation", "?"),
      handler: optStrField(item, "handler"),
      sourceSpan: spanField(item, "sourceSpan"),
      role: optStrField(item, "role"),
      slotNames: strArrField(item, "slotNames"),
    });
  }
  return out;
}

function decodeFacts(raw: readonly unknown[]): InspectFactData[] {
  const out: InspectFactData[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      kind: strField(item, "kind", "index"),
      text: strField(item, "text"),
      conditional: boolField(item, "conditional"),
    });
  }
  return out;
}

function decodeImpls(raw: readonly unknown[]): InspectImplData[] {
  const out: InspectImplData[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    out.push({
      test: numField(item, "test"),
      target: numField(item, "target"),
      type: strField(item, "type"),
    });
  }
  return out;
}

function decodeWork(raw: unknown): UnitWork | null {
  if (!isObj(raw)) return null;
  return {
    heartbeats: numField(raw, "heartbeats"),
    jsonBytesIn: numField(raw, "jsonBytesIn"),
    graphRuns: numField(raw, "graphRuns"),
    graphSteps: numField(raw, "graphSteps"),
    proposalRuns: numField(raw, "proposalRuns"),
    subtypeChecks: numField(raw, "subtypeChecks"),
    subtypeSteps: numField(raw, "subtypeSteps"),
    narrowSlices: numField(raw, "narrowSlices"),
    elaborationRuns: numField(raw, "elaborationRuns"),
    rowTableRows: numField(raw, "rowTableRows"),
  };
}

export function decodeUnitInspections(rawList: readonly unknown[] | undefined): UnitInspectionData[] {
  if (rawList === undefined) return [];
  const out: UnitInspectionData[] = [];
  for (const item of rawList) {
    if (!isObj(item)) continue;
    const err = optStrField(item, "error");
    const members: InspectMemberData[] = [];
    for (const m of arrField(item, "members")) {
      if (!isObj(m)) continue;
      const assertions: { label: number; facts: string[] }[] = [];
      for (const a of arrField(m, "assertions")) {
        if (!isObj(a)) continue;
        assertions.push({ label: numField(a, "label"), facts: strArrField(a, "facts") });
      }
      const codes: StaticCodeData[] = [];
      for (const c of arrField(m, "codes")) {
        if (!isObj(c)) continue;
        codes.push({
          index: numField(c, "index"),
          arity: numField(c, "arity"),
          start: numField(c, "start"),
          nodes: decodeStaticNodes(arrField(c, "nodes")),
        });
      }
      members.push({
        name: strField(m, "name"),
        unit: strField(m, "unit"),
        namePos: spanField(m, "namePos"),
        start: numField(m, "start"),
        cuts: numArrField(m, "cuts") ?? [],
        inputs: strArrField(m, "inputs"),
        goal: strField(m, "goal", "unknown"),
        footprint: strField(m, "footprint", "any"),
        onThrow: boolField(m, "onThrow"),
        fresh: boolField(m, "fresh"),
        entryIndices: strArrField(m, "entryIndices"),
        ensures: strArrField(m, "ensures"),
        assertions,
        nodes: decodeStaticNodes(arrField(m, "nodes")),
        codes,
        error: optStrField(m, "error"),
      });
    }
    const iface: InspectInterfaceEntry[] = [];
    for (const e of arrField(item, "interface")) {
      if (!isObj(e)) continue;
      const kind = strField(e, "kind");
      if (kind === "function") {
        iface.push({
          kind: "function",
          name: strField(e, "name"),
          unit: strField(e, "unit"),
          certified: boolField(e, "certified"),
          effect: e["effect"],
          ensures: strArrField(e, "ensures"),
          guard: optStrField(e, "guard"),
          rowTableRows: numField(e, "rowTableRows"),
        });
      } else if (kind === "binding") {
        iface.push({
          kind: "binding",
          name: strField(e, "name"),
          bindingKind: strField(e, "bindingKind"),
          ownedCell: boolField(e, "ownedCell"),
        });
      }
    }
    const callees: InspectCalleeEntry[] = [];
    for (const c of arrField(item, "callees")) {
      if (!isObj(c)) continue;
      callees.push({
        name: strField(c, "name"),
        kind: strField(c, "kind"),
        unit: strField(c, "unit"),
        effect: c["effect"],
        ensures: strArrField(c, "ensures"),
        guard: optStrField(c, "guard"),
        rowTableRows: numField(c, "rowTableRows"),
      });
    }
    const walks: InspectWalkData[] = [];
    for (const w of arrField(item, "walks")) {
      if (!isObj(w)) continue;
      const nodes: InspectWalkNodeData[] = [];
      for (const n of arrField(w, "nodes")) {
        if (!isObj(n)) continue;
        const slotsAfter: [number, number][] = [];
        for (const pair of arrField(n, "slotsAfter")) {
          if (Array.isArray(pair) && typeof pair[0] === "number" && typeof pair[1] === "number") {
            slotsAfter.push([pair[0], pair[1]]);
          }
        }
        nodes.push({
          id: numField(n, "id"),
          term: strField(n, "term", "?"),
          continuation: strField(n, "continuation", "?"),
          handler: optStrField(n, "handler"),
          liveSlots: numArrField(n, "liveSlots"),
          visited: boolField(n, "visited"),
          slotsAfter,
          resultType: optStrField(n, "resultType"),
          factsAdded: decodeFacts(arrField(n, "factsAdded")),
          factsDropped: decodeFacts(arrField(n, "factsDropped")),
          factsAfter: decodeFacts(arrField(n, "factsAfter")),
          implies: decodeImpls(arrField(n, "implies")),
          bounded: boolField(n, "bounded"),
          returned: boolField(n, "returned"),
        });
      }
      const edges: InspectEdgeData[] = [];
      for (const e of arrField(w, "edges")) {
        if (!isObj(e)) continue;
        edges.push({
          source: numField(e, "source"),
          target: strField(e, "target"),
          pushed: boolField(e, "pushed"),
          meets: boolField(e, "meets", true),
          carried: decodeImpls(arrField(e, "carried")),
        });
      }
      walks.push({
        nodeCount: numField(w, "nodeCount"),
        visited: numField(w, "visited"),
        stopNode: optNumField(w, "stopNode"),
        stopReason: optStrField(w, "stopReason"),
        nodes,
        edges,
      });
    }
    out.push({
      unit: strField(item, "unit"),
      accepted: boolField(item, "accepted"),
      members,
      interface: iface,
      callees,
      walks,
      work: decodeWork(item["work"]),
      error: err,
    });
  }
  return out;
}

// ── Effect JSON formatter ──────────────────────────────────────────────────

function formatRegionJson(raw: unknown): string {
  if (typeof raw === "string") return raw;
  if (!isObj(raw)) return "?";
  if (isObj(raw["cls"])) {
    const c = raw["cls"];
    const kinds: string[] = [];
    if (c["value"] === true) kinds.push("values");
    if (c["array"] === true) kinds.push("arrays");
    if (c["view"] === true) kinds.push("views");
    return kinds.length === 3 ? "all" : kinds.join("+") || "none";
  }
  if (isObj(raw["field"])) {
    const f = raw["field"];
    return `arg${numField(f, "x")}.${strField(f, "key", "?")}`;
  }
  if (isObj(raw["fields"])) return `arg${numField(raw["fields"], "x")}.*`;
  if (isObj(raw["cells"])) return `arg${numField(raw["cells"], "x")}[*]`;
  if (isObj(raw["path"])) {
    const p = raw["path"];
    const fs = strArrField(p, "fields");
    const prefix = fs.length > 0 ? `.${fs.join(".")}` : "";
    return `arg${numField(p, "x")}${prefix}.${strField(p, "key", "?")}`;
  }
  if (isObj(raw["pathFields"])) {
    const p = raw["pathFields"];
    const fs = strArrField(p, "fields");
    return `arg${numField(p, "x")}${fs.length > 0 ? `.${fs.join(".")}` : ""}.*`;
  }
  if (isObj(raw["pathCells"])) {
    const p = raw["pathCells"];
    const fs = strArrField(p, "fields");
    return `arg${numField(p, "x")}${fs.length > 0 ? `.${fs.join(".")}` : ""}[*]`;
  }
  if (isObj(raw["spine"])) {
    const p = raw["spine"];
    const fs = strArrField(p, "fields");
    return `spine(arg${numField(p, "x")}${fs.length > 0 ? `.${fs.join(".")}` : ""})`;
  }
  if (isObj(raw["elemSpines"])) {
    const p = raw["elemSpines"];
    const fs = strArrField(p, "fields");
    return `elemSpines(arg${numField(p, "x")}${fs.length > 0 ? `.${fs.join(".")}` : ""})`;
  }
  if (isObj(raw["viewBuffer"])) {
    const p = raw["viewBuffer"];
    const fs = strArrField(p, "fields");
    return `viewBuffer(arg${numField(p, "x")}${fs.length > 0 ? `.${fs.join(".")}` : ""})`;
  }
  if (isObj(raw["reach"])) {
    const r = raw["reach"];
    return `reach(arg${numField(r, "x")})`;
  }
  return JSON.stringify(raw);
}

function formatFrameEntries(raw: unknown): string {
  if (!Array.isArray(raw) || raw.length === 0) return "pure ({})";
  const entries: string[] = [];
  let allKeep = true;
  let allAny = true;
  let hasValuesAny = false;
  let hasArraysAny = false;
  let hasViewsAny = false;
  for (const item of raw) {
    if (!isObj(item)) continue;
    const region = formatRegionJson(item["region"]);
    const change = strField(item, "change", "any");
    if (region === "all" && change === "any") return "any";
    if (change !== "keep") allKeep = false;
    if (change !== "any") allAny = false;
    if (region === "values" && change === "any") hasValuesAny = true;
    if (region === "arrays" && change === "any") hasArraysAny = true;
    if (region === "views" && change === "any") hasViewsAny = true;
    if (change !== "keep") entries.push(`${region}: ${change}`);
  }
  if (allKeep || entries.length === 0) return "pure ({})";
  if (allAny && hasValuesAny && hasArraysAny && hasViewsAny && entries.length === 3) return "any";
  return `{ ${entries.join(", ")} }`;
}

function extractEnsureTags(raw: unknown): string[] {
  if (!Array.isArray(raw)) return [];
  const tags: string[] = [];
  for (const f of raw) {
    if (!isObj(f)) continue;
    const op = f["operation"];
    if (!isObj(op)) continue;
    const post = op["post"];
    if (!isObj(post)) continue;
    if (post["freshRegion"] !== undefined) tags.push("FreshRegion");
    else if (post["freshObject"] !== undefined) tags.push("FreshObj");
    else if (post["freshArrFields"] !== undefined) tags.push("FreshArrFields");
    else if (post["freshSpine"] !== undefined) tags.push("Fresh");
  }
  return tags;
}

function formatEffectJson(raw: unknown): string {
  if (!isObj(raw)) return "any";
  const parts: string[] = [];
  const spec = raw["spec"];
  if (isObj(spec)) {
    const es = arrField(spec, "entries");
    const dflt = strField(spec, "else", "keep");
    const items: string[] = [];
    for (const e of es) {
      if (!isObj(e)) continue;
      items.push(`${formatRegionJson(e["region"])}: ${strField(e, "change", "any")}`);
    }
    if (items.length === 0 && dflt === "keep") parts.push("spec(pure)");
    else if (dflt === "keep") parts.push(`spec({ ${items.join(", ")} })`);
    else parts.push(`spec({ ${items.join(", ")}${items.length > 0 ? ", " : ""}else: ${dflt} })`);
  }
  const exits = raw["exits"];
  if (isObj(exits)) {
    const normal = exits["normal"];
    const exc = exits["exceptional"];
    let normalStr = "any";
    if (isObj(normal)) {
      normalStr = formatFrameEntries(normal["frame"]);
      if (parts.length === 0 || normalStr !== "any") parts.push(normalStr);
      for (const tag of extractEnsureTags(normal["ensures"])) parts.push(tag);
    }
    if (isObj(exc)) {
      const excStr = formatFrameEntries(exc["frame"]);
      if (excStr !== normalStr) {
        parts.push(`on throw: ${excStr}`);
      }
    } else if (normalStr !== "any") {
      parts.push("on throw: any");
    }
  }
  if (raw["poly"] !== undefined) parts.push("poly");
  if (raw["preservesPublicHeap"] === true) parts.push("preservesPublicHeap");
  else if (raw["preservesPublic"] === true) parts.push("preservesPublic");
  if (raw["noPrivLeak"] === true) parts.push("noPrivLeak");
  return parts.length === 0 ? "any" : parts.join(" · ");
}

// ── Section 1: --explain summary ───────────────────────────────────────────

export type ExplainOutcomeInput = {
  status: string;
  phase: string;
  detail?: string;
  functions?: readonly string[];
  units?: readonly {
    unit: string;
    members: readonly string[];
    status: string;
    phase: string;
    detail: string;
    depends: readonly string[];
  }[];
};

function sumRecordsWork(records: readonly AttemptRecord[]): { total: UnitWork; cpuMs: number; unitCount: number } {
  const total: UnitWork = {
    heartbeats: 0, jsonBytesIn: 0, graphRuns: 0, graphSteps: 0, proposalRuns: 0,
    subtypeChecks: 0, subtypeSteps: 0, narrowSlices: 0, elaborationRuns: 0, rowTableRows: 0,
  };
  let cpuMs = 0;
  let unitCount = 0;
  for (const r of records) {
    if (r.stage !== "unit") continue;
    unitCount++;
    if ("userMs" in r.cpu) cpuMs += r.cpu.userMs + r.cpu.systemMs;
    if (r.work !== undefined) {
      total.heartbeats += r.work.heartbeats;
      total.jsonBytesIn += r.work.jsonBytesIn;
      total.graphRuns += r.work.graphRuns;
      total.graphSteps += r.work.graphSteps;
      total.proposalRuns += r.work.proposalRuns;
      total.subtypeChecks += r.work.subtypeChecks;
      total.subtypeSteps += r.work.subtypeSteps;
      total.narrowSlices += r.work.narrowSlices;
      total.elaborationRuns += r.work.elaborationRuns;
      total.rowTableRows += r.work.rowTableRows;
    }
  }
  return { total, cpuMs: Math.round(cpuMs), unitCount };
}

export function formatExplainSummary(
  sourcePath: string,
  outcome: ExplainOutcomeInput,
  invocationsPath: string | null,
  inspections: readonly UnitInspectionData[],
): string {
  const lines: string[] = [];
  const records = invocationsPath !== null ? safeReadInvocations(invocationsPath) : [];
  const { total, cpuMs, unitCount } = sumRecordsWork(records);
  const icon = outcome.status === "verified" ? "✓" : "✗";
  const units = outcome.units ?? [];
  const workTag = total.heartbeats > 0
    ? ` (${units.length || unitCount} units, ${formatCompactCount(total.heartbeats)} heartbeats, ${cpuMs} ms CPU)`
    : units.length > 0 ? ` (${units.length} units)` : "";
  lines.push(`${icon} ${outcome.status}  ${sourcePath}${workTag}`);

  const inspectByUnit = new Map<string, UnitInspectionData>();
  for (const ins of inspections) inspectByUnit.set(ins.unit, ins);

  if (units.length === 0 && outcome.detail !== undefined && outcome.detail !== "") {
    lines.push(`  [${outcome.phase}] ${outcome.detail.split("\n")[0] ?? outcome.detail}`);
  }

  for (const u of units) {
    const uIcon = u.status === "verified" ? "✓" : "✗";
    const ins = inspectByUnit.get(u.unit);
    const fnIfaces = ins?.interface.filter((e) => e.kind === "function") ?? [];
    const effParts: string[] = [];
    for (const fi of fnIfaces) {
      if (fi.kind !== "function") continue;
      const eff = formatEffectJson(fi.effect);
      const cert = fi.certified ? "certified" : "sameFile";
      const ens = fi.ensures.length > 0 ? `  ensures: ${fi.ensures.join(", ")}` : "";
      const grd = fi.guard !== null ? `  ${fi.guard}` : "";
      effParts.push(`${cert} ${eff}${ens}${grd}`);
    }
    const deps = u.depends.length > 0 ? `  depends: ${u.depends.join(", ")}` : "";
    const meta = effParts.length > 0 ? `  ${effParts.join("; ")}` : "";
    lines.push(`  ${uIcon} ${u.unit}  [${u.status}]${meta}${deps}`);
    if (ins?.work !== null && ins?.work !== undefined) {
      const w = ins.work;
      lines.push(
        `      work: ${formatCompactCount(w.heartbeats)} hb · ` +
        `${w.graphSteps} steps (${w.graphRuns}×) · ` +
        `subtype ${formatSubtypeSummary(w.subtypeSteps, w.subtypeChecks)} · ` +
        `${w.narrowSlices} narrow · ${w.proposalRuns} proposals`,
      );
    }
    if (u.status !== "verified" && u.detail !== "") {
      const firstLines = u.detail.split("\n").slice(0, 3);
      for (const dl of firstLines) lines.push(`      reason: ${dl}`);
    }
  }
  return lines.join("\n") + "\n";
}

function safeReadInvocations(path: string): AttemptRecord[] {
  try {
    return readInvocationLog(path);
  } catch {
    return [];
  }
}

// ── Section 2: -dlowering (source CFG & operand evaluation plans) ──────────

function formatOperation(op: ExecutionOperation, idx: SourceIndex): string {
  switch (op.kind) {
    case "evaluate": {
      const eff = op.effect.kind === "none" ? ""
        : op.effect.kind === "havoc" ? " [havoc]"
        : op.effect.kind === "cellWrite" ? ` [cellWrite ${op.effect.name}]`
        : op.effect.kind === "cellUpdate" ? ` [cellUpdate ${op.effect.name}]`
        : "";
      return `eval ${op.prepared}${eff}`;
    }
    case "methodRead":
      return `methodRead ${op.receiver.name}${op.key ? `[${op.key.name}]` : ""} «${idx.snippet(op.source, 44)}»`;
    case "invokeSaved":
      return `invoke ${op.receiver.name}.${op.method.name}  (${op.prepared})`;
    case "snapshotSpread":
      return `snapshotSpread ${op.value.name} «${idx.snippet(op.source, 44)}»`;
    case "snapshotObject":
      return `snapshotObject ${op.value.name} «${idx.snippet(op.source, 44)}»`;
    case "referenceRead":
      return op.reference.kind === "local"
        ? `read local ${op.reference.name}`
        : `read ${op.reference.receiver.name}${op.reference.key ? `[${op.reference.key.name}]` : ".?"} «${idx.snippet(op.source, 44)}»`;
    case "referenceWrite":
      return op.reference.kind === "local"
        ? `write local ${op.reference.name} := ${op.value.name}`
        : `write ${op.reference.receiver.name}${op.reference.key ? `[${op.reference.key.name}]` : ".?"} := ${op.value.name}`;
    case "updateSaved":
      return `update ${op.previous.name}${op.rhs ? ` with ${op.rhs.name}` : ""} «${idx.snippet(op.source, 44)}»`;
    case "positionRead":
      return `posRead ${op.array.name}[${op.index}]`;
    case "arrayRest":
      return `arrayRest ${op.array.name}[${op.start}..]${op.slice ? " (slice)" : ""}`;
    case "emptyObject":
      return `emptyObject {}`;
    case "addField": {
      const k = typeof op.key === "string" ? op.key : `sym(${op.key.symbol})`;
      return `addField ${op.base.name}.${k} := ${op.value.name}${op.final ? " [final]" : ""}`;
    }
    case "mergeObjects":
      return `merge ${op.left.name} ⊕ ${op.right.name}${op.assign ? " (assign)" : ""}`;
    case "outcome":
      return `outcome(${op.truth})`;
  }
}

function formatPlanLines(plan: ExecutionPlan, idx: SourceIndex, indent: string, out: string[]): void {
  switch (plan.kind) {
    case "atom":
      out.push(`${indent}${formatOperation(plan.operation, idx)}`);
      return;
    case "sequence":
      out.push(`${indent}let ${plan.binding.name} (${plan.binding.role}) =`);
      formatPlanLines(plan.evaluate, idx, indent + "  ", out);
      formatPlanLines(plan.next, idx, indent, out);
      return;
    case "choose":
      out.push(`${indent}if ${plan.test}(${plan.binding.name}) «${idx.snippet(plan.condition, 44)}»:`);
      formatPlanLines(plan.evaluate, idx, indent + "  cond: ", out);
      formatPlanLines(plan.yes, idx, indent + "  yes:  ", out);
      formatPlanLines(plan.no, idx, indent + "  no:   ", out);
      return;
  }
}

function formatBindingPlanLines(plan: BindingPlan, idx: SourceIndex, indent: string, out: string[]): void {
  switch (plan.kind) {
    case "finish":
      return;
    case "evaluate":
      out.push(`${indent}let ${plan.value.name} (${plan.value.role}) =`);
      formatPlanLines(plan.plan, idx, indent + "  ", out);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "defaultValue":
      out.push(`${indent}default ${plan.result.name} = ${plan.value.name} ??`);
      formatPlanLines(plan.fallback, idx, indent + "  ", out);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "bind":
      out.push(`${indent}bind ${plan.name} = ${plan.value.name}`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "input":
      out.push(`${indent}input ${plan.value.name} = param[${plan.index}] (${plan.name})`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "readField":
      out.push(`${indent}read ${plan.value.name} = ${plan.receiver.name}.${plan.field}`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "readPosition":
      out.push(`${indent}posRead ${plan.value.name} = ${plan.array.name}[${plan.index}]`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "objectRest":
      out.push(`${indent}objectRest ${plan.value.name} = ${plan.receiver.name} \\ {${plan.drop.join(", ")}}`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
    case "arrayRest":
      out.push(`${indent}arrayRest ${plan.value.name} = ${plan.array.name}[${plan.start}..]${plan.slice ? " (slice)" : ""}`);
      formatBindingPlanLines(plan.next, idx, indent, out);
      return;
  }
}

export function formatLoweringSection(
  source: string,
  fragmentPath: string,
  verifierPath: string,
  select: readonly string[] | null,
): string {
  const lowered = spawnSync(verifierPath, ["--lower-control-flow", fragmentPath], { encoding: "utf8" });
  if (lowered.status !== 0) {
    const err = (lowered.stderr || lowered.stdout || "lowering unavailable").trim().split("\n")[0] ?? "";
    return `\n── lowering ──\n  (unavailable: ${err})\n`;
  }
  const parsed: Json = JSON.parse(lowered.stdout);
  const graphs = decodeFlowDocument(parsed);
  const idx = new SourceIndex(source);
  const out: string[] = ["\n── lowering (source execution CFG & operand plans) ──"];
  let shown = 0;
  for (const g of graphs) {
    const rawName = g.owner[0] === 0 && g.owner[1] === 0 ? "<module init>" : idx.snippet(g.owner, 60);
    if (!matchesSelection(rawName, select)) continue;
    shown++;
    const header = rawName === "<module init>" ? rawName : `function ${rawName}(${g.params.join(", ")})`;
    const cells = g.cells.length === 0 ? "" : `  cells: ${g.cells.map((c) => c.name).join(", ")}`;
    out.push(`\n  ${header}  (entry n${g.entry}, ${g.nodes.length} nodes)${cells}`);
    if (g.prologue !== null) {
      out.push("    prologue:");
      formatBindingPlanLines(g.prologue, idx, "      ", out);
    }
    for (const n of g.nodes) {
      const a = n.action;
      const step = a.kind === "end" || a.kind === "return" || a.kind === "returnHeld" || a.kind === "rethrow" ? ""
        : a.kind === "jump" ? `→ n${a.target}`
        : a.kind === "branch" || a.kind === "iteratorStep" ? `yes → n${a.yes}, no → n${a.no}`
        : `→ n${a.next}`;
      const at = "statement" in a ? `  (line ${idx.lineOf(a.statement[0])})`
        : "binding" in a ? `  ${a.binding.name}` : "";
      const handler = n.handler === null ? "" : `  throws → n${n.handler.target}`;
      const marker = n.id === g.entry ? "▸" : " ";
      const stepPart = step === "" ? "" : `  ${step}`;
      out.push(`  ${marker} n${String(n.id).padEnd(3)} ${a.kind}${stepPart}${handler}${at}`);
      if (n.bindingPlan !== null) {
        formatBindingPlanLines(n.bindingPlan, idx, "        ", out);
      }
      for (const e of n.executions) {
        formatPlanLines(e.plan, idx, "        ", out);
      }
    }
  }
  if (shown === 0) out.push("  (no matching functions)");
  return out.join("\n") + "\n";
}

// ── Section 3 & 4: -dcalculus and -dfacts ──────────────────────────────────

function cleanSlotName(name: string): string {
  const evalMatch = /^%eval@.*:(\d+)%$/.exec(name);
  if (evalMatch !== null && evalMatch[1] !== undefined) return `$t${evalMatch[1]}`;
  return name;
}

function labelSlot(slotIndex: number, slotNames: readonly string[]): string {
  const raw = slotNames[slotIndex];
  if (raw === undefined || raw === "") return `#${slotIndex}`;
  return `#${slotIndex}:${cleanSlotName(raw)}`;
}

/** Label a post-step slot index in `slotsAfter`: `SinglePass` prepends the
 * step's result at slot `#0` and shifts each entry slot `i` to `#(i+1)`. */
function labelSlotAfter(slotIndex: number, slotNames: readonly string[], afterCount: number): string {
  if (afterCount === slotNames.length + 1) {
    if (slotIndex === 0) return "#0";
    const raw = slotNames[slotIndex - 1];
    return raw === undefined || raw === "" ? `#${slotIndex}` : `#${slotIndex}:${cleanSlotName(raw)}`;
  }
  if (afterCount === slotNames.length) return labelSlot(slotIndex, slotNames);
  return `#${slotIndex}`;
}

function extractTargetIds(text: string): number[] {
  const out: number[] = [];
  const re = /→ n(\d+)/g;
  let m: RegExpExecArray | null;
  while ((m = re.exec(text)) !== null) {
    if (m[1] !== undefined) out.push(Number(m[1]));
  }
  return out;
}

function orderNodesFromEntry(entry: number, staticNodes: readonly StaticNodeData[]): StaticNodeData[] {
  const byId = new Map<number, StaticNodeData>();
  for (const n of staticNodes) byId.set(n.id, n);
  const seen = new Set<number>();
  const ordered: StaticNodeData[] = [];
  const stack: number[] = [entry];
  while (stack.length > 0) {
    const id = stack.pop();
    if (id === undefined || seen.has(id)) continue;
    const node = byId.get(id);
    if (node === undefined) continue;
    seen.add(id);
    ordered.push(node);
    const targets = extractTargetIds(node.continuation);
    if (node.handler !== null) {
      const hm = /^n(\d+)/.exec(node.handler);
      if (hm !== null && hm[1] !== undefined) targets.push(Number(hm[1]));
    }
    for (let i = targets.length - 1; i >= 0; i--) {
      const t = targets[i];
      if (t !== undefined && !seen.has(t)) stack.push(t);
    }
  }
  for (const n of staticNodes) {
    if (!seen.has(n.id)) ordered.push(n);
  }
  return ordered;
}

function matchWalkForNodes(staticNodes: readonly StaticNodeData[], walks: readonly InspectWalkData[]): InspectWalkData | null {
  // Prefer the last walk whose node count AND term sequence match the lowered
  // program (the final checking walk follows any proposal/settling walks).
  let exact: InspectWalkData | null = null;
  let byCount: InspectWalkData | null = null;
  for (const w of walks) {
    if (w.nodeCount !== staticNodes.length) continue;
    byCount = w;
    let sameTerms = w.nodes.length === staticNodes.length;
    for (let i = 0; sameTerms && i < staticNodes.length; i++) {
      if (w.nodes[i]?.term !== staticNodes[i]?.term) sameTerms = false;
    }
    if (sameTerms) exact = w;
  }
  return exact ?? byCount;
}

function matchWalkForMember(member: InspectMemberData, walks: readonly InspectWalkData[]): InspectWalkData | null {
  return matchWalkForNodes(member.nodes, walks);
}

function matchWalkForCode(code: StaticCodeData, walks: readonly InspectWalkData[]): InspectWalkData | null {
  return matchWalkForNodes(code.nodes, walks);
}

function formatGraphNodes(
  title: string,
  entry: number,
  staticNodes: readonly StaticNodeData[],
  walk: InspectWalkData | null,
  idx: SourceIndex,
  showCalculus: boolean,
  showFacts: boolean,
  assertions: ReadonlyMap<number, readonly string[]>,
  out: string[],
): void {
  const walkInfo = walk === null
    ? "(no walk trace)"
    : walk.stopNode !== null
      ? `visited ${walk.visited}/${walk.nodeCount}, STOPPED at n${walk.stopNode}`
      : `visited ${walk.visited}/${walk.nodeCount}`;
  out.push(`\n  ${title}  (entry n${entry}, ${staticNodes.length} nodes; ${walkInfo})`);

  const edgesBySource = new Map<number, InspectEdgeData[]>();
  if (walk !== null) {
    for (const e of walk.edges) {
      const list = edgesBySource.get(e.source) ?? [];
      list.push(e);
      edgesBySource.set(e.source, list);
    }
  }

  for (const sn of orderNodesFromEntry(entry, staticNodes)) {
    const wn = walk?.nodes[sn.id] ?? null;
    const isStopped = walk?.stopNode === sn.id;
    const marker = isStopped ? "✗" : sn.id === entry ? "▸" : wn !== null && !wn.visited ? "·" : " ";
    const loc = sn.sourceSpan !== null ? `  [${idx.located(sn.sourceSpan, 56)}]` : "";
    const role = sn.role !== null && sn.role !== "node-typing" ? ` (${sn.role})` : "";
    const resTy = wn?.resultType !== null && wn?.resultType !== undefined ? ` : ${wn.resultType}` : "";
    const handler = sn.handler !== null ? `  throws → ${sn.handler}` : "";

    out.push(`  ${marker} n${String(sn.id).padEnd(3)} ${sn.term}${resTy}   [${sn.continuation}]${handler}${role}${loc}`);

    if (showCalculus) {
      if (sn.slotNames.length > 0) {
        const named = sn.slotNames.map((nm, i) => (nm === "" ? `#${i}` : `#${i}:${cleanSlotName(nm)}`)).join(" ");
        out.push(`        slots:  ${named}`);
      }
      if (wn !== null) {
        const reads = wn.liveSlots === null
          ? "all"
          : wn.liveSlots.map((i) => labelSlot(i, sn.slotNames)).join(" ");
        if (reads !== "") out.push(`        reads:  ${reads}`);
      }
      const cutFacts = assertions.get(sn.id);
      if (cutFacts !== undefined && cutFacts.length > 0) {
        out.push(`        assert: ${cutFacts.join("; ")}`);
      }
    }

    if (showFacts && wn !== null) {
      if (!wn.visited && !isStopped) {
        out.push("        (not visited)");
      } else {
        if (wn.slotsAfter.length > 0) {
          const binds = wn.slotsAfter
            .map(([s, nm]) => `${labelSlotAfter(s, sn.slotNames, wn.slotsAfter.length)}=v${nm}`)
            .join(" ");
          out.push(`        names:  ${binds}`);
        }
        if (wn.implies.length > 0) {
          for (const im of wn.implies) {
            out.push(`        ⇒ if v${im.test} is true: v${im.target} : ${im.type}`);
          }
        }
        if (wn.factsAdded.length > 0 || wn.factsDropped.length > 0) {
          out.push(`        facts:  ${wn.factsAfter.length} active (+${wn.factsAdded.length} -${wn.factsDropped.length})`);
          for (const f of wn.factsAdded) {
            const tag = f.kind === "index" ? "" : `[${f.kind}] `;
            out.push(`          + ${tag}${f.text}`);
          }
          for (const f of wn.factsDropped) {
            const tag = f.kind === "index" ? "" : `[${f.kind}] `;
            out.push(`          - ${tag}${f.text}`);
          }
        }
        const outEdges = edgesBySource.get(sn.id) ?? [];
        for (const e of outEdges) {
          if (!e.meets) {
            out.push(`        edge → ${e.target}  [pruned / unreachable]`);
          } else if (e.carried.length > 0) {
            const cText = e.carried
              .map((im) => `if v${im.test}: v${im.target} : ${im.type}`)
              .join("; ");
            out.push(`        edge → ${e.target}  carries: ${cText}`);
          }
        }
      }
    }

    if (isStopped && walk?.stopReason !== null && walk?.stopReason !== undefined) {
      const cleanReason = walk.stopReason.replace(
        /^(refused: expression at node \d+: )Verification\.Tm\..+$/,
        `$1${sn.term}`,
      );
      out.push(`        ✗ STOPPED AT n${sn.id}: ${cleanReason}`);
    }
  }
}

export function formatCalculusAndFactsSection(
  source: string,
  inspections: readonly UnitInspectionData[],
  showCalculus: boolean,
  showFacts: boolean,
  select: readonly string[] | null,
): string {
  const idx = new SourceIndex(source);
  const label = showCalculus && showFacts ? "calculus & facts"
    : showCalculus ? "lowered core calculus"
    : "facts & implications";
  const out: string[] = [
    `\n── ${label} ──`,
    "  legend: #i:name = context slot, nL = node ID, vK = value name, + / - = facts gained / dropped, ⇒ = implication (`tscert --lang` for syntax)",
  ];
  let shown = 0;
  for (const ins of inspections) {
    if (ins.error !== null) {
      out.push(`\n  ${ins.unit}: (inspection error: ${ins.error})`);
      continue;
    }
    for (const m of ins.members) {
      if (!matchesSelection(m.unit, select) && !matchesSelection(m.name, select)) continue;
      shown++;
      if (m.error !== null) {
        out.push(`\n  ${m.unit}: (lowering/planning error: ${m.error})`);
        continue;
      }
      const entryNames =
        m.nodes.find((n) => n.id === m.start && n.slotNames.length === m.inputs.length)?.slotNames
        ?? m.nodes.find((n) => n.role === "path-witness" && n.slotNames.length === m.inputs.length)?.slotNames
        ?? m.nodes.find((n) => n.role === "flow-entry" && n.slotNames.length === m.inputs.length)?.slotNames
        ?? m.nodes.find(
          (n) =>
            n.slotNames.length === m.inputs.length &&
            n.slotNames.every((s) => s !== "" && !s.startsWith("%eval@") && !s.startsWith(".path:")),
        )?.slotNames
        ?? null;
      const typedParams = m.inputs.map((ty, i) => {
        const nm = entryNames?.[i];
        return nm !== undefined && nm !== "" ? `${nm}: ${ty}` : ty;
      });
      const sig = `(${typedParams.join(", ")}) => ${m.goal}`;
      const throwNote = !m.onThrow && m.footprint !== "any" ? " (on throw: any)" : "";
      const fp = `${m.footprint}${throwNote}${m.fresh ? " [Fresh]" : ""}`;
      out.push(`\n  function ${m.unit}  ${sig}`);
      out.push(`    effect: ${fp}`);
      if (m.entryIndices.length > 0) out.push(`    requires: ${m.entryIndices.join("; ")}`);
      if (m.ensures.length > 0) out.push(`    ensures:  ${m.ensures.join("; ")}`);

      const assertMap = new Map<number, readonly string[]>();
      for (const a of m.assertions) assertMap.set(a.label, a.facts);

      const mainWalk = matchWalkForMember(m, ins.walks);
      formatGraphNodes(
        `body ${m.name}`,
        m.start,
        m.nodes,
        mainWalk,
        idx,
        showCalculus,
        showFacts,
        assertMap,
        out,
      );

      for (const code of m.codes) {
        const codeWalk = matchWalkForCode(code, ins.walks);
        formatGraphNodes(
          `closure #${code.index} (arity ${code.arity})`,
          code.start,
          code.nodes,
          codeWalk,
          idx,
          showCalculus,
          showFacts,
          new Map(),
          out,
        );
      }
    }
  }
  if (shown === 0) out.push("  (no matching units)");
  return out.join("\n") + "\n";
}

// ── Section 5: -deffects (interfaces, frames, ensures, callee assumptions) ──

export function formatEffectsSection(
  inspections: readonly UnitInspectionData[],
  select: readonly string[] | null,
): string {
  const out: string[] = ["\n── effects, frames & callee assumptions ──"];
  let shown = 0;
  for (const ins of inspections) {
    if (!matchesSelection(ins.unit, select)) continue;
    shown++;
    out.push(`\n  unit ${ins.unit}  [${ins.accepted ? "verified" : "refused"}]`);
    if (ins.interface.length === 0) {
      out.push("    published interface: (none)");
    } else {
      for (const entry of ins.interface) {
        if (entry.kind === "function") {
          const mode = entry.certified ? "certified" : "sameFile/ordinary";
          const rows = entry.rowTableRows > 0 ? `, ${entry.rowTableRows} row-table rows` : "";
          out.push(`    pub fn ${entry.name} [${mode}${rows}]: ${formatEffectJson(entry.effect)}`);
          if (entry.ensures.length > 0) out.push(`      ensures: ${entry.ensures.join("; ")}`);
          if (entry.guard !== null) out.push(`      guard:   ${entry.guard}`);
        } else {
          const own = entry.ownedCell ? ", module-owned cell" : "";
          out.push(`    pub binding ${entry.name} [${entry.bindingKind}${own}]`);
        }
      }
    }
    if (ins.callees.length > 0) {
      out.push("    callee assumptions:");
      for (const c of ins.callees) {
        const eff = c.effect === null ? "ordinary (any)" : formatEffectJson(c.effect);
        const rows = c.rowTableRows > 0 ? `, ${c.rowTableRows} rows` : "";
        const target = c.unit !== "" ? ` (${c.unit})` : "";
        out.push(`      • ${c.name}${target}  [${c.kind}${rows}]: ${eff}`);
        if (c.ensures.length > 0) out.push(`          ensures: ${c.ensures.join("; ")}`);
        if (c.guard !== null) out.push(`          guard:   ${c.guard}`);
      }
    }
  }
  if (shown === 0) out.push("  (no matching units)");
  return out.join("\n") + "\n";
}

function formatSubtypeSummary(steps: number, checks: number): string {
  if (checks <= 0) return steps > 0 ? `0 (${steps} core calls)` : "0";
  if (steps <= checks) {
    const fastPct = Math.round(((checks - steps) / checks) * 100);
    return `${checks} (${steps} core, ${fastPct}% fast)`;
  }
  return `${checks} (${steps} core calls)`;
}

// ── Section 6: -dwork (deterministic UnitWork table) ───────────────────────

export function formatWorkSection(
  invocationsPath: string,
  inspections: readonly UnitInspectionData[],
  select: readonly string[] | null,
): string {
  const records = safeReadInvocations(invocationsPath).filter((r) => r.stage === "unit");
  const out: string[] = ["\n── deterministic work (`UnitWork`) ──"];

  type Row = {
    label: string;
    exec: string;
    cpuMs: number;
    work: UnitWork;
  };

  const rows: Row[] = [];
  if (inspections.length > 0) {
    for (const ins of inspections) {
      if (!matchesSelection(ins.unit, select)) continue;
      if (ins.work === null) continue;
      rows.push({ label: ins.unit, exec: "inspected", cpuMs: 0, work: ins.work });
    }
  }
  if (rows.length === 0) {
    let idx = 0;
    for (const r of records) {
      if (r.work === undefined) continue;
      idx++;
      const cpuMs = "userMs" in r.cpu ? Math.round(r.cpu.userMs + r.cpu.systemMs) : 0;
      const manifestLabel = isObj(r.manifest) && typeof r.manifest["fileKey"] === "string"
        ? "file-fast-path"
        : `unit#${idx}`;
      rows.push({ label: manifestLabel, exec: r.execution, cpuMs, work: r.work });
    }
  }

  if (rows.length === 0) {
    out.push("  (no unit work records found)");
    return out.join("\n") + "\n";
  }

  // Enrich CPU time from invocation records if available
  const { total: recTotal, cpuMs: recCpuMs } = sumRecordsWork(records);
  const header = [
    "unit", "heartbeats", "steps (runs)", "subtype (core, fast%)", "narrow", "prop", "elab", "rows", "bytesIn", "mode",
  ];
  const table: string[][] = [header];
  const sum: UnitWork = {
    heartbeats: 0, jsonBytesIn: 0, graphRuns: 0, graphSteps: 0, proposalRuns: 0,
    subtypeChecks: 0, subtypeSteps: 0, narrowSlices: 0, elaborationRuns: 0, rowTableRows: 0,
  };
  for (const r of rows) {
    const w = r.work;
    sum.heartbeats += w.heartbeats;
    sum.jsonBytesIn += w.jsonBytesIn;
    sum.graphRuns += w.graphRuns;
    sum.graphSteps += w.graphSteps;
    sum.proposalRuns += w.proposalRuns;
    sum.subtypeChecks += w.subtypeChecks;
    sum.subtypeSteps += w.subtypeSteps;
    sum.narrowSlices += w.narrowSlices;
    sum.elaborationRuns += w.elaborationRuns;
    sum.rowTableRows += w.rowTableRows;
    table.push([
      r.label,
      w.heartbeats.toLocaleString("en-US"),
      `${w.graphSteps} (${w.graphRuns}×)`,
      formatSubtypeSummary(w.subtypeSteps, w.subtypeChecks),
      String(w.narrowSlices),
      String(w.proposalRuns),
      String(w.elaborationRuns),
      String(w.rowTableRows),
      formatCompactCount(w.jsonBytesIn),
      r.cpuMs > 0 ? `${r.exec} (${r.cpuMs}ms)` : r.exec,
    ]);
  }
  if (rows.length > 1) {
    table.push([
      "TOTAL",
      sum.heartbeats.toLocaleString("en-US"),
      `${sum.graphSteps} (${sum.graphRuns}×)`,
      formatSubtypeSummary(sum.subtypeSteps, sum.subtypeChecks),
      String(sum.narrowSlices),
      String(sum.proposalRuns),
      String(sum.elaborationRuns),
      String(sum.rowTableRows),
      formatCompactCount(sum.jsonBytesIn),
      recCpuMs > 0 ? `${recCpuMs}ms CPU` : "",
    ]);
  } else if (recCpuMs > 0 && recTotal.heartbeats > 0) {
    out.push(`  (total pipeline CPU across ${records.length} unit records: ${recCpuMs} ms)`);
  }

  const widths = header.map((_, j) => Math.max(...table.map((row) => (row[j] ?? "").length)));
  for (const row of table) {
    out.push("  " + row.map((cell, j) => cell.padEnd(widths[j] ?? 0)).join("  ").trimEnd());
  }
  return out.join("\n") + "\n";
}

/** Read a source file from an artifacts directory safely. */
export function readArtifactSource(path: string): string {
  try {
    return readFileSync(path, "utf8");
  } catch {
    return "";
  }
}

// ── ANSI terminal colorization (dark/light safe, preserves column layout) ──

const ansi = (code: string, s: string): string => `\x1b[${code}m${s}\x1b[0m`;
const bold = (s: string): string => ansi("1", s);
const dim = (s: string): string => ansi("2", s);
const green = (s: string): string => ansi("32", s);
const boldGreen = (s: string): string => ansi("1;32", s);
const red = (s: string): string => ansi("31", s);
const boldRed = (s: string): string => ansi("1;31", s);
const yellow = (s: string): string => ansi("33", s);
const boldYellow = (s: string): string => ansi("1;33", s);
const cyan = (s: string): string => ansi("36", s);
const boldCyan = (s: string): string => ansi("1;36", s);
const magenta = (s: string): string => ansi("35", s);

function replaceMatches(text: string, re: RegExp, fn: (m: RegExpExecArray) => string): string {
  let out = "";
  let last = 0;
  for (const m of text.matchAll(re)) {
    const idx = m.index ?? 0;
    if (idx > last) out += text.slice(last, idx);
    out += fn(m);
    last = idx + m[0].length;
  }
  if (last < text.length) out += text.slice(last);
  return out;
}

function colorizeSlotsAndStrings(text: string): string {
  const re = /("(?:[^"\\]|\\.)*")|(#\d+(?::[^\s,()[\]{}=]+)?|\b[nv]\d+(?:@entry)?\b)|(\b(?:null|undefined|true|false|new|throw|test|len|merge)\b)/g;
  return replaceMatches(text, re, (m) => {
    if (m[1] !== undefined) return green(m[0]);
    if (m[2] !== undefined) return cyan(m[0]);
    if (m[3] !== undefined) return magenta(m[0]);
    return m[0];
  });
}

function colorizeSourceLocs(text: string): string {
  return replaceMatches(text, /\[(line \d+:)(\s*(?:[^[\]]|\[[^[\]]*\])+)\]/g, (m) =>
    `${dim("[")}${boldYellow(m[1] ?? "")}${bold(m[2] ?? "")}${dim("]")}`,
  );
}

function colorizeEffectText(text: string): string {
  return text
    .replace(/\bpure \(\{\}\)/g, (m) => green(m))
    .replace(/\b(certified)\b/g, (m) => green(m))
    .replace(/\b(sameFile\/ordinary|sameFile|stated|ordinary)\b/g, (m) => yellow(m))
    .replace(/\bon throw: [^·)\n]+/g, (m) => yellow(m))
    .replace(/\b(onThrow|preservesPublicHeap|preservesPublic|noPrivLeak|FreshRegion|FreshObj|FreshArrFields|Fresh)\b/g, (m) => magenta(m))
    .replace(/\b(ensures:|depends:|guard:)/g, (m) => dim(m));
}

function colorizeInspectionLine(line: string, inWorkTable: boolean, inLang: boolean): string {
  if (line.trim() === "") return line;

  // --lang reference card formatting
  if (inLang) {
    if (/^TScert Lowered Core Calculus/.test(line) || /^=+$/.test(line)) return boldYellow(line);
    if (/^\d+\.\s+/.test(line)) return boldCyan(line);
    if (/^Try:/.test(line) || /^     tscert /.test(line)) return green(line);
    const col = /^(   )(\S+(?: [^\s]+)*?)(\s{2,})(.*)$/.exec(line);
    if (col && col[1] !== undefined && col[2] !== undefined && col[3] !== undefined && col[4] !== undefined) {
      return col[1] + boldCyan(col[2]) + col[3] + col[4];
    }
    return line;
  }

  const lead = /^ */.exec(line)?.[0] ?? "";
  const t = line.slice(lead.length);

  // Section divider: `── calculus & facts ──`
  if (/^──\s+.*\s+──$/.test(t)) return lead + boldYellow(t);

  // Top verdict banner: `✓ verified  file.ts (...)`
  const banner = /^([✓✗])\s+(verified|unverified|unsupported|exhausted|error)(\s+)(\S+)(.*)$/.exec(t);
  if (banner && banner[1] !== undefined && banner[2] !== undefined && banner[3] !== undefined && banner[4] !== undefined) {
    const ok = banner[2] === "verified";
    const statusText = ok ? boldGreen(`${banner[1]} ${banner[2]}`) : boldRed(`${banner[1]} ${banner[2]}`);
    const rest = replaceMatches(
      banner[5] ?? "",
      /([\d.,]+[kMG]?\s+heartbeats|\d+\s+units|\d+\s+ms CPU)|([(),])/g,
      (m) => (m[1] !== undefined ? cyan(m[0]) : dim(m[0])),
    );
    return lead + statusText + banner[3] + bold(banner[4]) + rest;
  }

  // Unit summary row: `✓ greet@16  [verified]  ...`
  const unitRow = /^([✓✗])(\s+)(\S+)(\s+)(\[(?:verified|unverified|exhausted|error|refused)\])(.*)$/.exec(t);
  if (unitRow && unitRow[1] !== undefined && unitRow[2] !== undefined && unitRow[3] !== undefined && unitRow[4] !== undefined && unitRow[5] !== undefined) {
    const ok = unitRow[5] === "[verified]";
    const icon = ok ? boldGreen(unitRow[1]) : boldRed(unitRow[1]);
    const badge = ok ? green(unitRow[5]) : boldRed(unitRow[5]);
    return lead + icon + unitRow[2] + boldCyan(unitRow[3]) + unitRow[4] + badge + colorizeEffectText(unitRow[6] ?? "");
  }

  // Unit work / reason sublines
  if (t.startsWith("work:")) {
    const body = replaceMatches(
      t.slice(5),
      /([\d.,]+[kMG]?\s+hb)|(\d+%\s+fast)|(·)/g,
      (m) => (m[1] !== undefined ? cyan(m[0]) : m[2] !== undefined ? green(m[0]) : dim(m[0])),
    );
    return lead + dim("work:") + body;
  }
  if (t.startsWith("reason:")) {
    return lead + boldRed("reason:") + red(t.slice(7));
  }

  // Refusal stop banner
  const stopM = /^(✗\s+STOPPED AT\s+n\d+:)(.*)$/.exec(t);
  if (stopM && stopM[1] !== undefined) {
    return lead + boldRed(stopM[1]) + red(stopM[2] ?? "");
  }

  // Work table rows (preserves exact column alignment)
  if (inWorkTable) {
    if (/^unit\s{2,}heartbeats\b/.test(t)) return lead + ansi("1;4", t);
    if (/^\(total pipeline CPU/.test(t)) return lead + dim(t);
    const rowM = /^(\S+)(\s{2,})(.*)$/.exec(t);
    if (rowM && rowM[1] !== undefined && rowM[2] !== undefined && rowM[3] !== undefined) {
      const label = rowM[1] === "TOTAL" ? boldYellow(rowM[1]) : boldCyan(rowM[1]);
      const rest = rowM[3].replace(/(\d+%\s+fast)/g, (m) => green(m));
      return lead + label + rowM[2] + (rowM[1] === "TOTAL" ? bold(rest) : rest);
    }
    return line;
  }

  // Legend
  if (t.startsWith("legend:")) return lead + dim(t);

  // Function header & metadata
  const lowFnM = /^(function)(\s+)([^(\s]+)(\([^)]*\))(\s+)(\(entry [^)]+\).*)$/.exec(t);
  if (lowFnM && lowFnM[1] !== undefined && lowFnM[2] !== undefined && lowFnM[3] !== undefined && lowFnM[4] !== undefined && lowFnM[5] !== undefined && lowFnM[6] !== undefined) {
    return lead + dim(lowFnM[1]) + lowFnM[2] + boldCyan(lowFnM[3]) + bold(lowFnM[4]) + lowFnM[5] + dim(lowFnM[6]);
  }
  const fnM = /^(function)(\s+)(\S+)(\s+)(.*)$/.exec(t);
  if (fnM && fnM[1] !== undefined && fnM[2] !== undefined && fnM[3] !== undefined && fnM[4] !== undefined) {
    return lead + dim(fnM[1]) + fnM[2] + boldCyan(fnM[3]) + fnM[4] + magenta(fnM[5] ?? "");
  }
  const metaM = /^(effect:|requires:|ensures:|guard:)(\s+)(.*)$/.exec(t);
  if (metaM && metaM[1] !== undefined && metaM[2] !== undefined) {
    return lead + yellow(metaM[1]) + metaM[2] + colorizeEffectText(colorizeSlotsAndStrings(metaM[3] ?? ""));
  }

  // Graph & effects headers
  const graphM = /^(body\s+\S+|closure\s+#\d+\s+\([^)]+\))(\s+)(\([^)]+\))$/.exec(t);
  if (graphM && graphM[1] !== undefined && graphM[2] !== undefined && graphM[3] !== undefined) {
    const info = graphM[3].includes("STOPPED") ? boldRed(graphM[3]) : dim(graphM[3]);
    return lead + bold(graphM[1]) + graphM[2] + info;
  }
  const effUnitM = /^(unit)(\s+)(\S+)(\s+)(\[(?:verified|refused)\])$/.exec(t);
  if (effUnitM && effUnitM[1] !== undefined && effUnitM[2] !== undefined && effUnitM[3] !== undefined && effUnitM[4] !== undefined && effUnitM[5] !== undefined) {
    const badge = effUnitM[5] === "[verified]" ? boldGreen(effUnitM[5]) : boldRed(effUnitM[5]);
    return lead + dim(effUnitM[1]) + effUnitM[2] + boldCyan(effUnitM[3]) + effUnitM[4] + badge;
  }
  const pubM = /^(pub fn|pub binding)(\s+)(\S+)(\s+)(\[[^\]]+\])(.*)$/.exec(t);
  if (pubM && pubM[1] !== undefined && pubM[2] !== undefined && pubM[3] !== undefined && pubM[4] !== undefined && pubM[5] !== undefined) {
    const mode = pubM[5].startsWith("[certified") ? green(pubM[5]) : yellow(pubM[5]);
    return lead + dim(pubM[1]) + pubM[2] + boldCyan(pubM[3]) + pubM[4] + mode + colorizeEffectText(pubM[6] ?? "");
  }
  if (t === "callee assumptions:" || t === "published interface: (none)") return lead + dim(t);
  const calleeM = /^(•)(\s+)(\S+)(\s+(?:\([^)]+\)\s+)?)(\[[^\]]+\])(.*)$/.exec(t);
  if (calleeM && calleeM[1] !== undefined && calleeM[2] !== undefined && calleeM[3] !== undefined && calleeM[4] !== undefined && calleeM[5] !== undefined) {
    const mode = calleeM[5].startsWith("[certified") ? green(calleeM[5]) : yellow(calleeM[5]);
    return lead + yellow(calleeM[1]) + calleeM[2] + boldCyan(calleeM[3]) + dim(calleeM[4]) + mode + colorizeEffectText(calleeM[6] ?? "");
  }

  // Lowered calculus node: `▸ n4   null : null   [→ n0] (flow-entry)  [line 2: ...]`
  const nodeM = /^([▸✗·])?(\s*)(n\d+)(\s+)(.*?)(\s{3})(\[(?:[^[\]]|\[[^[\]]*\])+\])(.*)$/.exec(t);
  if (nodeM && nodeM[3] !== undefined && nodeM[4] !== undefined && nodeM[5] !== undefined && nodeM[6] !== undefined && nodeM[7] !== undefined) {
    const marker = nodeM[1] ?? "";
    if (marker === "·") return dim(line);
    const mCol = marker === "✗" ? boldRed(marker) : marker === "▸" ? boldYellow(marker) : "";
    const nidCol = marker === "✗" ? boldRed(nodeM[3]) : boldCyan(nodeM[3]);
    const termText = nodeM[5];
    const tySep = termText.indexOf(" : ");
    let termCol = colorizeSlotsAndStrings(termText);
    if (tySep > 0 && !termText.slice(0, tySep).includes("?")) {
      termCol = colorizeSlotsAndStrings(termText.slice(0, tySep)) + dim(" : ") + magenta(termText.slice(tySep + 3));
    }
    const contCol = yellow(nodeM[7]);
    let tail = colorizeSourceLocs(nodeM[8] ?? "");
    tail = tail.replace(/\(([a-z-]+)\)/g, (m) => dim(m));
    tail = tail.replace(/throws → \S+/g, (m) => boldRed(m));
    return lead + mCol + (nodeM[2] ?? "") + nidCol + nodeM[4] + termCol + nodeM[6] + contCol + tail;
  }

  // Lowering CFG node: `▸ n1   return  (line 2)` or `n0   end`
  const lowM = /^([▸ ])?(\s*)(n\d+)(\s+)([A-Za-z]+)(.*)$/.exec(t);
  if (lowM && lowM[3] !== undefined && lowM[4] !== undefined && lowM[5] !== undefined) {
    const mCol = lowM[1] === "▸" ? boldYellow("▸") : lowM[1] ?? "";
    const restRaw = lowM[6] ?? "";
    const locIdx = restRaw.search(/\s+\(line \d+\)$/);
    const rest =
      locIdx >= 0
        ? (locIdx > 0 ? yellow(restRaw.slice(0, locIdx)) : "") + dim(restRaw.slice(locIdx))
        : restRaw !== "" ? yellow(restRaw) : "";
    return lead + mCol + (lowM[2] ?? "") + boldCyan(lowM[3]) + lowM[4] + magenta(lowM[5]) + rest;
  }

  // Node sub-details: slots / reads / names / assert / ⇒ / facts / + / - / edge
  const subMeta = /^(slots:|reads:|names:|assert:)(\s+)(.*)$/.exec(t);
  if (subMeta && subMeta[1] !== undefined && subMeta[2] !== undefined && subMeta[3] !== undefined) {
    if (subMeta[1] === "assert:") return lead + boldYellow(subMeta[1]) + subMeta[2] + colorizeSlotsAndStrings(subMeta[3]);
    return lead + dim(subMeta[1]) + subMeta[2] + dim(subMeta[3]);
  }
  if (t.startsWith("⇒ ")) {
    return lead + boldYellow("⇒ ") + colorizeSlotsAndStrings(t.slice(2));
  }
  const fHead = /^(facts:)(\s+)(\d+\s+active)(\s+\()(\+\d+)(\s+)(-\d+)(\))$/.exec(t);
  if (fHead && fHead[1] !== undefined && fHead[3] !== undefined && fHead[5] !== undefined && fHead[7] !== undefined) {
    return lead + dim(fHead[1] + (fHead[2] ?? "") + fHead[3] + (fHead[4] ?? "")) + green(fHead[5]) + (fHead[6] ?? "") + red(fHead[7]) + dim(fHead[8] ?? "");
  }
  const factM = /^([+-])(\s+)(\[[a-z]+\]\s+)?(.*)$/.exec(t);
  if (factM && factM[1] !== undefined && factM[2] !== undefined && factM[4] !== undefined) {
    const isAdd = factM[1] === "+";
    const sign = isAdd ? boldGreen("+") : boldRed("-");
    const kind = factM[3] !== undefined ? yellow(factM[3]) : "";
    const body = isAdd ? green(factM[4]) : red(factM[4]);
    return lead + sign + factM[2] + kind + body;
  }
  const edgeM = /^(edge)(\s+)(→\s+\S+)(\s+)(.*)$/.exec(t);
  if (edgeM && edgeM[1] !== undefined && edgeM[3] !== undefined && edgeM[5] !== undefined) {
    const rest = edgeM[5].includes("pruned") ? ansi("2;33", edgeM[5]) : colorizeSlotsAndStrings(edgeM[5]);
    return lead + dim(edgeM[1]) + (edgeM[2] ?? "") + yellow(edgeM[3]) + (edgeM[4] ?? "") + rest;
  }
  if (t === "(not visited)") return lead + dim(t);

  // Lowering operand and binding plans (`let`, `eval`, `if`, `bind`, ...)
  if (t === "prologue:") return lead + dim(t);
  const planM = /^(let|if|eval|read|write|invoke|methodRead|update|posRead|arrayRest|objectRest|emptyObject|addField|merge|outcome|default|bind|input)\b(.*)$/.exec(t);
  if (planM && planM[1] !== undefined) {
    const rest = replaceMatches(planM[2] ?? "", /«([^»]+)»/g, (m) => `${dim("«")}${bold(m[1] ?? "")}${dim("»")}`);
    return lead + cyan(planM[1]) + rest;
  }

  return line;
}

/** Apply readable ANSI terminal colors to progressive inspection text while
 * keeping plain text untouched when `enabled` is false (pipes, `NO_COLOR`, tests). */
export function colorizeInspection(text: string, enabled: boolean): string {
  if (!enabled) return text;
  const isLang = text.startsWith("TScert Lowered Core Calculus");
  let inWorkTable = false;
  return text
    .split("\n")
    .map((line) => {
      const t = line.trim();
      if (/^──\s+deterministic work\b/.test(t)) inWorkTable = true;
      else if (/^──\s+/.test(t)) inWorkTable = false;
      return colorizeInspectionLine(line, inWorkTable, isLang);
    })
    .join("\n");
}
