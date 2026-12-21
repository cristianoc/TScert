// Progressive human-readable CLI inspection for TScert (`docs/drafts/cli-inspection.md`):
//   --explain / --human           per-unit verdict, effects, and deterministic work summary
//   --lang / --help-calculus      reference card of the lowered core calculus
//   --fn <a,b> / --select <a,b>   focus checking and dumps on named function(s)
//   -dlowering                    source-level execution CFG & operand evaluation plans
//   -dcalculus                    lowered core calculus (Tm + Continuation + live slots + TS spans)
//   -dfacts                       per-node facts gained/dropped, implications, dead edges, refusal node
//   -dsubtypes                    per-node subtype checks (both succeeding ✓ and failing ✗)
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

export type DumpSection = "lowering" | "calculus" | "facts" | "subtypes" | "effects" | "work" | "contracts";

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
  rule: string | null;
  rulesFilter: string | null;
  rawSlots: boolean;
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
  subtypes: ["subtypes"],
  subtype: ["subtypes"],
  effects: ["effects"],
  work: ["work"],
  ops: ["work"],
  contracts: ["contracts"],
  all: allDumpSections,
};

/** Parse progressive inspection flags (`--explain`, `--lang`, `--rule`, `--rules`,
 * `--fn`, `-d*`, `--dump=...`, `--raw-slots`, `--json`, `--color`, `--no-color`)
 * while leaving all existing CLI flags untouched. */
export function parseInspectArgs(rawArgs: readonly string[]): ParsedCliInspect {
  let explain = false;
  let json = false;
  let lang = false;
  let rule: string | null = null;
  let rulesFilter: string | null = null;
  let rawSlots = false;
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
    } else if (arg === "--rule") {
      const next = rawArgs[i + 1];
      if (next === undefined || next.startsWith("-")) {
        return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: "--rule expects a rule name (e.g. --rule elemStr)" };
      }
      rule = next.trim();
      i++;
    } else if (arg.startsWith("--rule=")) {
      const value = arg.slice("--rule=".length).trim();
      if (value === "") {
        return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: "--rule= expects a rule name (e.g. --rule=elemStr)" };
      }
      rule = value;
    } else if (arg === "--rules") {
      const next = rawArgs[i + 1];
      if (next !== undefined && !next.startsWith("-") && !next.endsWith(".ts") && !next.endsWith(".mts")) {
        rulesFilter = next.trim();
        i++;
      } else {
        rulesFilter = "";
      }
    } else if (arg.startsWith("--rules=")) {
      rulesFilter = arg.slice("--rules=".length).trim();
    } else if (arg === "--raw-slots") {
      rawSlots = true;
    } else if (arg === "--color" || arg === "--color=always") {
      color = "always";
    } else if (arg === "--no-color" || arg === "--color=never") {
      color = "never";
    } else if (arg === "--color=auto") {
      color = "auto";
    } else if (arg === "--fn" || arg === "--select") {
      const next = rawArgs[i + 1];
      if (next === undefined || next.startsWith("-")) {
        return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: `${arg} expects a comma-separated list of function names` };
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
        return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: `unknown dump flag '${arg}' (expected -dlowering, -dcalculus, -dfacts, -dsubtypes, -deffects, -dwork, -dcontracts, -dall)` };
      }
      for (const s of mapped) dumps.add(s);
      if (mapped.includes("contracts") && contractsFormat === null) contractsFormat = "text";
    } else if (arg.startsWith("--dump=")) {
      const items = arg.slice("--dump=".length).split(",").map((s) => s.trim()).filter((s) => s !== "");
      if (items.length === 0) {
        return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: "--dump= expects at least one section (lowering,calculus,facts,subtypes,effects,work,contracts,all)" };
      }
      for (const item of items) {
        const mapped = dumpNameMap[item];
        if (mapped === undefined) {
          return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: `unknown --dump section '${item}' (expected lowering, calculus, facts, subtypes, effects, work, contracts, all)` };
        }
        for (const s of mapped) dumps.add(s);
        if (mapped.includes("contracts") && contractsFormat === null) contractsFormat = "text";
      }
    } else {
      rest.push(arg);
    }
  }

  return { explain, json, lang, rule, rulesFilter, rawSlots, color, select, dumps, contractsFormat, rest, error: null };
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
  return parsed.explain || parsed.dumps.has("calculus") || parsed.dumps.has("facts") || parsed.dumps.has("subtypes") || parsed.dumps.has("effects");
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
    "By default `-dcalculus` / `-dfacts` render SSA assembly with LLVM-style `%name`",
    "and `%K` value registers; pass `--raw-slots` to inspect raw De Bruijn `#i` slots",
    "and SinglePass's internal `vK` IDs.",
    "",
    "1. Registers, Nodes & Value Names",
    "   %name / %K   SSA value register: `%name` for a TS variable (`%name.1`, … on",
    "                reassignment/phi), `%K` for an unnamed temporary; instructions,",
    "                jumps, `facts:`, and `⇒` all refer to the same register.",
    "   %name@entry  Value of a register at function entry (in `@ensures` / framing).",
    "   nL           CFG node ID L (entry marked `▸`, jumps `→ nL`, merge headers `nL(…):`).",
    "   #i / vK      Raw De Bruijn slot index / SinglePass ID (shown with `--raw-slots`).",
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
    "   throw e      Explicit throw (transfers to `throws %e → nH` if a handler is active).",
    "   goto[N]      Nested closure / lambda execution graph of N calculus nodes.",
    "",
    "3. Node Continuations (`Continuation`)",
    "   %r = expr : T   → nJ         Bind node result to SSA register %r and jump to nJ.",
    "   expr : T   → nJ              Evaluate for effect / contract check and jump to nJ.",
    "   return %x                    Exit function normally with %x (or `%r = expr; return %r`).",
    "   if %c → nA else → nB         Branch on boolean %c.",
    "   if (%x === \"a\") → nA else → nB",
    "                                Branch on runtime tag test, narrowing %x on each arm.",
    "   throws %e → nH               Exceptional edge binding the thrown value to %e at nH.",
    "   nJ(%i.1, …): / → nJ(%i.1 = %20, …)",
    "                                Phi block parameters at merges/loops (changed values only).",
    "   --raw-slots                  Show underlying `push result as #0; → nJ(#s0, #s1, …)`.",
    "",
    "4. Facts & Implications (`-dfacts`)",
    "   + / -                        Facts gained / dropped by executing this node.",
    "   %i < len(%xs), %1 ≤ %2       Linear arithmetic & array-bounds inequalities.",
    "   int(%x), index(%i)           Safe-integer and non-negative array-index proofs.",
    "   [if %c] F / [unless %c] F    Conditional fact: F holds when boolean %c is true / false.",
    "   ⇒ if %c is true: %x : T      Type-predicate / guard implication carried along edges.",
    "   %o.f ∈ S / cell %o.f ∈ S     Known field or mutable-cell value sets.",
    "   apart(%a.p, %b.q)            Heap-separation / non-aliasing proof between paths.",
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
    "     tscert file.ts --fn myFunc -dcalculus --raw-slots",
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
type InspectEdgeData = {
  source: number;
  target: string;
  targetLabel: number;
  pushed: boolean;
  meets: boolean;
  carried: InspectImplData[];
  factsAdded: InspectFactData[];
  factsDropped: InspectFactData[];
};
type InspectSubtypeCheckData = {
  source: string;
  target: string;
  ok: boolean;
  witness: string | null;
  origin: string | null;
  speculative: boolean;
};
type InspectPremiseCheckData = {
  kind: string;
  text: string;
  ok: boolean;
  detail: string | null;
};
type InspectStopDetailData = {
  phase: string;
  expected: string | null;
  subtypes: InspectSubtypeCheckData[];
  premises: InspectPremiseCheckData[];
};
type InspectWalkNodeData = {
  id: number;
  term: string;
  ssaTerm: string | null;
  continuation: string;
  handler: string | null;
  liveSlots: number[] | null;
  visited: boolean;
  entryNames: number[];
  resultName: number | null;
  slotsAfter: [number, number][];
  resultType: string | null;
  factsEntry: InspectFactData[];
  factsAdded: InspectFactData[];
  factsDropped: InspectFactData[];
  factsAfter: InspectFactData[];
  implies: InspectImplData[];
  subtypes: InspectSubtypeCheckData[];
  bounded: boolean;
  returned: boolean;
};
type InspectWalkData = {
  nodeCount: number;
  visited: number;
  stopNode: number | null;
  stopReason: string | null;
  stopDetail: InspectStopDetailData | null;
  nodes: InspectWalkNodeData[];
  edges: InspectEdgeData[];
};
type StaticTargetData = {
  label: number;
  mapping: number[] | null;
};
type StaticNodeData = {
  id: number;
  term: string;
  continuation: string;
  handler: string | null;
  contKind: string;
  tag: string | null;
  targets: StaticTargetData[];
  handlerTarget: StaticTargetData | null;
  isVarTerm: boolean;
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

function decodeStaticTarget(raw: unknown): StaticTargetData | null {
  if (!isObj(raw)) return null;
  return {
    label: numField(raw, "label"),
    mapping: numArrField(raw, "mapping"),
  };
}

function decodeStaticNodes(raw: readonly unknown[]): StaticNodeData[] {
  const out: StaticNodeData[] = [];
  for (const item of raw) {
    if (!isObj(item)) continue;
    const targets: StaticTargetData[] = [];
    for (const rawT of arrField(item, "targets")) {
      const t = decodeStaticTarget(rawT);
      if (t !== null) targets.push(t);
    }
    out.push({
      id: numField(item, "id"),
      term: strField(item, "term", "?"),
      continuation: strField(item, "continuation", "?"),
      handler: optStrField(item, "handler"),
      contKind: strField(item, "contKind", ""),
      tag: optStrField(item, "tag"),
      targets,
      handlerTarget: decodeStaticTarget(item["handlerTarget"]),
      isVarTerm: boolField(item, "isVarTerm"),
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
    const decodeSubtypeChecks = (raw: readonly unknown[]): InspectSubtypeCheckData[] => {
      const res: InspectSubtypeCheckData[] = [];
      for (const s of raw) {
        if (!isObj(s)) continue;
        res.push({
          source: strField(s, "source"),
          target: strField(s, "target"),
          ok: boolField(s, "ok"),
          witness: optStrField(s, "witness"),
          origin: optStrField(s, "origin"),
          speculative: boolField(s, "speculative"),
        });
      }
      return res;
    };
    const decodePremiseChecks = (raw: readonly unknown[]): InspectPremiseCheckData[] => {
      const res: InspectPremiseCheckData[] = [];
      for (const p of raw) {
        if (!isObj(p)) continue;
        res.push({
          kind: strField(p, "kind"),
          text: strField(p, "text"),
          ok: boolField(p, "ok"),
          detail: optStrField(p, "detail"),
        });
      }
      return res;
    };
    const decodeStopDetail = (raw: unknown): InspectStopDetailData | null => {
      if (!isObj(raw)) return null;
      return {
        phase: strField(raw, "phase"),
        expected: optStrField(raw, "expected"),
        subtypes: decodeSubtypeChecks(arrField(raw, "subtypes")),
        premises: decodePremiseChecks(arrField(raw, "premises")),
      };
    };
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
          ssaTerm: optStrField(n, "ssaTerm"),
          continuation: strField(n, "continuation", "?"),
          handler: optStrField(n, "handler"),
          liveSlots: numArrField(n, "liveSlots"),
          visited: boolField(n, "visited"),
          entryNames: numArrField(n, "entryNames") ?? [],
          resultName: optNumField(n, "resultName"),
          slotsAfter,
          resultType: optStrField(n, "resultType"),
          factsEntry: decodeFacts(arrField(n, "factsEntry")),
          factsAdded: decodeFacts(arrField(n, "factsAdded")),
          factsDropped: decodeFacts(arrField(n, "factsDropped")),
          factsAfter: decodeFacts(arrField(n, "factsAfter")),
          implies: decodeImpls(arrField(n, "implies")),
          subtypes: decodeSubtypeChecks(arrField(n, "subtypes")),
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
          targetLabel: numField(e, "targetLabel"),
          pushed: boolField(e, "pushed"),
          meets: boolField(e, "meets", true),
          carried: decodeImpls(arrField(e, "carried")),
          factsAdded: decodeFacts(arrField(e, "factsAdded")),
          factsDropped: decodeFacts(arrField(e, "factsDropped")),
        });
      }
      walks.push({
        nodeCount: numField(w, "nodeCount"),
        visited: numField(w, "visited"),
        stopNode: optNumField(w, "stopNode"),
        stopReason: optStrField(w, "stopReason"),
        stopDetail: decodeStopDetail(w["stopDetail"]),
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
  showSubtypes: boolean = false,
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
      for (const dl of firstLines) {
        lines.push(`      reason: ${cleanSummaryReason(dl, ins)}`);
      }
      if (ins !== undefined) {
        appendExplainStopDetail(ins, showSubtypes, lines);
      }
    }
  }
  return lines.join("\n") + "\n";
}

function formatSubtypeLine(sub: InspectSubtypeCheckData, rewrite: (s: string) => string): string {
  const mark = sub.ok ? "✓" : "✗";
  const wit = sub.witness !== null ? ` (${sub.witness})` : "";
  const tag = sub.origin !== null ? ` [${rewrite(sub.origin)}]` : "";
  return `subtype${tag}: ${rewrite(sub.source)} <: ${sub.target} ${mark}${wit}`;
}

function formatPremiseLine(prem: InspectPremiseCheckData, rewrite: (s: string) => string): string {
  const mark = prem.ok ? "✓" : "✗";
  const extra = prem.detail !== null ? ` (${rewrite(prem.detail)})` : "";
  return `premise [${prem.kind}]: ${rewrite(prem.text)} ${mark}${extra}`;
}

function formatNodeSubtypesLines(
  subtypes: readonly InspectSubtypeCheckData[],
  rewrite: (s: string) => string,
  indent: string,
  out: string[],
): void {
  if (subtypes.length === 0) return;
  const passed = subtypes.filter((s) => s.ok).length;
  const failed = subtypes.length - passed;
  const counts = passed > 0 && failed > 0 ? `${passed} ✓, ${failed} ✗` : passed > 0 ? `${passed} ✓` : `${failed} ✗`;
  out.push(`${indent}subtypes:  ${counts}`);
  for (const sub of subtypes) {
    out.push(`${indent}  ${formatSubtypeLine(sub, rewrite)}`);
  }
}

function formatStopDetailLines(
  detail: InspectStopDetailData,
  rewrite: (s: string) => string,
  indent: string,
  showPassingSubtypes: boolean,
  out: string[],
): void {
  if (detail.expected !== null) {
    out.push(`${indent}expected: ${detail.expected}`);
  }
  const failing = detail.subtypes.filter((s) => !s.ok);
  const primaryFailing = failing.filter((s) => !s.speculative);
  const shownFailing = primaryFailing.length > 0 ? primaryFailing : failing;
  const passing = showPassingSubtypes ? detail.subtypes.filter((s) => s.ok && !s.speculative) : [];
  for (const sub of [...passing, ...shownFailing]) {
    out.push(`${indent}${formatSubtypeLine(sub, rewrite)}`);
  }
  for (const prem of detail.premises) {
    out.push(`${indent}${formatPremiseLine(prem, rewrite)}`);
  }
}

function appendExplainStopDetail(ins: UnitInspectionData, showPassingSubtypes: boolean, out: string[]): void {
  for (const member of ins.members) {
    const graphs: readonly { start: number; nodes: readonly StaticNodeData[]; walk: InspectWalkData | null }[] = [
      { start: member.start, nodes: member.nodes, walk: matchWalkForMember(member, ins.walks) },
      ...member.codes.map((code) => ({ start: code.start, nodes: code.nodes, walk: matchWalkForCode(code, ins.walks) })),
    ];
    for (const { start, nodes, walk } of graphs) {
      if (walk === null || walk.stopDetail === null) continue;
      const ordered = orderNodesFromEntry(start, nodes);
      const { fmtVal } = buildSsaNames(ordered, walk);
      formatStopDetailLines(walk.stopDetail, (s) => rewriteValNames(s, fmtVal), "      ", showPassingSubtypes, out);
      return;
    }
  }
  for (const walk of ins.walks) {
    if (walk.stopDetail !== null) {
      formatStopDetailLines(walk.stopDetail, (s) => s, "      ", showPassingSubtypes, out);
      return;
    }
  }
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
    case "evaluate":
      return op.prepared;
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
      if (plan.evaluate.kind === "atom") {
        out.push(`${indent}${plan.binding.name} = ${formatOperation(plan.evaluate.operation, idx)}`);
      } else {
        out.push(`${indent}${plan.binding.name} =`);
        formatPlanLines(plan.evaluate, idx, indent + "  ", out);
      }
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
      if (plan.plan.kind === "atom") {
        out.push(`${indent}${plan.value.name} = ${formatOperation(plan.plan.operation, idx)}`);
      } else {
        out.push(`${indent}${plan.value.name} =`);
        formatPlanLines(plan.plan, idx, indent + "  ", out);
      }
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
  return out
    .join("\n")
    .replace(/%eval@\d+:\d+:(\d+)%/g, "%$1")
    .replace(/%binding@\d+:\d+:(\d+)%/g, "%b$1") + "\n";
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

/** Label a post-step slot index in `slotsAfter`: when a node stepped
 * (`visited`), `SinglePass` prepends the step's result at index 0 and shifts
 * entry slot `i` to `i + 1`. Pushing continuations (`bind`, `branchBind`,
 * `tagBind`) keep that shifted numbering (`#0:result`, `#1:...`); non-pushing
 * continuations (`return`, `effect`, `branch`) show `result` separately so the
 * remaining `#0`, `#1`, … match the entry/edge slot indices. */
function labelSlotAfter(
  slotIndex: number,
  slotNames: readonly string[],
  visited: boolean,
  pushes: boolean,
): string {
  if (!visited) return labelSlot(slotIndex, slotNames);
  if (pushes) {
    if (slotIndex === 0) return "#0:result";
    const raw = slotNames[slotIndex - 1];
    return raw === undefined || raw === "" ? `#${slotIndex}` : `#${slotIndex}:${cleanSlotName(raw)}`;
  }
  if (slotIndex === 0) return "result";
  return labelSlot(slotIndex - 1, slotNames);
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

function isSyntheticTempName(name: string): boolean {
  return (
    name === "" ||
    name.startsWith("%eval@") ||
    name.startsWith("%return@") ||
    name.startsWith("%thrown@") ||
    /^\$t\d+$/.test(name) ||
    name.startsWith(".path:")
  );
}

function isIdentChar(ch: string): boolean {
  if (ch.length === 0) return false;
  const c = ch.charCodeAt(0);
  return (
    (c >= 48 && c <= 57) || // 0-9
    (c >= 65 && c <= 90) || // A-Z
    (c >= 97 && c <= 122) || // a-z
    c === 95 || // _
    c === 36 // $
  );
}

function isCleanIdent(name: string): boolean {
  return /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(name);
}

function ssaBaseName(raw: string): string | null {
  if (isSyntheticTempName(raw)) return null;
  if (isCleanIdent(raw)) return raw;
  const bracket = /^\[\[([A-Za-z_$][A-Za-z0-9_$.]*)\]\]$/.exec(raw);
  if (bracket !== null && bracket[1] !== undefined) return bracket[1];
  return null;
}

type SsaNameTable = {
  rawNameOf: ReadonlyMap<number, string>;
  fmtVal: (v: number) => string;
};

/** Build a mechanical, injective `vK -> %name / %name.N / %K` map directly
 * from `(walk.nodes[id].entryNames[i], staticNodes[id].slotNames[i])`. */
function buildSsaNames(ordered: readonly StaticNodeData[], walk: InspectWalkData): SsaNameTable {
  const rawNameOf = new Map<number, string>();
  const baseNameOf = new Map<number, string>();
  for (const sn of ordered) {
    const wn = walk.nodes[sn.id];
    if (wn === undefined) continue;
    for (let i = 0; i < wn.entryNames.length; i++) {
      const v = wn.entryNames[i];
      if (v === undefined) continue;
      const raw = sn.slotNames[i] ?? "";
      if (!isSyntheticTempName(raw) && !rawNameOf.has(v)) {
        rawNameOf.set(v, raw);
      }
      if (!baseNameOf.has(v)) {
        const base = ssaBaseName(raw);
        if (base !== null) baseNameOf.set(v, base);
      }
    }
  }
  const regNameOf = new Map<number, string>();
  const usedCounts = new Map<string, number>();
  for (const [v, base] of [...baseNameOf.entries()].sort((a, b) => a[0] - b[0])) {
    const n = usedCounts.get(base) ?? 0;
    usedCounts.set(base, n + 1);
    regNameOf.set(v, n === 0 ? `%${base}` : `%${base}.${n}`);
  }
  return {
    rawNameOf,
    fmtVal: (v: number): string => regNameOf.get(v) ?? `%${v}`,
  };
}

/** Resolve a stopped node's SSA term from `wn.ssaTerm`, or mechanically from a
 * visited predecessor's outgoing slot mapping when SinglePass stopped before
 * recording `LabelWalk.ofVisit`. */
function stoppedNodeTerm(
  sn: StaticNodeData,
  wn: InspectWalkData["nodes"][number],
  ordered: readonly StaticNodeData[],
  walk: InspectWalkData,
  fmtVal: (v: number) => string,
): string | null {
  if (wn.ssaTerm !== null) return rewriteValNames(wn.ssaTerm, fmtVal);
  for (const pred of ordered) {
    const pwn = walk.nodes[pred.id];
    if (pwn === undefined || !pwn.visited) continue;
    const pPushes = pred.contKind === "bind" || pred.contKind === "branchBind" || pred.contKind === "tagBind";
    const pPost: number[] = pPushes && pwn.resultName !== null ? [pwn.resultName, ...pwn.entryNames] : pwn.entryNames;
    for (const t of pred.targets) {
      if (t.label !== sn.id) continue;
      const entryMap: number[] | null = t.mapping === null
        ? pPost
        : t.mapping.every((idxVal) => pPost[idxVal] !== undefined)
          ? t.mapping.map((idxVal) => pPost[idxVal] ?? 0)
          : null;
      if (entryMap === null) continue;
      return replaceMatches(sn.term, /("(?:[^"\\]|\\.)*")|#(\d+)/g, (m) => {
        if (m[1] !== undefined) return m[0];
        const v = entryMap[Number(m[2])];
        return v !== undefined ? fmtVal(v) : m[0];
      });
    }
  }
  return null;
}

/** Replace raw `Verification.Tm.…` in a single-pass refusal line with the
 * matching node's SSA term when inspection data is available. */
function cleanSummaryReason(line: string, ins: UnitInspectionData | undefined): string {
  const m = /^(single pass: refused: expression at node (\d+): )Verification\.Tm\.[\s\S]+$/.exec(line);
  if (m === null || m[1] === undefined || m[2] === undefined || ins === undefined) return line;
  const nodeId = Number(m[2]);
  for (const member of ins.members) {
    const graphs: readonly { start: number; nodes: readonly StaticNodeData[]; walk: InspectWalkData | null }[] = [
      { start: member.start, nodes: member.nodes, walk: matchWalkForMember(member, ins.walks) },
      ...member.codes.map((code) => ({ start: code.start, nodes: code.nodes, walk: matchWalkForCode(code, ins.walks) })),
    ];
    for (const { start, nodes, walk } of graphs) {
      if (walk === null || walk.stopNode !== nodeId) continue;
      const sn = nodes.find((n) => n.id === nodeId);
      const wn = walk.nodes[nodeId];
      if (sn === undefined || wn === undefined) continue;
      const ordered = orderNodesFromEntry(start, nodes);
      const { fmtVal } = buildSsaNames(ordered, walk);
      const term = stoppedNodeTerm(sn, wn, ordered, walk, fmtVal) ?? sn.term;
      return `${m[1]}${term}`;
    }
  }
  return line;
}

/** Rewrite bare `vK` SinglePass value IDs to formatted SSA register names
 * (`%name`, `%name.1`, `%K`) while skipping quoted string literals, property
 * names after `.`, and object keys before `:`. */
function rewriteValNames(text: string, fmtVal: (v: number) => string): string {
  let out = "";
  let i = 0;
  while (i < text.length) {
    const ch = text[i] ?? "";
    if (ch === "\"") {
      let j = i + 1;
      while (j < text.length) {
        const cj = text[j] ?? "";
        if (cj === "\\") {
          j += 2;
          continue;
        }
        if (cj === "\"") {
          j++;
          break;
        }
        j++;
      }
      out += text.slice(i, j);
      i = j;
      continue;
    }
    if (ch === "v") {
      const prev = i > 0 ? (text[i - 1] ?? "") : "";
      if (prev !== "." && !isIdentChar(prev)) {
        let j = i + 1;
        while (j < text.length) {
          const code = text.charCodeAt(j);
          if (code >= 48 && code <= 57) j++;
          else break;
        }
        if (j > i + 1) {
          const next = j < text.length ? (text[j] ?? "") : "";
          if (!isIdentChar(next) && next !== ":") {
            const id = Number(text.slice(i + 1, j));
            out += fmtVal(id);
            i = j;
            continue;
          }
        }
      }
    }
    out += ch;
    i++;
  }
  return out;
}

/** Format a runtime tag test naturally against its SSA subject value. */
function formatTagTest(tag: string, subject: string): string {
  if (tag === "===null") return `(${subject} === null)`;
  if (tag === "===undefined") return `(${subject} === undefined)`;
  if (tag === "==null") return `(${subject} == null)`;
  if (tag.startsWith("===")) return `(${subject} === ${tag.slice(3)})`;
  if (tag.startsWith("typeof===")) return `(typeof ${subject} === "${tag.slice("typeof===".length)}")`;
  const hasKeyM = /^hasKey\((.*)\)$/.exec(tag);
  if (hasKeyM && hasKeyM[1] !== undefined) return `hasKey(${subject}, ${hasKeyM[1]})`;
  return `${tag}(${subject})`;
}

type PhiBinding = { dstVal: number; srcVal: number };

function formatGraphNodesSsa(
  title: string,
  entry: number,
  staticNodes: readonly StaticNodeData[],
  walk: InspectWalkData,
  idx: SourceIndex,
  showCalculus: boolean,
  showFacts: boolean,
  showSubtypes: boolean,
  assertions: ReadonlyMap<number, readonly string[]>,
  out: string[],
): void {
  const ordered = orderNodesFromEntry(entry, staticNodes);
  const { fmtVal } = buildSsaNames(ordered, walk);

  // Precompute phi parameters for merge/loop-head targets and incoming jump bindings.
  const nodePhis = new Map<number, number[]>();
  const nodePhiSeen = new Map<number, Set<number>>();
  const addNodePhi = (label: number, v: number): void => {
    let seen = nodePhiSeen.get(label);
    if (seen === undefined) {
      seen = new Set<number>();
      nodePhiSeen.set(label, seen);
    }
    if (seen.has(v)) return;
    seen.add(v);
    const list = nodePhis.get(label) ?? [];
    list.push(v);
    nodePhis.set(label, list);
  };

  const targetPhis = new Map<string, PhiBinding[]>();
  const handlerInfo = new Map<number, { errVal: number | null; phis: PhiBinding[] }>();

  for (const sn of ordered) {
    const wn = walk.nodes[sn.id];
    if (wn === undefined || !wn.visited) continue;
    const pushes = sn.contKind === "bind" || sn.contKind === "branchBind" || sn.contKind === "tagBind";
    const postVals: number[] = pushes && wn.resultName !== null ? [wn.resultName, ...wn.entryNames] : wn.entryNames;

    for (let ti = 0; ti < sn.targets.length; ti++) {
      const t = sn.targets[ti];
      if (t === undefined) continue;
      const dstWn = walk.nodes[t.label];
      const phis: PhiBinding[] = [];
      const seenDst = new Set<number>();
      if (dstWn !== undefined && dstWn.entryNames.length > 0) {
        for (let j = 0; j < dstWn.entryNames.length; j++) {
          const dstVal = dstWn.entryNames[j];
          const srcIdx = t.mapping === null ? j : t.mapping[j];
          const srcVal = srcIdx !== undefined ? postVals[srcIdx] : undefined;
          if (dstVal !== undefined && srcVal !== undefined && dstVal !== srcVal && !seenDst.has(dstVal)) {
            seenDst.add(dstVal);
            phis.push({ dstVal, srcVal });
            addNodePhi(t.label, dstVal);
          }
        }
      }
      targetPhis.set(`${sn.id}:${ti}`, phis);
    }

    if (sn.handlerTarget !== null) {
      const h = sn.handlerTarget;
      const dstWn = walk.nodes[h.label];
      let errVal: number | null = null;
      const phis: PhiBinding[] = [];
      const seenDst = new Set<number>();
      if (dstWn !== undefined && dstWn.entryNames.length > 0) {
        for (let j = 0; j < dstWn.entryNames.length; j++) {
          const dstVal = dstWn.entryNames[j];
          const srcIdx = h.mapping === null ? j : h.mapping[j];
          if (srcIdx === 0 && dstVal !== undefined) {
            if (errVal === null) errVal = dstVal;
          } else if (srcIdx !== undefined && srcIdx > 0 && dstVal !== undefined) {
            const srcVal = wn.entryNames[srcIdx - 1];
            if (srcVal !== undefined && dstVal !== srcVal && !seenDst.has(dstVal)) {
              seenDst.add(dstVal);
              phis.push({ dstVal, srcVal });
              addNodePhi(h.label, dstVal);
            }
          }
        }
      }
      handlerInfo.set(sn.id, { errVal, phis });
    }
  }

  const fmtJump = (srcId: number, targetIndex: number, target: StaticTargetData | undefined): string => {
    if (target === undefined) return "n?";
    const phis = targetPhis.get(`${srcId}:${targetIndex}`) ?? [];
    if (phis.length === 0) return `n${target.label}`;
    const args = phis.map((p) => `${fmtVal(p.dstVal)} = ${fmtVal(p.srcVal)}`).join(", ");
    return `n${target.label}(${args})`;
  };

  const fmtHandler = (sn: StaticNodeData): string => {
    if (sn.handlerTarget === null) return "";
    const info = handlerInfo.get(sn.id);
    const dst = `n${sn.handlerTarget.label}`;
    const phiStr = info !== undefined && info.phis.length > 0
      ? `(${info.phis.map((p) => `${fmtVal(p.dstVal)} = ${fmtVal(p.srcVal)}`).join(", ")})`
      : "";
    if (info !== undefined && info.errVal !== null) {
      return `  throws ${fmtVal(info.errVal)} → ${dst}${phiStr}`;
    }
    return `  throws → ${dst}${phiStr}`;
  };

  // Entry header with initial SSA parameters: `body greet(%name)  (entry n1, ...)`
  const entryWn = walk.nodes[entry];
  const entryParams = entryWn !== undefined && entryWn.entryNames.length > 0
    ? `(${entryWn.entryNames.map((v) => fmtVal(v)).join(", ")})`
    : "";
  const walkInfo = walk.stopNode !== null
    ? `visited ${walk.visited}/${walk.nodeCount}, STOPPED at n${walk.stopNode}`
    : `visited ${walk.visited}/${walk.nodeCount}`;
  out.push(`\n  ${title}${entryParams}  (entry n${entry}, ${staticNodes.length} nodes; ${walkInfo})`);

  const edgesBySource = new Map<number, InspectEdgeData[]>();
  for (const e of walk.edges) {
    const list = edgesBySource.get(e.source) ?? [];
    list.push(e);
    edgesBySource.set(e.source, list);
  }

  for (const sn of ordered) {
    const wn = walk.nodes[sn.id] ?? null;
    const isStopped = walk.stopNode === sn.id;
    const marker = isStopped ? "✗" : sn.id === entry ? "▸" : wn !== null && !wn.visited ? "·" : " ";
    const loc = sn.sourceSpan !== null ? `  [${idx.located(sn.sourceSpan, 56)}]` : "";
    const role = sn.role !== null && sn.role !== "node-typing" ? ` (${sn.role})` : "";
    const resTy = wn?.resultType !== null && wn?.resultType !== undefined ? ` : ${wn.resultType}` : "";

    let instText: string;
    if (wn !== null && wn.visited && wn.ssaTerm !== null) {
      const expr = rewriteValNames(wn.ssaTerm, fmtVal);
      const res = wn.resultName !== null ? fmtVal(wn.resultName) : null;
      const handlerStr = fmtHandler(sn);
      if (sn.contKind === "ret") {
        if (expr.startsWith("throw ")) {
          instText = `${expr}${resTy}${handlerStr}${role}${loc}`;
        } else if (sn.isVarTerm || res === null) {
          instText = `return ${expr}${resTy}${handlerStr}${role}${loc}`;
        } else {
          instText = `${res} = ${expr}${resTy};  return ${res}${handlerStr}${role}${loc}`;
        }
      } else if (sn.contKind === "bind") {
        const lhs = res !== null ? `${res} = ` : "";
        instText = `${lhs}${expr}${resTy}   → ${fmtJump(sn.id, 0, sn.targets[0])}${handlerStr}${role}${loc}`;
      } else if (sn.contKind === "effect") {
        instText = `${expr}${resTy}   → ${fmtJump(sn.id, 0, sn.targets[0])}${handlerStr}${role}${loc}`;
      } else if (sn.contKind === "branch" || sn.contKind === "branchBind") {
        const y = fmtJump(sn.id, 0, sn.targets[0]);
        const n = fmtJump(sn.id, 1, sn.targets[1]);
        if (sn.isVarTerm || res === null) {
          instText = `if ${expr}${resTy} → ${y} else → ${n}${handlerStr}${role}${loc}`;
        } else {
          instText = `${res} = ${expr}${resTy};  if ${res} → ${y} else → ${n}${handlerStr}${role}${loc}`;
        }
      } else if (sn.contKind === "tagBind") {
        const y = fmtJump(sn.id, 0, sn.targets[0]);
        const n = fmtJump(sn.id, 1, sn.targets[1]);
        const tag = sn.tag ?? "?";
        if (sn.isVarTerm || res === null) {
          instText = `if ${formatTagTest(tag, expr)}${resTy} → ${y} else → ${n}${handlerStr}${role}${loc}`;
        } else {
          instText = `${res} = ${expr}${resTy};  if ${formatTagTest(tag, res)} → ${y} else → ${n}${handlerStr}${role}${loc}`;
        }
      } else {
        instText = `${expr}${resTy}   [${sn.continuation}]${handlerStr}${role}${loc}`;
      }
    } else if (wn !== null && isStopped) {
      const expr = stoppedNodeTerm(sn, wn, ordered, walk, fmtVal);
      if (expr !== null) {
        const rawHandler = sn.handler !== null ? `  throws → n${sn.handlerTarget?.label ?? sn.handler}` : "";
        if (sn.contKind === "ret" && !expr.startsWith("throw ")) {
          instText = `return ${expr}${resTy}${rawHandler}${role}${loc}`;
        } else if ((sn.contKind === "effect" || sn.contKind === "bind") && sn.targets[0] !== undefined) {
          instText = `${expr}${resTy}   → n${sn.targets[0].label}${rawHandler}${role}${loc}`;
        } else {
          instText = `${expr}${resTy}   [${sn.continuation}]${rawHandler}${role}${loc}`;
        }
      } else {
        const rawHandler = sn.handler !== null ? `  throws (push err as #0) → ${sn.handler}` : "";
        instText = `${sn.term}${resTy}   [${sn.continuation}]${rawHandler}${role}${loc}`;
      }
    } else {
      const rawHandler = sn.handler !== null ? `  throws (push err as #0) → ${sn.handler}` : "";
      instText = `${sn.term}${resTy}   [${sn.continuation}]${rawHandler}${role}${loc}`;
    }

    const phis = nodePhis.get(sn.id);
    if (phis !== undefined && phis.length > 0) {
      const phiList = phis.map((v) => fmtVal(v)).join(", ");
      out.push(`  ${marker} n${sn.id}(${phiList}):`);
      out.push(`          ${instText}`);
    } else {
      const idCol = `n${sn.id}:`.padEnd(5);
      out.push(`  ${marker} ${idCol} ${instText}`);
    }

    if (showCalculus) {
      const cutFacts = assertions.get(sn.id);
      if (cutFacts !== undefined && cutFacts.length > 0) {
        out.push(`        assert: ${cutFacts.join("; ")}`);
      }
    }

    formatNodeTraceTail(
      sn,
      wn,
      walk,
      isStopped,
      edgesBySource.get(sn.id) ?? [],
      showFacts,
      showSubtypes,
      fmtVal,
      (s) => rewriteValNames(s, fmtVal),
      (e) => `n${e.targetLabel}`,
      null,
      out,
    );
  }
}

/** Shared facts, edge-diff, subtypes, and stop-detail tail for both SSA and raw-slot node printers. */
function formatNodeTraceTail(
  sn: StaticNodeData,
  wn: InspectWalkNodeData | null,
  walk: InspectWalkData | null,
  isStopped: boolean,
  outEdges: readonly InspectEdgeData[],
  showFacts: boolean,
  showSubtypes: boolean,
  fmtVal: (v: number) => string,
  rewrite: (s: string) => string,
  fmtEdgeTarget: (e: InspectEdgeData) => string,
  beforeImplies: (() => void) | null,
  out: string[],
): void {
  if (showFacts && wn !== null) {
    if (!wn.visited && !isStopped) {
      out.push("        (not visited)");
    } else {
      if (beforeImplies !== null) beforeImplies();
      for (const im of wn.implies) {
        out.push(`        ⇒ if ${fmtVal(im.test)} is true: ${fmtVal(im.target)} : ${im.type}`);
      }
      if (isStopped && !wn.visited) {
        out.push(`        facts on entry:  ${wn.factsEntry.length} active`);
        for (const f of wn.factsEntry) {
          const tag = f.kind === "index" ? "" : `[${f.kind}] `;
          out.push(`          ${tag}${rewrite(f.text)}`);
        }
      } else if (wn.factsAdded.length > 0 || wn.factsDropped.length > 0) {
        out.push(`        facts:  ${wn.factsAfter.length} active (+${wn.factsAdded.length} -${wn.factsDropped.length})`);
        for (const f of wn.factsAdded) {
          const tag = f.kind === "index" ? "" : `[${f.kind}] `;
          out.push(`          + ${tag}${rewrite(f.text)}`);
        }
        for (const f of wn.factsDropped) {
          const tag = f.kind === "index" ? "" : `[${f.kind}] `;
          out.push(`          - ${tag}${rewrite(f.text)}`);
        }
      }
      for (const e of outEdges) {
        const edgeTarget = fmtEdgeTarget(e);
        if (!e.meets) {
          out.push(`        edge → ${edgeTarget}  [pruned / unreachable]`);
        } else {
          const hasDiff = e.factsAdded.length > 0 || e.factsDropped.length > 0;
          const diffPart = hasDiff ? `  (+${e.factsAdded.length} -${e.factsDropped.length})` : "";
          const carryPart = e.carried.length > 0
            ? `  carries: ${e.carried.map((im) => `if ${fmtVal(im.test)}: ${fmtVal(im.target)} : ${im.type}`).join("; ")}`
            : "";
          if (hasDiff || e.carried.length > 0) {
            out.push(`        edge → ${edgeTarget}${diffPart}${carryPart}`);
            for (const f of e.factsAdded) {
              const tag = f.kind === "index" ? "" : `[${f.kind}] `;
              out.push(`          + ${tag}${rewrite(f.text)}`);
            }
            for (const f of e.factsDropped) {
              const tag = f.kind === "index" ? "" : `[${f.kind}] `;
              out.push(`          - ${tag}${rewrite(f.text)}`);
            }
          }
        }
      }
    }
  }

  const stopRendersSubtypes =
    isStopped && walk !== null && walk.stopDetail !== null && walk.stopDetail.subtypes.length > 0;
  if (showSubtypes && !stopRendersSubtypes && wn !== null && (wn.visited || isStopped) && wn.subtypes.length > 0) {
    formatNodeSubtypesLines(wn.subtypes, rewrite, "        ", out);
  }

  if (isStopped && walk?.stopReason !== null && walk?.stopReason !== undefined) {
    out.push(`        ✗ STOPPED AT n${sn.id}: ${rewrite(walk.stopReason)}`);
    if (walk.stopDetail !== null) {
      formatStopDetailLines(walk.stopDetail, rewrite, "          ", showSubtypes, out);
    }
  }
}

function formatGraphNodesRaw(
  title: string,
  entry: number,
  staticNodes: readonly StaticNodeData[],
  walk: InspectWalkData | null,
  idx: SourceIndex,
  showCalculus: boolean,
  showFacts: boolean,
  showSubtypes: boolean,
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
    const handler = sn.handler !== null ? `  throws (push err as #0) → ${sn.handler}` : "";
    const pushes = sn.continuation.startsWith("push result as #0");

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

    formatNodeTraceTail(
      sn,
      wn,
      walk,
      isStopped,
      edgesBySource.get(sn.id) ?? [],
      showFacts,
      showSubtypes,
      (v) => `v${v}`,
      (s) => s,
      (e) => e.target,
      wn !== null && wn.slotsAfter.length > 0
        ? () => {
            const binds = wn.slotsAfter
              .map(([s, nm]) => `${labelSlotAfter(s, sn.slotNames, wn.visited, pushes)}=v${nm}`)
              .join(" ");
            out.push(`        names:  ${binds}`);
          }
        : null,
      out,
    );
  }
}

function formatGraphNodes(
  title: string,
  entry: number,
  staticNodes: readonly StaticNodeData[],
  walk: InspectWalkData | null,
  idx: SourceIndex,
  showCalculus: boolean,
  showFacts: boolean,
  showSubtypes: boolean,
  assertions: ReadonlyMap<number, readonly string[]>,
  rawSlots: boolean,
  out: string[],
): void {
  if (!rawSlots && walk !== null) {
    formatGraphNodesSsa(title, entry, staticNodes, walk, idx, showCalculus, showFacts, showSubtypes, assertions, out);
  } else {
    formatGraphNodesRaw(title, entry, staticNodes, walk, idx, showCalculus, showFacts, showSubtypes, assertions, out);
  }
}

export function formatCalculusAndFactsSection(
  source: string,
  inspections: readonly UnitInspectionData[],
  showCalculus: boolean,
  showFacts: boolean,
  select: readonly string[] | null,
  rawSlots: boolean = false,
  showSubtypes: boolean = false,
): string {
  const idx = new SourceIndex(source);
  const parts: string[] = [];
  if (showCalculus) parts.push("calculus");
  if (showFacts) parts.push("facts");
  if (showSubtypes) parts.push("subtypes");
  const label =
    parts.length === 1 && showCalculus ? "lowered core calculus"
      : parts.length === 1 && showFacts ? "facts & implications"
      : parts.length === 1 && showSubtypes ? "subtypes"
      : parts.length === 2 ? `${parts[0]} & ${parts[1]}`
      : parts.length === 3 ? `${parts[0]}, ${parts[1]} & ${parts[2]}`
      : "calculus & facts";
  const legend = rawSlots
    ? "  legend: #i:name = raw slot, nL(#s0, …) = jump passing source slots as nL's #0, …, vK = value name, + / - = facts gained / dropped, ⇒ = implication (`tscert --lang` for syntax)"
    : "  legend: %name / %K = SSA register, nL(…): = merge/loop phi params, → nL(…) = jump/phi args, + / - = facts gained / dropped, ⇒ = implication (`--raw-slots` for De Bruijn slots, `--lang` for syntax)";
  const out: string[] = [
    `\n── ${label} ──`,
    legend,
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
      const mainWalk = matchWalkForMember(m, ins.walks);
      const ssaNames = mainWalk === null ? null : buildSsaNames(orderNodesFromEntry(m.start, m.nodes), mainWalk);
      const entryVals = mainWalk?.nodes[m.start]?.entryNames ?? [];
      const fallbackSlots = m.nodes.find((n) => n.id === m.start)?.slotNames;
      const typedParams = m.inputs.map((ty, i) => {
        const v = entryVals[i];
        const nm = (v !== undefined ? ssaNames?.rawNameOf.get(v) : undefined) ?? fallbackSlots?.[i];
        if (nm === undefined || nm === "") return ty;
        if (!rawSlots && nm.startsWith("[[") && nm.endsWith("]]")) return nm;
        return `${nm}: ${ty}`;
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

      formatGraphNodes(
        `body ${m.name}`,
        m.start,
        m.nodes,
        mainWalk,
        idx,
        showCalculus,
        showFacts,
        showSubtypes,
        assertMap,
        rawSlots,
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
          showSubtypes,
          new Map(),
          rawSlots,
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
  const re = /("(?:[^"\\]|\\.)*")|(%(?:[A-Za-z_$][A-Za-z0-9_$]*(?:\.(?:prototype|\d+))*|\d+)(?:@entry)?|(?<![A-Za-z0-9_$])#\d+(?::[^\s,()[\]{}=;]+)?|\bv\d+(?:@entry|:[^\s,()[\]{}=;.]+)?|\bn\d+\b)|(\b(?:null|undefined|true|false|new|throw|return|if|else|test|len|merge)\b)/g;
  return replaceMatches(text, re, (m) => {
    if (m[1] !== undefined) return green(m[0]);
    if (m[2] !== undefined) return cyan(m[0]);
    if (m[3] !== undefined) return magenta(m[0]);
    return m[0];
  });
}

function colorizeSsaInstruction(bodyRaw: string): string {
  let body = bodyRaw;
  let loc = "";
  const locM = /^(.*?)(\s{2}\[(?:line \d+:[^\]]*)\](?:.*))$/.exec(body);
  if (locM && locM[1] !== undefined && locM[2] !== undefined) {
    body = locM[1];
    loc = colorizeSourceLocs(locM[2]);
  } else {
    const endLoc = /^(.*?)(\s{2}\[line \d+:(?:[^[\]]|\[[^[\]]*\])+\])$/.exec(body);
    if (endLoc && endLoc[1] !== undefined && endLoc[2] !== undefined) {
      body = endLoc[1];
      loc = colorizeSourceLocs(endLoc[2]);
    }
  }
  let role = "";
  const roleM = /^(.*?)(\s+\([a-z-]+\))$/.exec(body);
  if (roleM && roleM[1] !== undefined && roleM[2] !== undefined) {
    body = roleM[1];
    role = dim(roleM[2]);
  }
  let thr = "";
  const thrM = /^(.*?)(\s{2}throws(?:\s+\S+)?\s+→\s+n\d+(?:\([^)]*\))?)$/.exec(body);
  if (thrM && thrM[1] !== undefined && thrM[2] !== undefined) {
    body = thrM[1];
    thr = boldRed(thrM[2]);
  }
  let jmp = "";
  const jmpM = /^(.*?)(\s{3}→\s+n\d+(?:\([^)]*\))?)$/.exec(body);
  if (jmpM && jmpM[1] !== undefined && jmpM[2] !== undefined) {
    body = jmpM[1];
    jmp = yellow(jmpM[2]);
  }
  return colorizeSlotsAndStrings(body) + jmp + thr + role + loc;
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

function colorizeInspectionLine(line: string, section: "work" | "lowering" | "contracts" | "other", inLang: boolean): string {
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

  // Refusal stop banner & structured refusal trace lines
  const stopM = /^(✗\s+STOPPED AT\s+n\d+:)(.*)$/.exec(t);
  if (stopM && stopM[1] !== undefined) {
    return lead + boldRed(stopM[1]) + red(stopM[2] ?? "");
  }
  if (t.startsWith("expected:")) {
    return lead + dim("expected:") + magenta(t.slice(9));
  }
  const subsHead = /^(subtypes:)(\s+)(.*)$/.exec(t);
  if (subsHead && subsHead[1] !== undefined && subsHead[3] !== undefined) {
    const rest = subsHead[3]
      .replace(/(\d+\s+✓)/g, (m) => green(m))
      .replace(/(\d+\s+✗)/g, (m) => red(m));
    return lead + dim(subsHead[1]) + (subsHead[2] ?? "  ") + rest;
  }
  if (t.startsWith("subtype:") || t.startsWith("subtype [")) {
    let originPart = "";
    let restStart = -1;
    if (t.startsWith("subtype:")) {
      restStart = 8;
    } else {
      let depth = 0;
      for (let i = 8; i < t.length; i++) {
        const ch = t[i];
        if (ch === "[") depth++;
        else if (ch === "]") {
          depth--;
          if (depth === 0 && t[i + 1] === ":") {
            originPart = t.slice(8, i + 1);
            restStart = i + 2;
            break;
          }
        }
      }
    }
    if (restStart >= 0) {
      const subM = /^(\s+)(.*?)(\s+<:\s+)(.*?)(\s+)([✓✗])(.*)$/.exec(t.slice(restStart));
      if (subM && subM[2] !== undefined && subM[3] !== undefined && subM[4] !== undefined && subM[6] !== undefined) {
        const ok = subM[6] === "✓";
        const mark = ok ? boldGreen("✓") : boldRed("✗");
        const tail = subM[7] !== undefined && subM[7] !== "" ? (ok ? dim(subM[7]) : red(subM[7])) : "";
        const slotPrefix = /^((?:%[A-Za-z0-9_.$]+|v\d+|#\d+))(\s+:\s+)(.*)$/.exec(subM[2]);
        const srcCol =
          slotPrefix && slotPrefix[1] !== undefined && slotPrefix[2] !== undefined && slotPrefix[3] !== undefined
            ? cyan(slotPrefix[1]) + dim(slotPrefix[2]) + magenta(slotPrefix[3])
            : magenta(subM[2]);
        const head = originPart !== "" ? dim("subtype ") + yellow(originPart) + dim(":") : dim("subtype:");
        return lead + head + (subM[1] ?? " ") + srcCol + dim(subM[3]) + magenta(subM[4]) + (subM[5] ?? " ") + mark + tail;
      }
    }
  }
  const premM = /^(premise)(\s+)(\[[^\]]+\]:)(\s+)(.*?)(\s+)([✓✗])(.*)$/.exec(t);
  if (premM && premM[1] !== undefined && premM[3] !== undefined && premM[5] !== undefined && premM[7] !== undefined) {
    const ok = premM[7] === "✓";
    const mark = ok ? boldGreen("✓") : boldRed("✗");
    const tail = premM[8] !== undefined && premM[8] !== "" ? dim(premM[8]) : "";
    return lead + dim(premM[1]) + (premM[2] ?? " ") + yellow(premM[3]) + (premM[4] ?? " ") + (ok ? green(premM[5]) : red(premM[5])) + (premM[6] ?? " ") + mark + tail;
  }

  // Work table rows (preserves exact column alignment)
  if (section === "work") {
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

  // Graph & effects headers (including SSA entry params `body greet(v0:name)  (entry ...)`)
  const graphM = /^(body\s+[^\s(]+(?:\([^)]*\))?|closure\s+#\d+\s+\([^)]+\)(?:\([^)]*\))?)(\s{2})(\([^)]+\))$/.exec(t);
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

  // SSA assembly phi block header: `n0(v4:i, v5:n, …):`
  const phiHeadM = /^([▸✗·])?(\s*)(n\d+)(\([^)]*\)):$/.exec(t);
  if (phiHeadM && phiHeadM[3] !== undefined && phiHeadM[4] !== undefined) {
    const marker = phiHeadM[1] ?? "";
    if (marker === "·") return dim(line);
    const mCol = marker === "✗" ? boldRed(marker) : marker === "▸" ? boldYellow(marker) : "";
    const nidCol = marker === "✗" ? boldRed(phiHeadM[3]) : boldCyan(phiHeadM[3]);
    return lead + mCol + (phiHeadM[2] ?? "") + nidCol + colorizeSlotsAndStrings(phiHeadM[4]) + ":";
  }

  // Lowered calculus node (raw `--raw-slots`): `▸ n4   null : null   [→ n0] (flow-entry)  [line 2: ...]`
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
    tail = tail.replace(/throws(?:\s+\([^)]*\))?\s+→\s+n\d+(?:\([^)]*\)|\[[^\]]*\])?/g, (m) => boldRed(m));
    return lead + mCol + (nodeM[2] ?? "") + nidCol + nodeM[4] + termCol + nodeM[6] + contCol + tail;
  }

  // SSA assembly calculus node: `▸ n1:  v1 = "hello, " : "hello, "   → n0  [line 2: ...]`
  const ssaNodeM = /^([▸✗·])?(\s*)(n\d+:)(\s+)(.*)$/.exec(t);
  if (ssaNodeM && ssaNodeM[3] !== undefined && ssaNodeM[4] !== undefined && ssaNodeM[5] !== undefined) {
    const marker = ssaNodeM[1] ?? "";
    if (marker === "·") return dim(line);
    const mCol = marker === "✗" ? boldRed(marker) : marker === "▸" ? boldYellow(marker) : "";
    const nidCol = marker === "✗" ? boldRed(ssaNodeM[3]) : boldCyan(ssaNodeM[3]);
    return lead + mCol + (ssaNodeM[2] ?? "") + nidCol + ssaNodeM[4] + colorizeSsaInstruction(ssaNodeM[5]);
  }

  // Indented instruction line directly below a phi block header
  if (lead.length === 10 && (t.includes("→ n") || t.startsWith("return ") || t.startsWith("throw ") || t.startsWith("if "))) {
    return lead + colorizeSsaInstruction(t);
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

  // External contracts section: keep `- ` list bullets neutral (not dropped-fact red)
  if (section === "contracts") {
    if (t.startsWith("- ")) return lead + yellow("-") + t.slice(1);
    if (t.startsWith("Contracts ") || t.startsWith("Members ")) return lead + dim(t);
    return line;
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
  const fEntryHead = /^(facts on entry:)(\s+)(\d+\s+active)$/.exec(t);
  if (fEntryHead && fEntryHead[1] !== undefined && fEntryHead[3] !== undefined) {
    return lead + dim(fEntryHead[1] + (fEntryHead[2] ?? "") + fEntryHead[3]);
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
  const edgeM = /^(edge)(\s+)(→\s+n\d+(?:\([^)]*\)|\[[^\]]*\])?)(\s+)(.*)$/.exec(t);
  if (edgeM && edgeM[1] !== undefined && edgeM[3] !== undefined && edgeM[5] !== undefined) {
    const rest = edgeM[5].includes("pruned")
      ? ansi("2;33", edgeM[5])
      : replaceMatches(
          colorizeSlotsAndStrings(edgeM[5]),
          /(\()(\+\d+)(\s+)(-\d+)(\))/g,
          (m) => `${dim(m[1] ?? "(")}${green(m[2] ?? "")}${m[3] ?? " "}${red(m[4] ?? "")}${dim(m[5] ?? ")")}`,
        );
    return lead + dim(edgeM[1]) + (edgeM[2] ?? "") + yellow(edgeM[3]) + (edgeM[4] ?? "") + rest;
  }
  if (t === "(not visited)") return lead + dim(t);

  // Lowering operand and binding plans (`%0 = ...`, `if`, `bind`, ...)
  if (t === "prologue:") return lead + dim(t);
  const planM = /^(if|read|write|invoke|methodRead|update|posRead|arrayRest|objectRest|emptyObject|addField|merge|outcome|default|bind|input)\b(.*)$/.exec(t);
  if (planM && planM[1] !== undefined) {
    const rest = replaceMatches(colorizeSlotsAndStrings(planM[2] ?? ""), /«([^»]+)»/g, (m) => `${dim("«")}${bold(m[1] ?? "")}${dim("»")}`);
    return lead + cyan(planM[1]) + rest;
  }
  if (section === "lowering" && lead.length >= 6) {
    return lead + colorizeSlotsAndStrings(t);
  }

  return line;
}

/** Apply readable ANSI terminal colors to progressive inspection text while
 * keeping plain text untouched when `enabled` is false (pipes, `NO_COLOR`, tests). */
export function colorizeInspection(text: string, enabled: boolean): string {
  if (!enabled) return text;
  const isLang = text.startsWith("TScert Lowered Core Calculus");
  let section: "work" | "lowering" | "contracts" | "other" = "other";
  return text
    .split("\n")
    .map((line) => {
      const t = line.trim();
      if (/^──\s+deterministic work\b/.test(t)) section = "work";
      else if (/^──\s+lowering\b/.test(t)) section = "lowering";
      else if (/^──\s+external contracts\b/.test(t)) section = "contracts";
      else if (/^──\s+/.test(t)) section = "other";
      return colorizeInspectionLine(line, section, isLang);
    })
    .join("\n");
}

// ── Programmatic rule catalog (`--rule`, `--rules`, `docs/RULES.md`) ────────

export type CatalogField = {
  name: string;
  type: string;
};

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

export type RuleCatalog = {
  typing: CatalogInductiveRule[];
  evidence: CatalogInductiveRule[];
  arrow: CatalogInductiveRule[];
  arrowCert: CatalogInductiveRule[];
  step: CatalogInductiveRule[];
  arithmetic: CatalogArithRule[];
};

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

/** Invoke `verifier --export rules catalog` and decode the complete rule catalog. */
export function loadRuleCatalog(verifierPath: string): RuleCatalog {
  const res = spawnSync(verifierPath, ["--export", "rules", "catalog"], {
    encoding: "utf8",
    maxBuffer: 16 * 1024 * 1024,
  });
  if (res.status !== 0) {
    throw new Error(`verifier --export rules catalog failed (exit ${res.status ?? -1}): ${(res.stderr || "").trim()}`);
  }
  const parsed: unknown = JSON.parse(res.stdout);
  if (!isObj(parsed)) throw new Error("verifier --export rules catalog did not return a JSON object");
  return {
    typing: decodeInductiveRules(arrField(parsed, "typing")),
    evidence: decodeInductiveRules(arrField(parsed, "evidence")),
    arrow: decodeInductiveRules(arrField(parsed, "arrow")),
    arrowCert: decodeInductiveRules(arrField(parsed, "arrowCert")),
    step: decodeInductiveRules(arrField(parsed, "step")),
    arithmetic: decodeArithRules(arrField(parsed, "arithmetic")),
  };
}

/** Read one balanced Lean term argument starting at `pos`, returning `[arg, nextPos]`. */
function readLeanArg(text: string, start: number): [string, number] | null {
  let i = start;
  while (i < text.length && text[i] === " ") i++;
  if (i >= text.length) return null;
  const ch = text[i];
  if (ch === "(" || ch === "[" || ch === "{" || ch === "⟨") {
    const close = ch === "(" ? ")" : ch === "[" ? "]" : ch === "{" ? "}" : "⟩";
    let depth = 0;
    const begin = i;
    while (i < text.length) {
      const c = text[i];
      if (c === ch) depth++;
      else if (c === close) {
        depth--;
        if (depth === 0) return [text.slice(begin, i + 1), i + 1];
      }
      i++;
    }
    return [text.slice(begin), text.length];
  }
  const begin = i;
  while (i < text.length && text[i] !== " " && text[i] !== ")" && text[i] !== "]" && text[i] !== "}" && text[i] !== "," && text[i] !== ";") {
    if (text[i] === "(" || text[i] === "[" || text[i] === "{") {
      const inner = readLeanArg(text, i);
      if (inner !== null) {
        i = inner[1];
        continue;
      }
    }
    i++;
  }
  return i > begin ? [text.slice(begin, i), i] : null;
}

function stripOuterParens(s: string): string {
  const t = s.trim();
  if (!t.startsWith("(") || !t.endsWith(")")) return t;
  let depth = 0;
  for (let i = 0; i < t.length; i++) {
    if (t[i] === "(") depth++;
    else if (t[i] === ")") {
      depth--;
      if (depth === 0 && i < t.length - 1) return t;
    }
  }
  return t.slice(1, -1).trim();
}

/** Replace every occurrence of a fixed-arity Lean head `head arg1 ... argN` with
 * `render(args)`, respecting nested parentheses/brackets/braces. */
function rewriteLeanApp(text: string, head: string, arity: number, render: (args: readonly string[]) => string): string {
  let out = "";
  let pos = 0;
  while (pos < text.length) {
    const idx = text.indexOf(head, pos);
    if (idx === -1) {
      out += text.slice(pos);
      break;
    }
    const prev = idx > 0 ? text[idx - 1] : " ";
    const afterHead = idx + head.length;
    const next = afterHead < text.length ? text[afterHead] : " ";
    const boundaryBefore = prev === undefined || !/[A-Za-z0-9_.]/.test(prev);
    const boundaryAfter = next === " ";
    if (!boundaryBefore || !boundaryAfter) {
      out += text.slice(pos, afterHead);
      pos = afterHead;
      continue;
    }
    const args: string[] = [];
    let cur = afterHead;
    let ok = true;
    for (let k = 0; k < arity; k++) {
      const r = readLeanArg(text, cur);
      if (r === null) {
        ok = false;
        break;
      }
      args.push(r[0]);
      cur = r[1];
    }
    if (!ok) {
      out += text.slice(pos, afterHead);
      pos = afterHead;
      continue;
    }
    out += text.slice(pos, idx) + render(args);
    pos = cur;
  }
  return out;
}

/** Strip redundant type annotations on bounded universal quantifiers:
 * `∀ (x : SomeType), x ∈ S → P` -> `∀ x ∈ S. P`. */
function simplifyBoundedForalls(text: string): string {
  let s = text;
  let prev = "";
  while (s !== prev) {
    prev = s;
    let out = "";
    let pos = 0;
    while (pos < s.length) {
      const idx = s.indexOf("∀ (", pos);
      if (idx === -1) {
        out += s.slice(pos);
        break;
      }
      const binder = readLeanArg(s, idx + 2);
      if (binder === null || !binder[0].startsWith("(")) {
        out += s.slice(pos, idx + 3);
        pos = idx + 3;
        continue;
      }
      const inner = stripOuterParens(binder[0]);
      const colon = inner.indexOf(" : ");
      const varName = colon === -1 ? "" : inner.slice(0, colon).trim();
      const afterBinder = binder[1];
      if (varName === "" || !/^[A-Za-z_][A-Za-z0-9_']*$/.test(varName) || !s.startsWith(", ", afterBinder)) {
        out += s.slice(pos, idx + 3);
        pos = idx + 3;
        continue;
      }
      const afterComma = afterBinder + 2;
      const memPrefix = `${varName} ∈ `;
      if (!s.startsWith(memPrefix, afterComma)) {
        out += s.slice(pos, idx + 3);
        pos = idx + 3;
        continue;
      }
      const arrowIdx = s.indexOf(" → ", afterComma + memPrefix.length);
      if (arrowIdx === -1) {
        out += s.slice(pos, idx + 3);
        pos = idx + 3;
        continue;
      }
      const coll = s.slice(afterComma + memPrefix.length, arrowIdx).trim();
      out += s.slice(pos, idx) + `∀ ${varName} ∈ ${coll}. `;
      pos = arrowIdx + 3;
    }
    s = out;
  }
  return s;
}

/** Rewrite union-type list concatenation `X ++ Y` to `X | Y` inside a type slot. */
function formatTypeReadable(ty: string): string {
  return ty.replace(/\s+\+\+\s+/g, " | ");
}

/** Format a positive clause in clean mathematical notation. */
function formatClauseReadable(clause: string): string {
  const c = stripOuterParens(clause);
  if (c === "str") return "string";
  if (c === "num") return "number";
  if (c === "bool") return "boolean";
  if (c === "nul") return "null";
  if (c === "undef") return "undefined";
  if (c === "bigint") return "bigint";
  const singleArg = /^(numLit|strLit|boolLit|bigintLit|keyClause)\s+(.+)$/.exec(c);
  if (singleArg && singleArg[1] !== undefined && singleArg[2] !== undefined) {
    return `${singleArg[1]}(${stripOuterParens(singleArg[2])})`;
  }
  if (c.startsWith("arrs ")) {
    const a1 = readLeanArg(c, "arrs ".length);
    const a2 = a1 ? readLeanArg(c, a1[1]) : null;
    if (a1 && a2 && a2[1] === c.length) {
      return a2[0] === "[]" ? `arrs(${stripOuterParens(a1[0])})` : `arrs(${stripOuterParens(a1[0])}; ${stripOuterParens(a2[0])})`;
    }
  }
  if (c.startsWith("list ")) {
    const a1 = readLeanArg(c, "list ".length);
    const a2 = a1 ? readLeanArg(c, a1[1]) : null;
    if (a1 && a2 && a2[1] === c.length) {
      return a2[0] === "[]" ? `list(${stripOuterParens(a1[0])})` : `list(${stripOuterParens(a1[0])}; ${stripOuterParens(a2[0])})`;
    }
  }
  return c;
}

/** Rewrite `head arg1 ... argN` into `name(arg1, ..., argN)` for graph/relation predicates. */
function rewriteGraphPred(text: string, head: string, arity: number, render: (args: readonly string[]) => string): string {
  return rewriteLeanApp(text, head, arity, (args) => render(args.map(stripOuterParens)));
}

/** Render a raw Lean `Prop` premise or conclusion in readable calculus notation
 * while preserving every premise, variable, and side condition verbatim. */
export function formatLeanPropReadable(raw: string): string {
  let s = raw.replace(
    /\b(?:ProgramTyping|PositiveNormalization|PositiveRules|PositiveCertificates|PositiveGraphs|CallEffects|CallArguments|ObjectMerge|ComputedKey|MethodMembers|StorageRole|PayloadRole|Clause|Tag|IndexKeys|Tm)\./g,
    "",
  );
  // Bounded universal quantifiers: `∀ (x : T), x ∈ S → P` -> `∀ x ∈ S. P`
  s = simplifyBoundedForalls(s);
  // Context lookup & update: `Γ[i]? = some A` -> `Γ(i) = A`, `Γ.set i T` -> `Γ[i ↦ T]`
  s = s.replace(/([A-Za-zΓΔ][A-Za-z0-9_.]*)\[([^\]]+)\]\?\s*=\s*some\s+([^\s,.)]+)/g, "$1($2) = $3");
  s = s.replace(/([A-Za-zΓΔ][A-Za-z0-9_.]*)\[([^\]]+)\]\?\s*=\s*none\b/g, "$1($2) = none");
  s = rewriteLeanApp(s, "Γ.set", 2, (args) => `Γ[${stripOuterParens(args[0] ?? "i")} ↦ ${stripOuterParens(args[1] ?? "T")}]`);
  // Core typing & arrow judgments
  s = rewriteLeanApp(s, "HasTyWith G images subtyping", 3, (args) => {
    const ctx = stripOuterParens(args[0] ?? "Γ");
    const tm = formatTermReadable(stripOuterParens(args[1] ?? "t"));
    const ty = formatTypeReadable(stripOuterParens(args[2] ?? "A"));
    return `${ctx} ⊢ ${tm} : ${ty}`;
  });
  s = rewriteLeanApp(s, "CallArrow compat elem R L S", 1, (args) => `L; S ⊢_R ${stripOuterParens(args[0] ?? "q")}`);
  s = rewriteLeanApp(s, "Represents G", 2, (args) => {
    const ty = stripOuterParens(args[0] ?? "T");
    const cl = formatClauseReadable(args[1] ?? "c");
    return `${ty} ≡_G ${cl}`;
  });
  // Subtyping premise
  s = rewriteLeanApp(s, "subtyping.check", 3, (args) => {
    const a = stripOuterParens(args[0] ?? "A");
    const b = stripOuterParens(args[1] ?? "B");
    const c = stripOuterParens(args[2] ?? "cert");
    return `subtyping(${a}, ${b}, ${c})`;
  });
  s = s.replace(/subtyping\(([^,]+), ([^,]+), ([^)]+)\)\s*=\s*true/g, "$1 <: $2  (by $3)");
  // Graph-indexed predicates in uniform `Name_G(args)` style
  s = rewriteGraphPred(s, "Answers G", 3, ([t, k, q]) => `Answers_G(${t}, ${k}) = ${q}`);
  s = rewriteGraphPred(s, "Payload G", 2, ([r, a]) => `Payload_G(${r}, ${a})`);
  s = rewriteGraphPred(s, "OperatorTypes G", 4, ([op, a, b, n]) => `OperatorTypes_G(${op}, ${a}, ${b}, ${n})`);
  s = rewriteGraphPred(s, "KindOffers G", 3, ([k, l, st]) => `KindOffers_G(${k}, ${l}, ${st})`);
  s = rewriteGraphPred(s, "RestParts G", 2, ([p, ps]) => `RestParts_G(${p}, ${ps})`);
  s = rewriteGraphPred(s, "PackedBy G", 2, ([a, t]) => `PackedBy_G(${a}, ${t})`);
  s = rewriteGraphPred(s, "SpreadsInto G", 2, ([a, e]) => `SpreadsInto_G(${a}, ${e})`);
  s = rewriteGraphPred(s, "SourceValues G", 1, ([a]) => `SourceValues_G(${a})`);
  s = rewriteGraphPred(s, "Uninhabited G", 1, ([a]) => `Uninhabited_G(${a})`);
  s = rewriteGraphPred(s, "expand G", 1, ([a]) => `expand_G(${a})`);
  s = rewriteGraphPred(s, "members G", 1, ([a]) => `members_G(${a})`);
  s = rewriteGraphPred(s, "restSigs G", 1, ([a]) => `restSigs_G(${a})`);
  s = rewriteGraphPred(s, "callSigs G", 1, ([a]) => `callSigs_G(${a})`);
  s = rewriteGraphPred(s, "restElem G", 1, ([a]) => `restElem_G(${a})`);
  s = rewriteGraphPred(s, "memberOf G", 2, ([o, k]) => `memberOf_G(${o}, ${k})`);
  s = rewriteGraphPred(s, "viewOf G", 2, ([p, f]) => `viewOf_G(${p}, ${f})`);
  s = rewriteGraphPred(s, "numIn G", 1, ([a]) => `numIn_G(${a})`);
  s = rewriteGraphPred(s, "lengthExcluded G", 1, ([a]) => `lengthExcluded_G(${a})`);
  s = rewriteGraphPred(s, "capturesFree G", 2, ([sc, cs]) => `capturesFree_G(${sc}, ${cs})`);
  s = rewriteGraphPred(s, "allocBuiltins G", 1, ([ps]) => `allocBuiltins_G(${ps})`);
  s = rewriteGraphPred(s, "KeyedOk G", 3, ([k, a, r]) => `KeyedOk_G(${k}, ${a}, ${r})`);
  s = rewriteGraphPred(s, "CoveredCallUsing G images", 2, ([q, c]) => `CoveredCall_G(${q}, ${c})`);
  s = rewriteGraphPred(s, "CoveredRestUsing G images", 2, ([q, c]) => `CoveredRest_G(${q}, ${c})`);
  s = rewriteGraphPred(s, "checkUsing G images", 3, ([o, t, p]) => `check_G(${o}, ${t}, ${p})`);
  s = rewriteGraphPred(s, "Domains R", 2, ([as, bs]) => `Domains_R(${as}, ${bs})`);
  s = rewriteGraphPred(s, "RestFixed elem R", 2, ([st, q]) => `RestFixed_R(${st}, ${q})`);
  // Clean up clause atoms inside `∈ expand_G(B)`
  s = s.replace(/\b(boolLit|numLit|strLit|bigintLit)\s+([^\s,.)∈]+)/g, "$1($2)");
  return s;
}

function formatTermReadable(tm: string): string {
  const t = tm.trim();
  if (t === "nul") return "null";
  if (t === "undef") return "undefined";
  if (t === "tru") return "true";
  if (t === "fls") return "false";
  const single = /^(var|num|str|bigint)\s+(.+)$/.exec(t);
  if (single && single[1] !== undefined && single[2] !== undefined) {
    return `${single[1]}(${stripOuterParens(single[2])})`;
  }
  const splitDot = (): [string, string] | null => {
    if (t.startsWith("(")) {
      const head = readLeanArg(t, 0);
      if (head !== null && t[head[1]] === ".") {
        return [stripOuterParens(head[0]), t.slice(head[1] + 1)];
      }
      return null;
    }
    const m = /^([A-Za-z0-9_]+)\.(.+)$/.exec(t);
    return m && m[1] !== undefined && m[2] !== undefined ? [m[1], m[2]] : null;
  };
  const dotted = splitDot();
  if (dotted !== null) {
    const [recv, rest] = dotted;
    const fmtRecv = formatTermReadable(recv);
    if (rest === "throw") return `throw ${fmtRecv}`;
    if (rest === "lenOf") return `len(${fmtRecv})`;
    if (rest.startsWith("elemAt ")) {
      return `${fmtRecv}[${formatTermReadable(stripOuterParens(rest.slice("elemAt ".length)))}]`;
    }
    if (rest.startsWith("setElem ")) {
      const a1 = readLeanArg(rest, "setElem ".length);
      const a2 = a1 ? readLeanArg(rest, a1[1]) : null;
      if (a1 && a2 && a2[1] === rest.length) {
        return `${fmtRecv}[${formatTermReadable(stripOuterParens(a1[0]))}] := ${formatTermReadable(stripOuterParens(a2[0]))}`;
      }
    }
    if (rest.startsWith("indexAt ")) {
      return `${fmtRecv}[${formatTermReadable(stripOuterParens(rest.slice("indexAt ".length)))}]`;
    }
    if (rest.startsWith("letE ")) {
      return `let ${fmtRecv} in ${formatTermReadable(stripOuterParens(rest.slice("letE ".length)))}`;
    }
    if (rest.startsWith("invoke ")) {
      const a1 = readLeanArg(rest, "invoke ".length);
      const a2 = a1 ? readLeanArg(rest, a1[1]) : null;
      if (a1 && a2 && a2[1] === rest.length) {
        return `${fmtRecv}.call(${formatTermReadable(stripOuterParens(a1[0]))}, ${stripOuterParens(a2[0])})`;
      }
    }
    if (rest.startsWith("construct ")) {
      return `new ${fmtRecv}(${stripOuterParens(rest.slice("construct ".length))})`;
    }
    if (rest.startsWith("ite ")) {
      const a1 = readLeanArg(rest, "ite ".length);
      const a2 = a1 ? readLeanArg(rest, a1[1]) : null;
      if (a1 && a2 && a2[1] === rest.length) {
        return `if ${fmtRecv} then ${formatTermReadable(stripOuterParens(a1[0]))} else ${formatTermReadable(stripOuterParens(a2[0]))}`;
      }
    }
  }
  if (t.startsWith("test ")) {
    const r1 = readLeanArg(t, "test ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    if (r1 && r2 && r2[1] === t.length) {
      return `test(${stripOuterParens(r1[0])}, ${formatTermReadable(stripOuterParens(r2[0]))})`;
    }
  }
  if (t.startsWith("arith ")) {
    const r1 = readLeanArg(t, "arith ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    const r3 = r2 ? readLeanArg(t, r2[1]) : null;
    if (r1 && r2 && r3 && r3[1] === t.length) {
      return `arith(${stripOuterParens(r1[0])}, ${formatTermReadable(stripOuterParens(r2[0]))}, ${formatTermReadable(stripOuterParens(r3[0]))})`;
    }
  }
  if (t.startsWith("setElem ")) {
    const r1 = readLeanArg(t, "setElem ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    const r3 = r2 ? readLeanArg(t, r2[1]) : null;
    if (r1 && r2 && r3 && r3[1] === t.length) {
      return `${formatTermReadable(stripOuterParens(r1[0]))}[${formatTermReadable(stripOuterParens(r2[0]))}] := ${formatTermReadable(stripOuterParens(r3[0]))}`;
    }
  }
  if (t.startsWith("readAt ")) {
    const r1 = readLeanArg(t, "readAt ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    if (r1 && r2 && r2[1] === t.length) return `${formatTermReadable(stripOuterParens(r2[0]))}.${stripOuterParens(r1[0])}`;
  }
  if (t.startsWith("writeAt ")) {
    const r1 = readLeanArg(t, "writeAt ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    const r3 = r2 ? readLeanArg(t, r2[1]) : null;
    if (r1 && r2 && r3 && r3[1] === t.length) {
      return `${formatTermReadable(stripOuterParens(r2[0]))}.${stripOuterParens(r1[0])} := ${formatTermReadable(stripOuterParens(r3[0]))}`;
    }
  }
  if (t.startsWith("lenOf ")) {
    const r1 = readLeanArg(t, "lenOf ".length);
    if (r1 && r1[1] === t.length) return `len(${formatTermReadable(stripOuterParens(r1[0]))})`;
  }
  if (t.startsWith("makeKey ")) {
    const r1 = readLeanArg(t, "makeKey ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    if (r1 && r2 && r2[1] === t.length) {
      return `makeKey(${formatTermReadable(stripOuterParens(r1[0]))}, ${formatTermReadable(stripOuterParens(r2[0]))})`;
    }
  }
  if (t.startsWith("merge ")) {
    const r1 = readLeanArg(t, "merge ".length);
    const r2 = r1 ? readLeanArg(t, r1[1]) : null;
    const r3 = r2 ? readLeanArg(t, r2[1]) : null;
    if (r1 && r2 && r3 && r3[1] === t.length) {
      return `merge(${stripOuterParens(r1[0])}, ${formatTermReadable(stripOuterParens(r2[0]))}, ${formatTermReadable(stripOuterParens(r3[0]))})`;
    }
  }
  return t;
}

const KATEX_SYMBOLS: Readonly<Record<string, string>> = {
  "Γ": "\\Gamma",
  "Δ": "\\Delta",
  "ι": "\\iota",
  "η": "\\eta",
  "⊢": "\\vdash",
  "≡": "\\equiv",
  "∀": "\\forall",
  "∃": "\\exists",
  "∈": "\\in",
  "∉": "\\notin",
  "→": "\\to",
  "⇒": "\\Rightarrow",
  "↦": "\\mapsto",
  "∨": "\\lor",
  "∧": "\\land",
  "≠": "\\ne",
  "≤": "\\le",
  "≥": "\\ge",
  "×": "\\times",
  "⟨": "\\langle",
  "⟩": "\\rangle",
  "·": "\\cdot",
  "∅": "\\varnothing",
  "≐": "\\doteq",
  "…": "\\ldots",
  "¬": "\\neg",
  "|": "\\mid",
};

function escapeKatexText(word: string): string {
  return word.replace(/([_{}%#&$])/g, "\\$1");
}

/** Convert a readable calculus proposition into strict KaTeX-valid LaTeX. */
export function leanPropToKatex(readable: string): string {
  const tokens: { text: string; kind: "atom" | "op" | "space" }[] = [];
  let i = 0;
  while (i < readable.length) {
    if (readable.startsWith("≡_G", i)) {
      tokens.push({ text: "\\equiv_G", kind: "op" });
      i += 3;
      continue;
    }
    if (readable.startsWith("⊢_R", i)) {
      tokens.push({ text: "\\vdash_R", kind: "op" });
      i += 3;
      continue;
    }
    if (readable.startsWith("<:", i)) {
      tokens.push({ text: "\\mathrel{<:}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("++", i)) {
      tokens.push({ text: "\\mathbin{+\\!+}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith(":=", i)) {
      tokens.push({ text: "\\mathrel{:=}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("::", i)) {
      tokens.push({ text: "\\mathbin{::}", kind: "op" });
      i += 2;
      continue;
    }
    if (readable.startsWith("=>", i)) {
      tokens.push({ text: "\\Rightarrow", kind: "op" });
      i += 2;
      continue;
    }
    const ch = readable[i] ?? "";
    const sym = KATEX_SYMBOLS[ch];
    if (sym !== undefined) {
      const isAtom = ch === "Γ" || ch === "Δ" || ch === "ι" || ch === "η" || ch === "∅" || ch === "⟨" || ch === "⟩";
      tokens.push({ text: sym, kind: isAtom ? "atom" : "op" });
      i++;
      continue;
    }
    if (ch === "{") {
      tokens.push({ text: "\\{", kind: "atom" });
      i++;
      continue;
    }
    if (ch === "}") {
      tokens.push({ text: "\\}", kind: "atom" });
      i++;
      continue;
    }
    if (ch === "_" || ch === "%" || ch === "#" || ch === "&" || ch === "$") {
      tokens.push({ text: "\\" + ch, kind: "atom" });
      i++;
      continue;
    }
    if (/[A-Za-z]/.test(ch)) {
      let end = i + 1;
      while (end < readable.length && /[A-Za-z0-9_']/.test(readable[end] ?? "")) end++;
      const word = readable.slice(i, end);
      const subM = /^([A-Za-z][A-Za-z0-9]+)_([GR])$/.exec(word);
      const tex =
        subM && subM[1] !== undefined && subM[2] !== undefined
          ? `\\mathsf{${escapeKatexText(subM[1])}}_${subM[2]}`
          : word.length === 1 || (word.length === 2 && word.endsWith("'"))
            ? word
            : `\\mathsf{${escapeKatexText(word)}}`;
      tokens.push({ text: tex, kind: "atom" });
      i = end;
      continue;
    }
    if (/[0-9]/.test(ch)) {
      let end = i + 1;
      while (end < readable.length && /[0-9]/.test(readable[end] ?? "")) end++;
      tokens.push({ text: readable.slice(i, end), kind: "atom" });
      i = end;
      continue;
    }
    if (/\s/.test(ch)) {
      while (i < readable.length && /\s/.test(readable[i] ?? "")) i++;
      tokens.push({ text: " ", kind: "space" });
      continue;
    }
    const isAtomPunct = ch === "(" || ch === ")" || ch === "[" || ch === "]" || ch === "." || ch === "?" || ch === "!";
    tokens.push({ text: ch, kind: isAtomPunct ? "atom" : "op" });
    i++;
  }
  const out: string[] = [];
  for (let k = 0; k < tokens.length; k++) {
    const tok = tokens[k];
    if (tok === undefined) continue;
    if (tok.kind === "space") {
      const prev = k > 0 ? tokens[k - 1] : undefined;
      const next = k + 1 < tokens.length ? tokens[k + 1] : undefined;
      if (prev !== undefined && next !== undefined && prev.kind === "atom" && next.kind === "atom") {
        out.push("\\, ");
      } else {
        out.push(" ");
      }
    } else {
      const prev = k > 0 ? tokens[k - 1] : undefined;
      if (prev !== undefined && prev.kind === "op" && prev.text.startsWith("\\") && /^[A-Za-z]/.test(tok.text)) {
        out.push(" ");
      }
      out.push(tok.text);
    }
  }
  return out.join("").replace(/\s+/g, " ").trim();
}

/** Group premises into balanced rows so paired premises stay together and single
 * orphan premises do not dangle on a trailing line. */
function packBalancedRows(readablePrems: readonly string[], katexPrems: readonly string[], maxRowChars: number): string[] {
  const n = readablePrems.length;
  if (n === 0) return [];
  const totalLen = readablePrems.reduce((acc, p) => acc + p.length, 0) + 4 * (n - 1);
  if (totalLen <= maxRowChars) return [katexPrems.join(" \\quad ")];

  // Pair each typing premise `Γ ⊢ x : T` with an immediately following `Answers_G(T, ...)`
  // or `T ≡_G ...` constraint into an atomic visual unit when it fits in a row.
  const units: { katex: string; len: number }[] = [];
  for (let i = 0; i < n; i++) {
    const curR = readablePrems[i] ?? "";
    const curK = katexPrems[i] ?? "";
    const nextR = readablePrems[i + 1];
    const nextK = katexPrems[i + 1];
    const isTyping = curR.includes(" ⊢ ");
    const nextConstrains =
      nextR !== undefined &&
      (nextR.startsWith("Answers_G(") || nextR.includes(" ≡_G ")) &&
      curR.length + 4 + nextR.length <= maxRowChars;
    if (isTyping && nextConstrains && nextK !== undefined) {
      units.push({ katex: `${curK} \\quad ${nextK}`, len: curR.length + 4 + nextR.length });
      i++;
    } else {
      units.push({ katex: curK, len: curR.length });
    }
  }

  const packWith = (limit: number): string[] => {
    const out: string[] = [];
    let items: string[] = [];
    let len = 0;
    for (const u of units) {
      if (items.length > 0 && len + 4 + u.len > limit) {
        out.push(items.join(" \\qquad "));
        items = [u.katex];
        len = u.len;
      } else {
        items.push(u.katex);
        len = items.length === 1 ? u.len : len + 4 + u.len;
      }
    }
    if (items.length > 0) out.push(items.join(" \\qquad "));
    return out;
  };

  const greedy = packWith(maxRowChars);
  const minRows = greedy.length;
  let lo = Math.max(...units.map((u) => u.len));
  let hi = maxRowChars;
  let best = greedy;
  while (lo <= hi) {
    const mid = Math.floor((lo + hi) / 2);
    const attempt = packWith(mid);
    if (attempt.length <= minRows) {
      best = attempt;
      hi = mid - 1;
    } else {
      lo = mid + 1;
    }
  }
  return best;
}

/** Render an inductive inference rule (`HasTyWith` or `CallArrow`) as a KaTeX /
 * LaTeX `\frac{...}{...}` math expression (wrapping long premise lists cleanly). */
export function renderRuleMathBlock(rule: CatalogInductiveRule, maxRowChars: number = 88): string {
  const readablePrems = rule.premises.map(formatLeanPropReadable);
  const katexPrems = readablePrems.map(leanPropToKatex);
  const concl = leanPropToKatex(formatLeanPropReadable(rule.conclusion));
  const rows = packBalancedRows(readablePrems, katexPrems, maxRowChars);
  const num =
    rows.length === 0
      ? ""
      : rows.length === 1
        ? rows[0] ?? ""
        : `\\begin{gathered} ${rows.join(" \\\\ ")} \\end{gathered}`;
  return `\\frac{${num}}{${concl}}\\ (\\textsf{${escapeKatexText(rule.name)}})`;
}

function normalizeRuleKey(name: string): string {
  return name.toLowerCase().replace(/[-_\s]/g, "");
}

function wrapPremisesText(prems: readonly string[], width: number): string[] {
  const rows: string[] = [];
  let cur = "";
  for (const p of prems) {
    if (cur.length > 0 && cur.length + 4 + p.length > width) {
      rows.push(cur);
      cur = p;
    } else {
      cur = cur.length === 0 ? p : `${cur}    ${p}`;
    }
  }
  if (cur.length > 0) rows.push(cur);
  return rows;
}

function formatInductiveRuleTerminal(
  rule: CatalogInductiveRule,
  pairedEvidence: CatalogInductiveRule | undefined,
  useColor: boolean,
): string {
  const paint = (fn: (s: string) => string, s: string): string => (useColor ? fn(s) : s);
  const lines: string[] = [];
  lines.push(
    `${paint(bold, "rule")} ${paint(boldCyan, rule.name)}  ${paint(dim, `[${rule.family} · ${rule.declaration}]`)}`,
  );
  if (rule.doc !== "") {
    for (const para of rule.doc.split("\n\n")) {
      lines.push(`  ${para}`);
    }
  }
  if (rule.conclusion !== "") {
    lines.push("");
    const readablePrems = rule.premises.map(formatLeanPropReadable);
    const readableConcl = formatLeanPropReadable(rule.conclusion);
    const premRows = wrapPremisesText(readablePrems, 86);
    const maxW = Math.max(24, readableConcl.length, ...premRows.map((r) => r.length));
    for (const row of premRows) {
      lines.push(`  ${paint(magenta, row)}`);
    }
    lines.push(`  ${paint(dim, "─".repeat(Math.min(maxW, 96)))} ${paint(yellow, `(${rule.name})`)}`);
    lines.push(`  ${paint(boldGreen, readableConcl)}`);
  }
  if (rule.fields.length > 0) {
    lines.push("");
    const fs = rule.fields.map((f) => `(${f.name} : ${f.type})`).join(" ");
    lines.push(`  ${paint(dim, "fields:")} ${paint(cyan, fs)}`);
  }
  if (pairedEvidence !== undefined) {
    const fs =
      pairedEvidence.fields.length === 0
        ? "(no extra fields)"
        : pairedEvidence.fields.map((f) => `(${f.name} : ${f.type})`).join(" ");
    lines.push("");
    lines.push(`  ${paint(dim, "evidence:")} ${paint(cyan, `${pairedEvidence.declaration}`)} ${paint(dim, fs)}`);
  }
  lines.push(`  ${paint(dim, "proved by:")} ${paint(green, rule.soundness)}`);
  return lines.join("\n") + "\n";
}

function formatArithRuleTerminal(rule: CatalogArithRule, useColor: boolean): string {
  const paint = (fn: (s: string) => string, s: string): string => (useColor ? fn(s) : s);
  const lines: string[] = [];
  lines.push(
    `${paint(bold, "rule")} ${paint(boldCyan, rule.name)}  ${paint(dim, `[arithmetic/${rule.display} · ${rule.declaration}]`)}`,
  );
  lines.push(`  ${paint(dim, "operation:")} ${paint(yellow, rule.operation)}`);
  if (rule.variables.length > 0) {
    const vars = rule.variables.map((v) => `${v.var} : ${v.sort} (${v.role})`).join(", ");
    lines.push(`  ${paint(dim, "variables:")} ${vars}`);
  }
  if (rule.constant !== null) {
    lines.push(`  ${paint(dim, "constant:")} ${rule.constant}`);
  }
  lines.push("");
  const premRows = rule.premises.length === 0 ? ["(no linear premises)"] : wrapPremisesText(rule.premises, 86);
  const conclParts = [...rule.conclusion, ...rule.atoms.map((a) => a.replace(/`/g, ""))];
  const conclLine = conclParts.length === 0 ? "(none)" : conclParts.join(",  ");
  const maxW = Math.max(24, conclLine.length, ...premRows.map((r) => r.length));
  for (const row of premRows) {
    lines.push(`  ${paint(magenta, row)}`);
  }
  lines.push(`  ${paint(dim, "─".repeat(Math.min(maxW, 96)))} ${paint(yellow, `(${rule.name})`)}`);
  lines.push(`  ${paint(boldGreen, conclLine)}`);
  if (rule.effect.length > 0) {
    lines.push(`  ${paint(dim, "effect:")} ${rule.effect.join(", ")}`);
  }
  if (rule.allocates) {
    lines.push(`  ${paint(dim, "allocates:")} fresh result`);
  }
  const evText =
    rule.evidence.kind === "proved"
      ? `${paint(dim, "proved by:")} ${paint(green, rule.evidence.proof)}`
      : `${paint(dim, "assumed of:")} ${paint(yellow, rule.evidence.contracts.join(", "))}`;
  lines.push(`  ${evText}`);
  if (rule.lemmas.length > 0) {
    lines.push(`  ${paint(dim, "model lemmas:")} ${rule.lemmas.join(", ")}`);
  }
  return lines.join("\n") + "\n";
}

function firstSentence(doc: string): string {
  const clean = doc.replace(/\s+/g, " ").trim();
  if (clean === "") return "";
  const dot = clean.indexOf(". ");
  const cut = dot !== -1 && dot < 110 ? clean.slice(0, dot + 1) : clean.slice(0, 110);
  return cut.length < clean.length && !cut.endsWith(".") ? cut + "…" : cut;
}

/** Run `--rule <name>` or `--rules [filter]` against the verifier's exported catalog. */
export function runRuleQuery(
  verifierPath: string,
  ruleName: string | null,
  rulesFilter: string | null,
  asJson: boolean,
  useColor: boolean,
): { ok: boolean; text: string } {
  const catalog = loadRuleCatalog(verifierPath);
  const paint = (fn: (s: string) => string, s: string): string => (useColor ? fn(s) : s);

  if (ruleName !== null) {
    const target = normalizeRuleKey(ruleName);
    const evByName = new Map(catalog.evidence.map((e) => [e.name, e]));
    const certByName = new Map(catalog.arrowCert.map((e) => [e.name, e]));
    const matchesInductive: { rule: CatalogInductiveRule; paired: CatalogInductiveRule | undefined }[] = [];
    const seenPrimary = new Set<string>();
    for (const r of catalog.typing) {
      if (normalizeRuleKey(r.name) === target || normalizeRuleKey(r.declaration) === target) {
        matchesInductive.push({ rule: r, paired: evByName.get(r.name) });
        seenPrimary.add(`typing:${r.name}`);
      }
    }
    for (const r of catalog.arrow) {
      if (normalizeRuleKey(r.name) === target || normalizeRuleKey(r.declaration) === target) {
        matchesInductive.push({ rule: r, paired: certByName.get(r.name) });
        seenPrimary.add(`arrow:${r.name}`);
      }
    }
    for (const r of catalog.step) {
      if (normalizeRuleKey(r.name) === target || normalizeRuleKey(r.declaration) === target) {
        matchesInductive.push({ rule: r, paired: undefined });
      }
    }
    for (const r of catalog.evidence) {
      if (!seenPrimary.has(`typing:${r.name}`) && (normalizeRuleKey(r.name) === target || normalizeRuleKey(r.declaration) === target)) {
        matchesInductive.push({ rule: r, paired: undefined });
      }
    }
    const matchesArith = catalog.arithmetic.filter(
      (r) =>
        normalizeRuleKey(r.name) === target ||
        normalizeRuleKey(r.declaration) === target ||
        normalizeRuleKey(r.declaration.split(".").at(-1) ?? "") === target,
    );

    if (matchesInductive.length === 0 && matchesArith.length === 0) {
      const allNames = [
        ...catalog.typing.map((r) => r.name),
        ...catalog.evidence.map((r) => r.name),
        ...catalog.arrow.map((r) => r.name),
        ...catalog.step.map((r) => r.name),
        ...catalog.arithmetic.map((r) => r.name),
      ];
      const unique = [...new Set(allNames)];
      const near = unique.filter((n) => normalizeRuleKey(n).includes(target) || target.includes(normalizeRuleKey(n))).slice(0, 12);
      const hint = near.length > 0 ? `\nDid you mean: ${near.join(", ")}?` : "\nRun `--rules` to list all rules.";
      return { ok: false, text: `error: unknown rule '${ruleName}'${hint}\n` };
    }

    if (asJson) {
      return {
        ok: true,
        text:
          JSON.stringify(
            {
              query: ruleName,
              rules: [
                ...matchesInductive.map(({ rule, paired }) => ({ ...rule, ...(paired !== undefined ? { evidence: paired } : {}) })),
                ...matchesArith,
              ],
            },
            null,
            2,
          ) + "\n",
      };
    }

    const blocks = [
      ...matchesInductive.map(({ rule, paired }) => formatInductiveRuleTerminal(rule, paired, useColor)),
      ...matchesArith.map((r) => formatArithRuleTerminal(r, useColor)),
    ];
    return { ok: true, text: blocks.join("\n") };
  }

  // `--rules [filter]` listing
  const filter = (rulesFilter ?? "").trim().toLowerCase();
  const isFamilyFilter = ["typing", "evidence", "arrow", "step", "arithmetic"].includes(filter);
  const keepFamily = (fam: string): boolean => !isFamilyFilter || fam === filter;
  const keepName = (name: string, doc: string): boolean =>
    filter === "" || isFamilyFilter || name.toLowerCase().includes(filter) || doc.toLowerCase().includes(filter);

  const filtered = {
    typing: keepFamily("typing") ? catalog.typing.filter((r) => keepName(r.name, r.doc)) : [],
    evidence: keepFamily("evidence") ? catalog.evidence.filter((r) => keepName(r.name, r.doc)) : [],
    arrow: keepFamily("arrow") ? catalog.arrow.filter((r) => keepName(r.name, r.doc)) : [],
    step: keepFamily("step") ? catalog.step.filter((r) => keepName(r.name, r.doc)) : [],
    arithmetic: keepFamily("arithmetic") ? catalog.arithmetic.filter((r) => keepName(r.name, r.operation)) : [],
  };

  if (asJson) {
    return { ok: true, text: JSON.stringify(filtered, null, 2) + "\n" };
  }

  const shownEvidence = filtered.evidence.filter(
    (e) => !filtered.typing.some((t) => t.name === e.name) || filter === "evidence",
  );
  const lines: string[] = [];
  const total =
    filtered.typing.length +
    shownEvidence.length +
    filtered.arrow.length +
    filtered.step.length +
    filtered.arithmetic.length;
  const headerSuffix = filter === "" ? "" : ` matching '${filter}'`;
  lines.push(
    `${paint(boldYellow, `── TScert rules (${total}${headerSuffix}) ──`)}  ${paint(dim, "(run `--rule <name>` for full premises and proof)")}`,
  );
  const addSection = (title: string, items: readonly { name: string; summary: string }[]): void => {
    if (items.length === 0) return;
    lines.push("");
    lines.push(`${paint(bold, title)} ${paint(dim, `(${items.length})`)}`);
    for (const item of items) {
      const sum = item.summary === "" ? "" : `  ${paint(dim, item.summary)}`;
      lines.push(`  ${paint(cyan, item.name.padEnd(18))}${sum}`);
    }
  };
  addSection(
    "Expression typing (HasTyWith)",
    filtered.typing.map((r) => ({ name: r.name, summary: firstSentence(r.doc) || formatLeanPropReadable(r.conclusion) })),
  );
  addSection(
    "Derivation certificates (Rule)",
    shownEvidence.map((r) => ({
      name: r.name,
      summary: firstSentence(r.doc) || (r.fields.length === 0 ? "(unit tag)" : r.fields.map((f) => `${f.name}: ${f.type}`).join(", ")),
    })),
  );
  addSection(
    "Arrow subtyping (CallArrow / ArrowCert)",
    filtered.arrow.map((r) => ({ name: r.name, summary: firstSentence(r.doc) || formatLeanPropReadable(r.conclusion) })),
  );
  addSection(
    "Heap step evidence (StepEvidence)",
    filtered.step.map((r) => ({
      name: r.name,
      summary: firstSentence(r.doc) || r.fields.map((f) => `${f.name}: ${f.type}`).join(", "),
    })),
  );
  addSection(
    "Arithmetic, string, view & library step rules (ArithmeticRules)",
    filtered.arithmetic.map((r) => ({ name: r.name, summary: `${r.display} · ${r.operation}` })),
  );
  return { ok: true, text: lines.join("\n") + "\n" };
}
