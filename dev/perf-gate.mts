// The single pass's performance gate (docs/drafts/deterministic-work-metric.md):
// a fixed set of units, each captured through the single-pass route (its
// fragment kept), then checked through the per-SCC scheduler (`scheduleUnits`
// over `--unit-worker`), compared with dev/perf-baseline.json.
//   node dev/perf-gate.mts [pretext-dir] [--update | --add]
// Defaults to the in-repo Pretext suite at `tests/pretext`.
// `--add` writes the baseline of the units it lacks, keeping the others'.
// A regression is a verdict other than the baseline's, any deterministic
// `UnitWork` counter above its baseline by more than the work tolerance, or
// the pass's CPU time (best of 3) above its baseline by more than the CPU
// tolerance and slack. Prints one table and each regression; exits 1 on any.
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { cases } from "../pipeline/cases.mts";
import { checkApart, sourceKey } from "../pipeline/verify-source.mts";
import { Recorder, unitWorkFields, type UnitWork } from "../pipeline/stages.mts";
import { scheduleUnits, type ScheduledUnitLine } from "../pipeline/unit-scheduler.mts";

const root = resolve(import.meta.dirname, "..");
const baselinePath = join(root, "dev/perf-baseline.json");
const concurrency = Math.max(1, Math.min(6, availableParallelism()));

/** A unit of the gate: a function of a pretext file or of a pipeline case. */
type GateUnit = { name: string; unit: string } & ({ pretext: string } | { case: string });
const units: GateUnit[] = [
  { name: "pretext measureAnalysis", pretext: "prepare.ts", unit: "measureAnalysis" },
  { name: "pretext prepareRichInline", pretext: "rich-inline.ts", unit: "prepareRichInline" },
  { name: "pretext buildEngineProfile", pretext: "measurement.ts", unit: "buildEngineProfile" },
  { name: "loop with bounds", case: "pretext-clause-locals", unit: "scan" },
  { name: "loop over a parent chain", case: "blocker-compiler-api-grandparent-loop", unit: "use" },
  { name: "call in a loop", case: "blocker-pretext-loop-cell-call-result", unit: "extraSpacings" },
  { name: "union narrowing", case: "field-equality-union", unit: "kindOf" },
  { name: "logical narrowing", case: "logical-narrowing-past-reads", unit: "digits" },
  { name: "class", case: "class-values", unit: "fresh" },
  { name: "promise", case: "promise-then", unit: "show" },
  { name: "async", case: "async-await", unit: "chained" },
  { name: "handler", case: "try-catch", unit: "handled" },
  { name: "exceptional footprint", case: "exceptional-footprint-handler", unit: "largest" },
];

type WorkKey = (typeof unitWorkFields)[number];
type Measured = { verdict: string; refusal: string; cpuMs: number; wallMs: number; work: UnitWork };
type Baseline = {
  tolerance: number;
  workTolerance: number;
  slackMs: number;
  units: Record<string, { verdict: string; cpuMs: number; work: UnitWork }>;
};

const zeroWork = (): UnitWork => ({
  heartbeats: 0,
  jsonBytesIn: 0,
  graphRuns: 0,
  graphSteps: 0,
  proposalRuns: 0,
  subtypeChecks: 0,
  subtypeSteps: 0,
  narrowSlices: 0,
  elaborationRuns: 0,
  rowTableRows: 0,
});

function addWork(acc: UnitWork, w: UnitWork): void {
  acc.heartbeats += w.heartbeats;
  acc.jsonBytesIn += w.jsonBytesIn;
  acc.graphRuns += w.graphRuns;
  acc.graphSteps += w.graphSteps;
  acc.proposalRuns += w.proposalRuns;
  acc.subtypeChecks += w.subtypeChecks;
  acc.subtypeSteps += w.subtypeSteps;
  acc.narrowSlices += w.narrowSlices;
  acc.elaborationRuns += w.elaborationRuns;
  acc.rowTableRows += w.rowTableRows;
}

/** A JSON object's numeric field, or 0. */
function numberField(value: unknown, key: string): number {
  if (typeof value !== "object" || value === null || !(key in value)) return 0;
  const v: unknown = Object.entries(value).find(([k]) => k === key)?.[1];
  return typeof v === "number" ? v : 0;
}

function readWorkObject(value: unknown): UnitWork {
  return {
    heartbeats: numberField(value, "heartbeats"),
    jsonBytesIn: numberField(value, "jsonBytesIn"),
    graphRuns: numberField(value, "graphRuns"),
    graphSteps: numberField(value, "graphSteps"),
    proposalRuns: numberField(value, "proposalRuns"),
    subtypeChecks: numberField(value, "subtypeChecks"),
    subtypeSteps: numberField(value, "subtypeSteps"),
    narrowSlices: numberField(value, "narrowSlices"),
    elaborationRuns: numberField(value, "elaborationRuns"),
    rowTableRows: numberField(value, "rowTableRows"),
  };
}

/** The baseline file, read field by field; null where there is none. */
function readBaseline(): Baseline | null {
  let text: string;
  try {
    text = readFileSync(baselinePath, "utf8");
  } catch {
    return null;
  }
  const value: unknown = JSON.parse(text);
  if (typeof value !== "object" || value === null || !("units" in value) || !("tolerance" in value)) return null;
  const tolerance = typeof value.tolerance === "number" ? value.tolerance : 0.3;
  const workTolerance = "workTolerance" in value && typeof value.workTolerance === "number" ? value.workTolerance : 0.05;
  const slackMs = "slackMs" in value && typeof value.slackMs === "number" ? value.slackMs : 20;
  const out: Baseline = { tolerance, workTolerance, slackMs, units: {} };
  if (typeof value.units !== "object" || value.units === null) return out;
  for (const [name, u] of Object.entries(value.units)) {
    if (typeof u !== "object" || u === null) continue;
    const verdict = "verdict" in u && typeof u.verdict === "string" ? u.verdict : "";
    const rawWork = "work" in u ? u.work : {};
    out.units[name] = { verdict, cpuMs: numberField(u, "cpuMs"), work: readWorkObject(rawWork) };
  }
  return out;
}

/** A unit's fragment and file key, captured through the single-pass route. */
async function capture(u: GateUnit, pretextRoot: string, workDir: string): Promise<{ dir: string; key: string }> {
  let source: string;
  let project: string | undefined;
  let typescriptErrors = false;
  if ("pretext" in u) {
    source = join(pretextRoot, "src", u.pretext);
    project = pretextRoot;
  } else {
    const c = cases.find((x) => x.file === u.case);
    if (c === undefined) throw Error(`no case ${u.case}`);
    source = join(root, "pipeline/examples", `${c.file}.ts`);
    project = c.project ? resolve(root, c.project) : undefined;
    typescriptErrors = c.typescriptErrors ?? false;
  }
  using outcome = await checkApart(source, project, typescriptErrors, undefined, true, { omitted: [], select: [u.unit] });
  const dir = join(workDir, u.name.replace(/[^A-Za-z0-9]+/g, "-"));
  mkdirSync(dir, { recursive: true });
  copyFileSync(join(outcome.artifacts, "fragment.json"), join(dir, "fragment.json"));
  return { dir, key: sourceKey(outcome.artifacts) };
}

/** The verifier run over a captured unit via `scheduleUnits`, summing CPU time
 * and deterministic `UnitWork` across its `"unit"` records. */
function verify(dir: string, key: string, unit: string, forceCold: boolean):
    { lines: readonly ScheduledUnitLine[]; cpuMs: number; wallMs: number; work: UnitWork; missingWork: boolean } {
  const fragmentPath = join(dir, "fragment.json");
  const fragmentJson = readFileSync(fragmentPath, "utf8");
  const recorder = new Recorder(join(dir, "invocations.jsonl"));
  const started = performance.now();
  const scheduled = scheduleUnits({
    fragmentPath,
    fragmentJson,
    fileKey: key,
    select: [unit],
    fuel: 12,
    rounds: 4096,
    force: [],
    counting: false,
    familySelection: "",
    limitMs: 60_000,
    storeForce: forceCold,
    recorder,
    concurrency,
  });
  const wallMs = performance.now() - started;
  if (scheduled.kind !== "verdicts") throw Error(`perf-gate ${unit}: ${scheduled.detail}`);
  let cpuMs = 0;
  let missingWork = false;
  const work = zeroWork();
  for (const r of recorder.records) {
    if (r.stage !== "unit") continue;
    if ("userMs" in r.cpu) cpuMs += r.cpu.userMs + r.cpu.systemMs;
    if (r.work !== undefined) addWork(work, r.work);
    else if (r.execution === "replayed") missingWork = true;
  }
  return { lines: scheduled.lines, cpuMs, wallMs, work, missingWork };
}

/** The pass over a captured unit: its verdict, deterministic work, and best CPU
 * time across `repeat` runs (asserting exact integer determinism across runs). */
function measure(u: GateUnit, dir: string, key: string, repeat: number, forceCold: boolean): Measured {
  const runOnce = (coldRun: boolean) => {
    const r = verify(dir, key, u.unit, coldRun);
    return !coldRun && r.missingWork ? verify(dir, key, u.unit, true) : r;
  };
  const runs = Array.from({ length: repeat }, () => runOnce(forceCold));
  const first = runs[0];
  if (first === undefined) throw Error(`perf-gate ${u.name}: no runs`);
  for (let i = 1; i < runs.length; i++) {
    const r = runs[i];
    if (r === undefined) continue;
    for (const k of unitWorkFields) {
      if (r.work[k] !== first.work[k]) {
        throw Error(`perf-gate ${u.name}: non-deterministic ${k}: run 0 had ${first.work[k]}, run ${i} had ${r.work[k]}`);
      }
    }
  }
  let verdict = "missing", refusal = "";
  for (const v of first.lines) {
    if (!v.unit.startsWith(`${u.unit}@`)) continue;
    if ("accepted" in v && v.accepted) verdict = "verified";
    else if ("refusal" in v) {
      refusal = v.refusal.replace(/\s+/g, " ").slice(0, 160);
      verdict = /not handled/.test(v.refusal) ? "not handled" : "refused";
    }
  }
  const best = runs.reduce((a, b) => (b.cpuMs < a.cpuMs ? b : a));
  return { verdict, refusal, cpuMs: Math.round(best.cpuMs), wallMs: Math.round(best.wallMs), work: first.work };
}

const args = process.argv.slice(2);
const add = args.includes("--add");
const update = args.includes("--update") || add;
const cold = args.includes("--cold");
const runsArg = args.find((a) => a.startsWith("--runs="));
const repeat = runsArg !== undefined ? Math.max(1, Number(runsArg.slice("--runs=".length))) : 1;
const pretextArg = args.find((a) => !a.startsWith("--"));
const pretextRoot = resolve(pretextArg ?? join(root, "tests/pretext"));
const started = performance.now();
const workDir = mkdtempSync(join(tmpdir(), "perf-gate-"));
const prevRetry = process.env["TSCERT_RETRY_TIMEOUTS"];
// Retry any previously cached timeout and bypass file-fast-path so every unit
// reports its own per-unit CPU time and deterministic UnitWork.
process.env["TSCERT_RETRY_TIMEOUTS"] = "1";
try {
  // Capture sequentially for Pretext files so shared callees populate the
  // content-addressed stage store once instead of racing in parallel, then
  // capture the remaining independent pipeline cases in parallel.
  const captured: ({ dir: string; key: string } | undefined)[] = Array.from({ length: units.length }, () => undefined);
  for (const [i, u] of units.entries()) {
    if ("pretext" in u) captured[i] = await capture(u, pretextRoot, workDir);
  }
  await Promise.all(
    units.map(async (u, i) => {
      if (!("pretext" in u)) captured[i] = await capture(u, pretextRoot, workDir);
    }),
  );
  const captureMs = performance.now() - started;
  const measured = new Map<string, Measured>();
  for (const [i, u] of units.entries()) {
    const cap = captured[i];
    if (cap === undefined) continue;
    // Verify exact 0% integer determinism across 2 cold runs on the first fast unit even when repeat === 1.
    const determinismCheck = repeat === 1 && !("pretext" in u) && u.case === "field-equality-union";
    const count = determinismCheck ? 2 : repeat;
    const forceCold = cold || repeat > 1 || determinismCheck;
    measured.set(u.name, measure(u, cap.dir, cap.key, count, forceCold));
  }
  const baseline = readBaseline();
  const tolerance = baseline?.tolerance ?? 0.3;
  const workTolerance = baseline?.workTolerance ?? 0.05;
  const slackMs = baseline?.slackMs ?? 20;
  const regressions: string[] = [];
  const shown: readonly WorkKey[] = [
    "heartbeats", "subtypeSteps", "subtypeChecks", "narrowSlices",
    "graphSteps", "graphRuns", "proposalRuns", "elaborationRuns", "rowTableRows", "jsonBytesIn",
  ];
  const header = ["unit", "verdict", ...shown, "cpu ms", "wall ms"];
  const rows: string[][] = [header];
  for (const u of units) {
    const m = measured.get(u.name);
    if (m === undefined) continue;
    const b = baseline?.units[u.name];
    const with_ = (v: number | string, w: number | string | undefined): string => (w === undefined ? `${v}` : `${v}/${w}`);
    rows.push([
      u.name,
      with_(m.verdict, b?.verdict),
      ...shown.map((k) => with_(m.work[k], b?.work[k])),
      with_(m.cpuMs, b?.cpuMs),
      `${m.wallMs}`,
    ]);
    if (b === undefined) {
      if (!update) regressions.push(`${u.name}: no baseline`);
      continue;
    }
    if (m.verdict !== b.verdict) regressions.push(`${u.name}: verdict ${m.verdict}, baseline ${b.verdict} ${m.refusal}`);
    for (const k of unitWorkFields) {
      const limit = Math.ceil(b.work[k] * (1 + workTolerance));
      if (m.work[k] > limit)
        regressions.push(`${u.name}: ${k} ${m.work[k]} above baseline ${b.work[k]} (limit ${limit})`);
    }
    if (m.cpuMs > Math.max(b.cpuMs * (1 + tolerance), b.cpuMs + slackMs))
      regressions.push(`${u.name}: CPU ${m.cpuMs} ms above its baseline ${b.cpuMs} ms by more than ${Math.round(tolerance * 100)}% and ${slackMs} ms`);
  }
  const widths = header.map((_, j) => Math.max(...rows.map((r) => (r[j] ?? "").length)));
  for (const r of rows) process.stdout.write(r.map((c, j) => c.padEnd(widths[j] ?? 0)).join("  ").trimEnd() + "\n");
  process.stdout.write(
    `measured value/baseline; deterministic UnitWork (tolerance ${Math.round(workTolerance * 100)}%, runs=${repeat}); ` +
    `CPU (tolerance ${Math.round(tolerance * 100)}% or ${slackMs} ms); ` +
    `capture ${(captureMs / 1000).toFixed(1)} s, total ${((performance.now() - started) / 1000).toFixed(1)} s\n`,
  );
  if (update) {
    const out: Baseline = { tolerance, workTolerance, slackMs, units: add ? { ...baseline?.units } : {} };
    for (const u of units) {
      const m = measured.get(u.name);
      if (m !== undefined && !(add && out.units[u.name] !== undefined))
        out.units[u.name] = { verdict: m.verdict, cpuMs: m.cpuMs, work: m.work };
    }
    writeFileSync(baselinePath, JSON.stringify(out, null, 2) + "\n");
    process.stdout.write(`baseline written: ${baselinePath}\n`);
  }
  for (const r of regressions) process.stdout.write(`regression: ${r}\n`);
  process.exitCode = regressions.length === 0 || update ? 0 : 1;
} finally {
  if (prevRetry === undefined) delete process.env["TSCERT_RETRY_TIMEOUTS"];
  else process.env["TSCERT_RETRY_TIMEOUTS"] = prevRetry;
  rmSync(workDir, { recursive: true, force: true });
}
