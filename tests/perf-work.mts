// Fast, hardware-independent performance regression tests over deterministic
// `UnitWork` (`docs/drafts/deterministic-work-metric.md`):
//   1. Exact 0.00% determinism across repeated uncached runs.
//   2. Stage-store replay and `file-fast-path` preservation of `UnitWork`.
//   3. Asymptotic scaling (N=8 vs N=24 discriminated-union narrowing) and
//      subtypeSteps/subtypeChecks structural ratio (catches triple-probe and
//      super-linear union subtyping regressions).
//   4. Deterministic work ceilings across representative pipeline cases.
//   node tests/perf-work.mts
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { cases } from "../pipeline/cases.mts";
import { checkApart, invocationLog, sourceKey } from "../pipeline/verify-source.mts";
import { readInvocationLog, Recorder, unitWorkFields, type UnitWork } from "../pipeline/stages.mts";
import { scheduleUnits } from "../pipeline/unit-scheduler.mts";

const root = resolve(import.meta.dirname, "..");

const zeroWork = (): UnitWork => ({
  heartbeats: 0, jsonBytesIn: 0, graphRuns: 0, graphSteps: 0, proposalRuns: 0,
  subtypeChecks: 0, subtypeSteps: 0, narrowSlices: 0, elaborationRuns: 0, rowTableRows: 0,
});

function sumWork(items: readonly UnitWork[]): UnitWork {
  const out = zeroWork();
  for (const w of items) {
    out.heartbeats += w.heartbeats;
    out.jsonBytesIn += w.jsonBytesIn;
    out.graphRuns += w.graphRuns;
    out.graphSteps += w.graphSteps;
    out.proposalRuns += w.proposalRuns;
    out.subtypeChecks += w.subtypeChecks;
    out.subtypeSteps += w.subtypeSteps;
    out.narrowSlices += w.narrowSlices;
    out.elaborationRuns += w.elaborationRuns;
    out.rowTableRows += w.rowTableRows;
  }
  return out;
}

/** Capture a pipeline case's fragment once and run `scheduleUnits` forced cold. */
async function measureCase(caseFile: string, select: string[], repeat: number = 1): Promise<UnitWork[]> {
  const entry = cases.find((c) => c.file === caseFile);
  if (entry === undefined) throw Error(`perf-work: unknown case ${caseFile}`);
  const source = join(root, "pipeline/examples", `${entry.file}.ts`);
  const project = entry.project ? resolve(root, entry.project) : undefined;
  using outcome = await checkApart(source, project, entry.typescriptErrors ?? false, undefined, true, { omitted: [], select });
  if (outcome.status !== "verified") throw Error(`perf-work: ${caseFile} failed to verify: ${outcome.detail}`);
  const fragmentPath = join(outcome.artifacts, "fragment.json");
  const fragmentJson = readFileSync(fragmentPath, "utf8");
  const fileKey = sourceKey(outcome.artifacts);
  const results: UnitWork[] = [];
  for (let i = 0; i < repeat; i++) {
    const recorder = new Recorder(null);
    const scheduled = scheduleUnits({
      fragmentPath,
      fragmentJson,
      fileKey,
      select,
      fuel: 12,
      rounds: 4096,
      force: [],
      counting: false,
      familySelection: "",
      limitMs: 60_000,
      storeForce: true,
      recorder,
      concurrency: 1,
    });
    assert.equal(scheduled.kind, "verdicts", `perf-work: ${caseFile} scheduleUnits failed`);
    const works = recorder.records
      .filter((r) => r.stage === "unit" && r.work !== undefined)
      .map((r) => r.work)
      .filter((w): w is UnitWork => w !== undefined);
    assert.ok(works.length > 0, `perf-work: ${caseFile} recorded no UnitWork`);
    results.push(sumWork(works));
  }
  return results;
}

/** Generate a strict discriminated-union narrowing benchmark with `n` arms. */
function unionBenchmarkSource(n: number): string {
  const arms = Array.from({ length: n }, (_, i) => `  | { readonly kind: "k${i}"; readonly v${i}: number }`).join("\n");
  const branches = Array.from({ length: n }, (_, i) =>
    `  if (x.kind === "k${i}") return x.v${i};`).join("\n");
  return [
    `export type U${n} =`,
    `${arms};`,
    ``,
    `export function pick${n}(x: U${n}): number {`,
    branches,
    `  return 0;`,
    `}`,
    ``,
  ].join("\n");
}

async function measureSyntheticUnion(dir: string, n: number): Promise<UnitWork> {
  const file = join(dir, `union-${n}.ts`);
  writeFileSync(file, unionBenchmarkSource(n));
  using outcome = await checkApart(file, dir, false, undefined, true, { omitted: [], select: [`pick${n}`] });
  if (outcome.status !== "verified") throw Error(`perf-work: synthetic union N=${n} failed: ${outcome.detail}`);
  const fragmentPath = join(outcome.artifacts, "fragment.json");
  const fragmentJson = readFileSync(fragmentPath, "utf8");
  const fileKey = sourceKey(outcome.artifacts);
  const recorder = new Recorder(null);
  const scheduled = scheduleUnits({
    fragmentPath,
    fragmentJson,
    fileKey,
    select: [`pick${n}`],
    fuel: 12,
    rounds: 4096,
    force: [],
    counting: false,
    familySelection: "",
    limitMs: 60_000,
    storeForce: true,
    recorder,
    concurrency: 1,
  });
  assert.equal(scheduled.kind, "verdicts", `perf-work: synthetic union N=${n} scheduleUnits failed`);
  const works = recorder.records
    .filter((r) => r.stage === "unit" && r.work !== undefined)
    .map((r) => r.work)
    .filter((w): w is UnitWork => w !== undefined);
  assert.ok(works.length > 0, `perf-work: synthetic union N=${n} recorded no UnitWork`);
  return sumWork(works);
}

async function main(): Promise<void> {
  const workDir = mkdtempSync(join(tmpdir(), "tscert-perf-work-"));
  const prevStore = process.env["TSCERT_STAGE_STORE"];
  try {
    // Isolate stage-store replay tests from the user's cache.
    const storeDir = join(workDir, "store");
    mkdirSync(storeDir, { recursive: true });
    process.env["TSCERT_STAGE_STORE"] = storeDir;

    // 1. Exact determinism across repeated uncached runs (0.00% variance).
    for (const [caseFile, fn] of [
      ["field-equality-union", "kindOf"],
      ["pretext-clause-locals", "scan"],
    ] as const) {
      const [w1, w2] = await measureCase(caseFile, [fn], 2);
      assert.ok(w1 !== undefined && w2 !== undefined);
      assert.deepEqual(w2, w1, `${caseFile}: non-deterministic UnitWork across two cold runs`);
      assert.ok(w1.heartbeats > 0, `${caseFile}: heartbeats must be positive`);
      assert.ok(w1.jsonBytesIn > 0, `${caseFile}: jsonBytesIn must be positive`);
      assert.ok(w1.graphRuns >= 1 && w1.graphSteps > 0, `${caseFile}: graph work must be positive`);
    }
    process.stdout.write("determinism: 0% variance across all 10 UnitWork fields on repeated cold runs\n");

    // 2. Replay and `file-fast-path` preserve exact `UnitWork`.
    {
      const source = join(root, "pipeline/examples/field-equality-union.ts");
      using first = await checkApart(source, undefined, false, undefined, true, { omitted: [], select: ["kindOf"] });
      assert.equal(first.status, "verified");
      const firstUnits = readInvocationLog(join(first.artifacts, invocationLog)).filter((r) => r.stage === "unit");
      const executedWork = sumWork(firstUnits.map((r) => r.work).filter((w): w is UnitWork => w !== undefined));
      assert.ok(executedWork.heartbeats > 0, "first run must record positive heartbeats");

      using second = await checkApart(source, undefined, false, undefined, true, { omitted: [], select: ["kindOf"] });
      assert.equal(second.status, "verified");
      const secondUnits = readInvocationLog(join(second.artifacts, invocationLog)).filter((r) => r.stage === "unit");
      assert.ok(secondUnits.some((r) => r.execution === "replayed"), "second run must replay from store");
      const replayedWork = sumWork(secondUnits.map((r) => r.work).filter((w): w is UnitWork => w !== undefined));
      assert.deepEqual(replayedWork, executedWork, "replayed UnitWork must equal executed UnitWork");
    }
    process.stdout.write("replay: stage-store and file-fast-path preserve exact UnitWork\n");

    // 3. Asymptotic scaling on discriminated-union narrowing (N=8 vs N=24).
    {
      const proj = join(workDir, "union-proj");
      mkdirSync(proj, { recursive: true });
      writeFileSync(join(proj, "tsconfig.json"), JSON.stringify({
        compilerOptions: { strict: true, target: "ES2022", module: "NodeNext", moduleResolution: "NodeNext", noEmit: true },
        include: ["*.ts"],
      }, null, 2));
      const w8 = await measureSyntheticUnion(proj, 8);
      const w24 = await measureSyntheticUnion(proj, 24);
      const hbRatio = w24.heartbeats / w8.heartbeats;
      const probeRatio24 = w24.subtypeSteps / Math.max(1, w24.subtypeChecks);
      assert.ok(hbRatio <= 6.5, `union narrowing heartbeats scaled super-linearly from N=8 (${w8.heartbeats}) to N=24 (${w24.heartbeats}), ratio ${hbRatio.toFixed(2)} > 6.5`);
      assert.ok(probeRatio24 <= 0.50, `union narrowing subtypeSteps/subtypeChecks=${probeRatio24.toFixed(2)} > 0.50 (diffLabels/structurallyHopeless regression?)`);
      assert.ok(w24.subtypeSteps <= 420, `union narrowing N=24 subtypeSteps=${w24.subtypeSteps} > 420 (triple-probe regression?)`);
      assert.ok(w24.narrowSlices <= 60, `union narrowing N=24 narrowSlices=${w24.narrowSlices} > 60 (fieldSliceS/rowIndex cache regression?)`);
      process.stdout.write(
        `scaling (N=8 -> N=24): heartbeats ${w8.heartbeats} -> ${w24.heartbeats} (${hbRatio.toFixed(2)}x <= 6.5x), ` +
        `subtypeSteps/checks=${probeRatio24.toFixed(2)} (${w24.subtypeSteps}/${w24.subtypeChecks} <= 420), ` +
        `narrowSlices ${w8.narrowSlices} -> ${w24.narrowSlices} (<= 60)\n`,
      );
    }

    // 4. Deterministic work ceilings across representative pipeline cases.
    const ceilings: readonly {
      file: string;
      fn: string;
      maxHeartbeats: number;
      maxSubtypeSteps: number;
      maxNarrowSlices: number;
      maxGraphRuns: number;
      maxProposalRuns?: number;
    }[] = [
      { file: "field-equality-union", fn: "kindOf", maxHeartbeats: 3_500_000, maxSubtypeSteps: 45, maxNarrowSlices: 6, maxGraphRuns: 2 },
      { file: "pretext-clause-locals", fn: "scan", maxHeartbeats: 4_000_000, maxSubtypeSteps: 60, maxNarrowSlices: 4, maxGraphRuns: 2 },
      { file: "logical-narrowing-past-reads", fn: "digits", maxHeartbeats: 4_000_000, maxSubtypeSteps: 60, maxNarrowSlices: 4, maxGraphRuns: 2 },
      { file: "class-values", fn: "fresh", maxHeartbeats: 650_000, maxSubtypeSteps: 55, maxNarrowSlices: 4, maxGraphRuns: 10 },
      { file: "try-catch", fn: "handled", maxHeartbeats: 2_800_000, maxSubtypeSteps: 10, maxNarrowSlices: 4, maxGraphRuns: 2 },
      { file: "exceptional-footprint-handler", fn: "largest", maxHeartbeats: 3_500_000, maxSubtypeSteps: 10, maxNarrowSlices: 4, maxGraphRuns: 2 },
      { file: "stated-field-region-key", fn: "pairAt", maxHeartbeats: 9_000_000, maxSubtypeSteps: 220, maxNarrowSlices: 8, maxGraphRuns: 5, maxProposalRuns: 1 },
    ];
    for (const c of ceilings) {
      const [w] = await measureCase(c.file, [c.fn], 1);
      assert.ok(w !== undefined);
      process.stdout.write(
        `  ${c.file}#${c.fn}: hb=${w.heartbeats} sub=${w.subtypeSteps}/${w.subtypeChecks} narrow=${w.narrowSlices} graph=${w.graphSteps}/${w.graphRuns} prop=${w.proposalRuns}\n`,
      );
      for (const k of unitWorkFields) assert.ok(w[k] >= 0, `${c.file}.${k} negative`);
      assert.ok(w.heartbeats <= c.maxHeartbeats, `${c.file}: heartbeats ${w.heartbeats} > ${c.maxHeartbeats}`);
      assert.ok(w.subtypeSteps <= c.maxSubtypeSteps, `${c.file}: subtypeSteps ${w.subtypeSteps} > ${c.maxSubtypeSteps}`);
      assert.ok(w.narrowSlices <= c.maxNarrowSlices, `${c.file}: narrowSlices ${w.narrowSlices} > ${c.maxNarrowSlices}`);
      assert.ok(w.graphRuns <= c.maxGraphRuns, `${c.file}: graphRuns ${w.graphRuns} > ${c.maxGraphRuns}`);
      if (c.maxProposalRuns !== undefined) {
        assert.ok(w.proposalRuns <= c.maxProposalRuns, `${c.file}: proposalRuns ${w.proposalRuns} > ${c.maxProposalRuns}`);
      }
    }
  } finally {
    if (prevStore === undefined) delete process.env["TSCERT_STAGE_STORE"];
    else process.env["TSCERT_STAGE_STORE"] = prevStore;
    rmSync(workDir, { recursive: true, force: true });
  }
}

await main();
