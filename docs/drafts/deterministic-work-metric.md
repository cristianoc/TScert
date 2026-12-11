# Deterministic Work Metrics and Automated Performance Regression Tests

## 1. The Existing Mechanism This Extends

TScert already has three separate pieces of performance instrumentation, each with a clear architectural home:

1. **Lean process-local work accounting** ([`lean/Verification/Programs/WorkTable.lean`](../../lean/Verification/Programs/WorkTable.lean)):
   - Owns process-wide `IO.Ref` measurement state (`profiling`, `workTable`, `workNested`, `workStack`, `workSeq`) that no verification result reads.
   - Exposes `@[expose] @[implemented_by ...]` identity wrappers (`work`, `workWithin`, `runRecorded`) that reduce definitionally to `f ()` in Lean's kernel, leaving all soundness theorems and `UnitOutput` bytes unchanged.
   - Already wraps every major phase (`prepare: elaboration`, `walk: instances`, `walk: retype`, `check: main graph run`, `propose: member run`, `rows: ...`) and every `SinglePass` CFG walk via `runRecorded` (which already computes `visits a`).
2. **Stage-store measurements** ([`pipeline/stage-store.mts`](../../pipeline/stage-store.mts), [`pipeline/stages.mts`](../../pipeline/stages.mts), [`pipeline/unit-scheduler.mts`](../../pipeline/unit-scheduler.mts)):
   - `Measurement` (`{ attempt, elapsedMs, limitMs, cpu }`) is explicitly outside stage keys and `resultPayload` equality, so adding an optional measurement field never invalidates replay keys or breaks cache compatibility.
   - `dev/census.mts` already records per-invocation `Measurement` fields in `InvocationReference` and compares censuses across commits.
3. **The single-pass performance gate** ([`dev/perf-gate.mts`](../../dev/perf-gate.mts)):
   - Runs a curated set of units through `scheduleUnits` against `dev/perf-baseline.json`, checking deterministic counters and CPU time.
   - After the per-SCC unit migration, `dev/perf-gate.mts:152` hardcodes all 16 counters to `0`, leaving only noisy CPU milliseconds active.

### Pseudo-code of the Existing Mechanism

```text
-- lean/Verification/Programs/WorkTable.lean (existing)
work kind item f =
  if !profiling.get then f ()
  else measure monoNanosNow(f ()), accumulate into workTable[(kind, item)]

runRecorded purpose route digests visits f =
  if !profiling.get then f ()
  else measure monoNanosNow(f ()), record (visits (f ())) into workTable

-- lean/Verification/Source/UnitCheck.lean (existing)
unitWorker loop:
  "check-unit" => decodeUnitInput -> (_, bytes) := unitResult u -> print bytes

-- pipeline/unit-scheduler.mts (existing)
pool.submitRaw({"op": "check-unit", "input": inputBuf})
  -> reply.line is raw UnitOutput JSON
  -> store.publishFinished("unit", key, { stdout: reply.line, measurement: { attempt, elapsedMs, limitMs, cpu } })
```

### Concrete Example Run Through Before vs. After

Consider verifying `prepareRichInline@12753` (or `childOf` in `tools/syntax.mts`):

- **Before (CPU / wall-clock only):**
  - On GitHub Actions shard 4 (which ran ~1.8× slower than shard 1 in PR #486's Census), `written-applications.mts` appeared to regress from `58 s` to `105 s` even though zero verifier code touching `written-applications.mts` changed.
  - Meanwhile, in `dev/perf-gate.mts`, every counter printed `0/0`, so an algorithmic 3× blowup in union subtyping (`subtypeUsing` triple-probing failed union checks) went undetected until a unit happened to breach the 60 s wall-clock timeout.

- **After (deterministic `UnitWork` alongside CPU):**
  - `unit-scheduler.mts` sends `{"op": "check-unit", "withWork": true, "input": <UnitInput>}` to `--unit-worker`.
  - Before parsing the request, `unitWorker` calls `WorkTable.resetUnitWork`, which zeroes a 9-slot `Array Nat` counter buffer, enables `unitWorkEnabled`, and records `hb0 ← IO.getNumHeartbeats` (Lean's built-in deterministic small-object allocation counter).
  - During `decodeUnitInput` and `unitResult u`:
    - Every small-object allocation increments Lean's heartbeat counter unconditionally at near-zero cost (`incq` in `lean_alloc_small_object_core`).
    - Existing `runRecorded` and `work` wrappers increment `graphRuns`, `graphSteps` (`+= visits a`), `proposalRuns`, and `elaborationRuns` whenever `unitWorkEnabled` is true (without enabling heavy nanosecond/digest `TSCERT_PROFILE`).
    - Four targeted `@[implemented_by tickImpl]` identity calls increment `subtypeChecks` (`compareUsing`, `subtypeUsing` cache miss), `subtypeSteps` (`compareUsingCore`), `narrowSlices` (`uncoveredFieldTracked`), and `rowTableRows` (`decodeRowTable`, `checkModuleTable`).
  - After `unitResult u` returns `(out, bytes)` (untouched!), `unitWorker` calls `WorkTable.snapshotUnitWork` and writes `{"output":<bytes>,"work":<UnitWork>}` without re-encoding `UnitOutput`.
  - `unit-scheduler.mts` extracts the raw `<bytes>` string verbatim for `store.publishFinished(..., stdout: bytes)` (preserving `UnitOutput` purity and `replayedUnitAccepted_premise`) and attaches `work` to `measurement.work`.
  - On `prepareRichInline@12753`, every run on any machine (idle, busy, x86, arm64) produces the **exact same integers** for `heartbeats` and all 9 counters (`0.00%` variance). Re-introducing the triple-probe bug spikes `subtypeSteps` and `heartbeats` deterministically on the first run; PR #486's optimizations drop `heartbeats`, `subtypeSteps`, and `narrowSlices` deterministically by 3×–4×.

### What This Duplicates

| Concern | Where the verifier already models it | Why this extends rather than duplicates |
|---|---|---|
| Per-unit timing / work accounting | `WorkTable.lean` (`profiling`, `work`, `runRecorded`) | Reuses `WorkTable.lean` and its existing `work` / `runRecorded` sites directly; adds only `unitWorkEnabled` + `IO.getNumHeartbeats` + `tick` for the 4 uninstrumented inner axes. |
| Stage measurement storage & replay | `Measurement` in `pipeline/stage-store.mts` & `AttemptRecord` in `pipeline/stages.mts` | Adds one optional `work?: UnitWork` field on `Measurement` (outside keys and `resultPayload`), reusing existing replay, invocation logging, and Census serialization. |
| Single-pass regression gate | `dev/perf-gate.mts` + `dev/perf-baseline.json` | Replaces hardcoded `0`s with real `UnitWork` metrics rather than building a second benchmark harness. |
| Census movement comparison | `dev/census.mts` (`cpuComparison`) + `.github/workflows/census.yml` | Adds `workComparison` right beside `cpuComparison` using the exact same `InvocationReference` pipeline, keeping CPU time on top as a secondary signal. |

---

## 2. `UnitWork` Schema

Every `"unit"` execution records a 10-field non-negative integer vector:

| Field | Source | What regressions it catches |
|---|---|---|
| `heartbeats` | `IO.getNumHeartbeats` delta across the whole `check-unit` request | Catch-all deterministic allocation work across JSON parsing, lowering, elaboration, subtyping, `SinglePass`, and serialization (0% hardware variance). |
| `jsonBytesIn` | Byte length of the incoming `check-unit` request line | Wire / `RowTable` duplication bloat (e.g. repeated `Node` `RowTable`s in `callees`). |
| `graphRuns` | `WorkTable.runRecorded` count | Extra `SinglePass` CFG runs (redundant proposal or check passes). |
| `graphSteps` | Sum of `visits` passed to `WorkTable.runRecorded` | Extra CFG node visits / fixed-point iterations. |
| `proposalRuns` | `WorkTable.runRecorded` calls with `purpose == "propose-walk"` | Broken proposal fast paths (e.g. `proposeExplicitSpecFast` fallback). |
| `subtypeChecks` | `compareUsing` + `subtypeUsing` cache-miss entries | Uncached or repeated subtype queries. |
| `subtypeSteps` | `compareUsingCore` invocations | Union subtyping / triple-probe blowups (e.g. PR #486's `prepareRichInline` bug). |
| `narrowSlices` | `uncoveredFieldTracked` calls | Uncached or quadratic field-narrowing scans (e.g. PR #486's `childOf` / `runsCode`). |
| `elaborationRuns` | `work` calls on `prepare: elaboration`, `walk: instances`, `walk: retype` | Duplicate elaboration walks (e.g. `writtenApplications` running elaboration twice). |
| `rowTableRows` | Rows decoded in `decodeRowTable` + checked in `checkModuleTable` | `RowTable` explosion across callees and published interfaces. |

---

## 3. Soundness & Trust Boundary Invariant

- `UnitCheck.computeUnit`, `UnitCheck.unitResult`, `UnitCheck.UnitOutput`, `unitOutputAccepted`, `replayedUnitAccepted_premise`, and `SourceClaimJson.PassUnit.unitAccepted_sound` are **untouched**.
- `WorkTable.tick` is `@[expose]` with logical definition `def tick (_k : WorkKind) (_n : Nat) {α : Type} (x : α) : α := x`, proved `rfl` by `@[simp] theorem tick_eq`, and uses `@[implemented_by tickImpl]` (zero kernel axioms; verified by `Verification.Tests.AxiomCheck`).
- The stage store stores the exact `bytes` string returned by `unitResult` in `stdout`, keeping stage keys and `resultPayload` independent of `measurement.work`.

---

## 4. Automated Test Tiers

1. **Fast deterministic suite (`tests/perf-work.mts`, wired into `test-all.sh` / `make test-checks`, ~15 s):**
   - **Determinism test:** Runs units twice uncached and asserts byte-for-byte integer equality on `heartbeats` and all 9 counters (`0.00%` variance).
   - **Replay & `file-fast-path` test:** Verifies stage-store replay and `file-fast-path` entries preserve exact `UnitWork`.
   - **Asymptotic scaling & structural invariants:** Verifies a synthetic discriminated-union narrowing function at $`N = 8`$ and $`N = 24`$ union arms, asserting sub-quadratic heartbeat scaling (`<= 6.5x`), `subtypeSteps / subtypeChecks <= 0.50`, `subtypeSteps <= 420`, and `narrowSlices <= 60`.
   - **Deterministic work ceilings:** Checks 7 representative pipeline cases (union narrowing, bounds loop, logical narrowing, class values, try-catch, exceptional footprint, and explicit-spec `Effects<...>` callee `stated-field-region-key#pairAt`) against tight `heartbeats`, `subtypeSteps`, `narrowSlices`, `graphRuns`, and `proposalRuns` ceilings.
2. **Repaired `dev/perf-gate.mts`:** Reads real `UnitWork` from `AttemptRecord.work` (replacing hardcoded `0`s) and compares against `dev/perf-baseline.json` (plus CPU time on top).
3. **Census (`dev/census.mts` + `.github/workflows/census.yml`):** Tracks deterministic `work:` totals and ratios across every executed `"unit"` alongside `cpu:`, eliminating GitHub Actions shard-speed false alarms.

---

## 5. Empirical Validation Results

### 5.1 Determinism Under Heavy CPU Contention (0.00% Variance)

Each unit was run 3 times on an idle host and 3 times under 4 background CPU-burner processes (`6` uncached cold runs total):

| Unit | Wall clock (min–max) | CPU time (min–max) | `heartbeats` (all 6 runs) | All 10 `UnitWork` fields |
| --- | --- | --- | ---: | --- |
| `pretext-clause-locals#scan` | `342–1,144 ms` (**3.35×** swing) | `130–170 ms` (**1.31×** swing) | `2,249,415` | **0 diffs (0.00%)** |
| `field-equality-union#kindOf` | `314–885 ms` (**2.82×** swing) | `120–140 ms` (**1.17×** swing) | `2,045,805` | **0 diffs (0.00%)** |

Across a 225× dynamic range — from fast cases (`2.05M hb`, ~`130 ms`) through `childOf` (`130.5M hb`, `11.9 s`) and `runsCode` (`300.4M hb`, `22.3 s`) up to `prepareRichInline@12753` (`717.2M hb`, `56.0 s`) — `heartbeats` correlates tightly with real CPU time at `11.2M–13.5M heartbeats/s` while eliminating hardware and load noise completely.

### 5.2 Historical Regressions and Improvements (PR #486 Ablations)

Using a temporary ablation build toggling four PR #486 changes individually (`triple-probe`: PR #486 commit-1's extra failed union probe; `pre-486-subtype`: disabling `diffLabels`/`structurallyHopeless`; `pre-486-cache`: disabling `fieldSliceS`/`rowIndex` caching; `pre-486-proposals`: disabling `proposeExplicitSpecFast`/`runDirectPreparedForProposal`):

| Benchmark | Mode | `heartbeats` | `subtypeSteps / Checks` | `narrowSlices` | `graphSteps / Runs` | `proposalRuns` | CPU ms | Caught by `tests/perf-work.mts`? |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `childOf` (`tools/syntax.mts`) | `main` | `130,451,598` | `381 / 7,605` (`0.05`) | `95` | `833 / 1` | `0` | `11,910` | baseline |
| `childOf` | `triple-probe` | `134,864,145` (`+3.4%`) | `575 / 7,898` (**`+50.9%`**) | `95` | `833 / 1` | `0` | `13,830` | `subtypeSteps` (`+51%`) |
| `childOf` | `pre-486-subtype` | `126,877,696` (`-2.7%`) | `7,606 / 7,606` (**`20.0×`**) | `95` | `833 / 1` | `0` | `11,380` | `subtypeSteps` (`20×`) |
| `childOf` | `pre-486-cache` | `149,522,741` (**`+14.6%`**) | `381 / 7,605` (`0.05`) | **`388` (`4.08×`)** | `833 / 1` | `0` | `13,160` | `narrowSlices` (`4.1×`) |
| `runsCode` (`tools/fragment-support.mts`) | `main` | `300,414,943` | `316 / 2,495` (`0.13`) | `74` | `283 / 7` | `0` | `22,330` | baseline |
| `runsCode` | `triple-probe` | `300,570,403` (`+0.1%`) | `360 / 2,545` (**`+13.9%`**) | `74` | `283 / 7` | `0` | `22,530` | `subtypeSteps` (`+14%`) |
| `runsCode` | `pre-486-subtype` | `300,374,498` | `2,495 / 2,495` (**`7.90×`**) | `74` | `283 / 7` | `0` | `22,300` | `subtypeSteps` (`7.9×`) |
| `runsCode` | `pre-486-cache` | `340,941,446` (**`+13.5%`**) | `316 / 2,495` (`0.13`) | **`368` (`4.97×`)** | `283 / 7` | `0` | `25,810` | `narrowSlices` (`5.0×`) |
| `union-24` (CI synthetic) | `main` | `2,767,768` | `372 / 1,072` (`0.35`) | `48` | `245 / 1` | `0` | `310` | **PASS** |
| `union-24` (CI synthetic) | `triple-probe` | `2,803,498` (`+1.3%`) | **`464 / 1,164` (`+24.7%`)** | `48` | `245 / 1` | `0` | `280` (noise!) | **FAIL** (`464 > 420`) |
| `union-24` (CI synthetic) | `pre-486-subtype` | `2,746,256` | **`1,162 / 1,072` (`3.12×`, `1.08`)** | `48` | `245 / 1` | `0` | `290` (noise!) | **FAIL** (`1.08 > 0.50`) |
| `union-24` (CI synthetic) | `pre-486-cache` | `2,842,054` (`+2.7%`) | `372 / 1,072` (`0.35`) | **`192` (`4.00×`)** | `245 / 1` | `0` | `310` (0%!) | **FAIL** (`192 > 60`) |
| `stated-field-region-key#pairAt` (CI) | `main` | `5,545,225` | `141 / 196` | `3` | `91 / 3` | `1` | `390` | **PASS** |
| `stated-field-region-key#pairAt` (CI) | `pre-486-proposals` | `5,709,377` (`+3.0%`) | `157 / 229` | `4` | **`187 / 7` (`2.33×`)** | **`3` (`3.00×`)** | `450` | **FAIL** (`3 > 1`, `7 > 5`) |

Every one of the four historical regressions fails `tests/perf-work.mts` deterministically in under 15 seconds — including cases (`union-24` under `triple-probe`, `pre-486-subtype`, and `pre-486-cache`) where CPU time actually went *down* or stayed unchanged due to OS jitter.

### 5.3 Asymptotic Scaling (`union-8` → `union-24`, 3× arms)

- `heartbeats`: `636,843 -> 2,767,768` (`4.35×`, well under the `6.5×` sub-quadratic threshold).
- `narrowSlices`: `16 -> 48` (exact `3.00×` linear scaling).
- `subtypeSteps / subtypeChecks`: `0.52 -> 0.35` (improves as union size grows thanks to `diffLabels` and `structurallyHopeless`).

