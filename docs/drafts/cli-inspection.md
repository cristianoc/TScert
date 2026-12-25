# Progressive CLI Inspection (`--explain`, `-dlowering`, `-dcalculus`, `-dfacts`, `-deffects`, `-dwork`, `-dcontracts`)

## 1. The Existing Mechanism This Extends

TScert already computes every piece of information a user needs to understand what the verifier did, why it accepted or refused a function, what core calculus it lowered TypeScript to, what facts and implications flowed across each step, and how much deterministic work each check performed — across five existing mechanisms:

1. **The CLI entrypoint & contracts printer** ([`pipeline/verify-source.mts`](../../pipeline/verify-source.mts), [`dev/tscert-cli.mts`](../../dev/tscert-cli.mts)):
   - `runCli` parses CLI flags (`--batch`, `--project`, `--typescript-errors`, `--subtype-rounds`, `--omit`, `--contracts[=ts]`), runs `check(...)`, and prints the `Outcome` JSON object (plus `contractsText` / `contractsDeclarations` on stderr when `--contracts` is passed).
   - `tests/installed-cli.mts` and `docs/AGENT-GUIDE.md` depend on default `tscert file.ts` and `--batch` printing JSON on stdout.
2. **Source-level lowering graphs** ([`lean/Verification/Source/FlowJson.lean`](../../lean/Verification/Source/FlowJson.lean), [`dev/lowering-dump.mts`](../../dev/lowering-dump.mts), [`tools/source-flow.mts`](../../tools/source-flow.mts)):
   - `verifier --lower-control-flow <fragment.json>` already exports every function's control-flow graph (`FlowGraph`), mutable cells, actions, exception handlers, and per-node operand evaluation plans (`SourceExecution.Plan` / `Operation`).
   - `dev/lowering-dump.mts` formats a subset of this (it prints `n.executions` spans, omitting operand `Plan` trees), and is only reachable via `make lowering`, not via the shipped `tscert` CLI.
3. **Core calculus & fact debug printer** ([`lean/Verification/Programs/DebugText.lean`](../../lean/Verification/Programs/DebugText.lean), [`lean/Verification/Programs/SinglePass.lean`](../../lean/Verification/Programs/SinglePass.lean)):
   - `DebugText.node`, `DebugText.term`, `DebugText.continuation`, `DebugText.indexFact`, and `DebugText.indexAtom` already render the core calculus (`Tm`, `Continuation`, `Target`) and every fact kind (`index`, `value`, `cell`, `link`, `elem`, `sep`).
   - `SinglePass.walkText` (lines 5455–5477) already walks `env.nodes`, `env.live`, and `σ.walk`, computing per-node live slots, slot bindings after each step, and facts added (`+`) / dropped (`-`). Today it is only reachable via the `TSCERT_DUMP` env var writing unstructured `dbgTrace` text to stderr, with no source spans, no TypeScript variable names, and no `PromiseCalls.Implication` output.
   - `SourceRequest.sourceMap` (`SourceMapEntry` in [`lean/Verification/Source/RequestJson.lean`](../../lean/Verification/Source/RequestJson.lean)) already maps every lowered calculus label to its exact TypeScript byte span (`pos`), `role`, and slot variable names (`context : List Descriptor`).
4. **Per-SCC published interfaces & callee assumptions** ([`lean/Verification/Source/UnitCheck.lean`](../../lean/Verification/Source/UnitCheck.lean), [`pipeline/unit-scheduler.mts`](../../pipeline/unit-scheduler.mts)):
   - Every `"check-unit"` reply already includes `UnitOutput.interface` (`FunctionInterface`: `certified`, `effect`, `ensures`, `guard`, `rowTable`; `BindingInterface`: `bindingKind`, `ownedCell`) and `UnitOutput.assumed`.
   - `unit-scheduler.mts` already builds `CalleeAssumption` (`certified`, `stated`, `sameFile`, `ordinary`) per callee and records `UnitWork` on every `"unit"` `AttemptRecord` in `invocations.jsonl`.
5. **Deterministic work accounting** ([`lean/Verification/Programs/WorkTable.lean`](../../lean/Verification/Programs/WorkTable.lean), [`docs/drafts/deterministic-work-metric.md`](deterministic-work-metric.md)):
   - Every verified unit already records its exact 10-field `UnitWork` vector (`heartbeats`, `jsonBytesIn`, `graphRuns`, `graphSteps`, `proposalRuns`, `subtypeChecks`, `subtypeSteps`, `narrowSlices`, `elaborationRuns`, `rowTableRows`) alongside CPU time in `invocations.jsonl`.

### Pseudo-code of the Existing Mechanism

```text
-- pipeline/verify-source.mts (existing runCli)
runCli(args):
  result = check(source, project, typescriptErrors, subtypeRounds, false, { omitted, select: null })
  if --contracts: print JSON + contractsText(relied) to stderr
  else: print JSON.stringify(result, null, 2) to stdout

-- lean/Verification/Source/UnitCheck.lean (existing unitWorker)
unitWorker loop:
  "check-unit"  => decodeUnitInput -> unitResult u -> {"output": <UnitOutput>, "work": <UnitWork>}
  "inspect-module" | "check-applications" | "project-unit" | "render-refusal" | "match-rows" | "unbound-imports"

-- lean/Verification/Programs/SinglePass.lean (existing runWalk)
runWalk ...:
  (env, σ0) <- setup ...
  σ <- drive (visit G images env) (env.n + 1) σ0
  return dumpWalk (fun _ => walkText env.nodes env.live σ.walk) (σ, reachable)
```

### Concrete Example Run Through Before vs. After

Consider [`pipeline/examples/stated-field-region-key.ts`](../../pipeline/examples/stated-field-region-key.ts):

```ts
type Cursor = { i: number };
export type H = { readonly widths: readonly number[]; extras: number[] | null };

/** @requires safeInteger(j)
 * @ensures safeInteger(c.i) && c.i === j */
function moveTo(c: Cursor, j: number): Effects<{ "c.i": "scalar" }, void> {
  c.i = j;
}

/** @requires h.extras === null || h.extras.length === h.widths.length */
export function pairAt(h: H, c: Cursor): number {
  if (h.widths.length < 2) return 0;
  moveTo(c, 1);
  return h.widths[c.i]! + (h.extras === null ? 0 : h.extras[c.i]!);
}
```

- **Before (`npx tscert pipeline/examples/stated-field-region-key.ts`):**
  Prints a raw JSON blob naming `status: "verified"`, `functions: ["moveTo", "pairAt"]`, and an opaque `artifacts` directory path. The user cannot see:
  - what order units were checked in,
  - what frame (`"c.i": "scalar"`) and postcondition (`int(n0.i)`, `n0.i = n1`) `moveTo` established and `pairAt` consumed,
  - what core calculus graph `pairAt` lowered to or how `h.widths[c.i]!` was proved in-bounds across `moveTo(c, 1)`,
  - which branch facts and implications (`n1 < len(n0.widths)`, `apart(c.i, h.widths)`) fired at each node,
  - or how many `heartbeats`, `subtypeSteps`, `narrowSlices`, and `graphSteps` each unit took.

- **After (`npx tscert pipeline/examples/stated-field-region-key.ts --explain` and `-d...` flags):**
  - Default `npx tscert file.ts` still emits the exact same JSON on stdout (zero breaking change to scripts, `--batch`, or `tests/installed-cli.mts`).
  - `npx tscert stated-field-region-key.ts --explain` prints a crisp human summary:
    ```text
    ✓ verified  pipeline/examples/stated-field-region-key.ts  (2 units, 5.55M heartbeats)

      ✓ moveTo@438  [verified]  stated Effects<{ "c.i": "scalar" }>  ensures: int(c.i), c.i = j
          work: 2.18M hb · 1 graph (22 steps) · 44/63 subtype · 0 narrow · 1 proposal
      ✓ pairAt@575  [verified]  depends on: moveTo@438 (certified)
          work: 3.37M hb · 2 graphs (69 steps) · 97/133 subtype · 3 narrow · 0 proposals
    ```
  - `npx tscert stated-field-region-key.ts --fn pairAt -dcalculus -dfacts` zooms straight into `pairAt` and prints each lowered calculus node beside its exact TypeScript source snippet, real slot variable names (`#0:h #1:c`), lowered core `Tm` + `Continuation`, live slots, implications (`if #k ⇒ #target : T`), and `+` / `-` facts gained and dropped at that step:
    ```text
    ── calculus & facts: pairAt@575 (entry n0, 14 nodes) ──
      legend: #i:name = context slot, nK = value name, + / - = facts gained / dropped
      ▸ n0  [L18: if (h.widths.length < 2) return 0;]
            slots: #0:h #1:c
            term:  (len(#0.widths) < num(2))   [bind; yes → n1, no → n2]
            reads: #0 #1
            facts: + len(n0.widths) ≥ 0, + (n0.extras = null ∨ len(n0.extras) = len(n0.widths))
      ...
        n4  [L19: moveTo(c, 1);]
            term:  #2.call(undefined, #1, num(1))   [→ n5]
            callee: moveTo@438 (certified; frame: c.i: scalar; ensures: int(n1.i), n1.i = 1)
            facts: + int(n1.i), + n1.i = 1   (kept: 2 ≤ len(n0.widths), apart by key .i ≠ .widths/.extras)
      ...
    ```
  - `npx tscert --lang` prints a concise reference card describing the lowered core calculus (`Tm`, `Continuation`, `HeapFacts`, `Implications`, and `Effects`), so any user inspecting `-dcalculus` or `-dfacts` understands every construct without reading Lean source.
  - On a **refused** function (e.g. out-of-bounds `xs[i]` without `i < xs.length`), `npx tscert broken.ts -dcalculus -dfacts` still displays the lowered calculus, every fact proved up to the failing node, and highlights the exact node where the walk stopped and why!

### What This Duplicates

| Concern | Where the verifier already models it | Why this extends rather than duplicates |
| --- | --- | --- |
| Source-level CFG & operand evaluation order | `FlowJson.lean` (`--lower-control-flow`) + `tools/source-flow.mts` | Reuses `--lower-control-flow` and `decodeFlowDocument` directly; only adds rendering for the already-exported operand `Plan` trees and exposes it through `tscert -dlowering`. |
| Core calculus pretty-printing | `DebugText.lean` (`term`, `continuation`, `node`, `indexFact`, `indexAtom`) | Reuses `DebugText` directly inside the read-only `inspect-unit` worker op; adds a JSON projection of `Node` + `SourceMapEntry` + `Walk` rather than inventing a second IR or shadow interpreter. |
| Per-node fact & implication tracing | `SinglePass.lean` (`LabelWalk`, `EdgeWalk`, `walkText`, `dumpWalk`) | Extends `dumpWalk` with a default-arg `inspect` callback (definitionally `a`, zero proof changes) and a partial-walk replay on refused units only inside `inspect-unit`. |
| Published effects, ensures, guards, callees | `UnitCheck.lean` (`UnitOutput.interface`) + `pipeline/unit-scheduler.mts` | Exposes the already-computed `UnitInterface` and callee assumption kinds in `inspect-unit` / `unit-scheduler.mts` instead of re-inferring effects on the TS side. |
| Deterministic operation counts | `WorkTable.lean` (`UnitWork`) + `invocations.jsonl` (`AttemptRecord.work`) | Reads `AttemptRecord.work` and `cpu` already persisted by `unit-scheduler.mts`. |
| External contracts relied on | `pipeline/verify-source.mts` (`contractsText`, `contractsDeclarations`) | Reuses `contractsText` / `contractsDeclarations` directly via `-dcontracts` (alias for `--contracts`). |

---

## 2. CLI Surface & Flags

All new flags are **purely additive**. Default `tscert file.ts` and `tscert --batch ...` continue to print identical JSON to stdout so existing automation, `docs/AGENT-GUIDE.md` workflows, and `tests/installed-cli.mts` remain 100% compatible.

| Flag | Long / Alias | Output |
| --- | --- | --- |
| `--explain` | `--human` | Human-readable summary: overall verdict, SCC unit list in dependency order, stated/inferred effect summary, deterministic work summary, and located refusal details. |
| `--fn <names>` | `--select <names>` | Comma-separated function names to check and inspect (passes `select` to `check()` and filters `-d...` dumps). |
| `--lang` | `--help-calculus` | Prints a concise reference card of TScert's lowered core calculus (`Tm`, `Continuation`, `HeapFacts`, `Implications`, `Effects`) and exits `0` (no input file required). |
| `-dlowering` | `--dump=lowering` | Source-level execution CFG (`--lower-control-flow`): mutable cells, CFG nodes with TypeScript source snippets, control edges, handlers, and operand evaluation plans (`Plan` / `Operation`). |
| `-dcalculus` | `--dump=calculus` | Lowered core calculus (`Tm` + `Continuation` + `handler` + live slots) for every node of each function (and nested closures), aligned with TypeScript source spans and slot variable names (`#0:x`), plus a brief syntax legend. |
| `-dfacts` | `--dump=facts` | Per-node proof walk: slot bindings after each step, facts gained (`+`) / dropped (`-`) / retained (linear bounds, heap fields, cells, apartness, links, conditional `[if nC]` / `[unless nC]`), `PromiseCalls.Implication`s, edge reachability (`meets = false` dead branches!), and the failing node on refused units. |
| `-deffects` | `--dump=effects` | Per-unit published interface: stated vs inferred/certified status, normal & exceptional effect/frame specs, formatted `@ensures` postconditions, type-predicate guards, callee assumption kinds (`certified` / `stated` / `sameFile` / `ordinary`), and `RowTable` row counts. |
| `-dwork` | `--dump=work` | Per-unit and total deterministic `UnitWork` table (`heartbeats`, `graphRuns`, `graphSteps`, `proposalRuns`, `subtypeChecks`, `subtypeSteps` + ratio, `narrowSlices`, `elaborationRuns`, `rowTableRows`, `jsonBytesIn`) beside `cpu ms` and `executed`/`replayed` status. |
| `-dcontracts` | `--dump=contracts` / `--contracts` | External, standard-library, and host contracts relied on by the verdict (grouped by trust row; `--contracts=ts` for `.d.ts` output). |
| `-dall` | `--dump=all` | Enables `lowering,calculus,facts,effects,work,contracts`. |
| `--json` | *(explicit)* | Forces JSON output even when combined with `--fn` (with `--explain` or any `-d...` flag, human-readable output is the default unless `--json` is also passed, in which case inspection sections are included in the JSON object). |

Passing any `-d...` / `--dump=...` flag automatically enables the `--explain` header followed by the requested dump sections on stdout (never interleaving noise on stderr, and keeping `--batch` JSONL cleanly separated).

---

## 3. Lean `"inspect-unit"` Architecture & Soundness Invariant

### Soundness Boundary (Unchanged)

- `UnitCheck.computeUnit`, `UnitCheck.unitResult`, `UnitCheck.UnitOutput`, `unitOutputAccepted`, `replayedUnitAccepted_premise`, and `SourceClaimJson.PassUnit.unitAccepted_sound` are **100% untouched**.
- `SinglePass.dumpWalk` gains a trailing parameter `(_inspect : Unit → InspectWalk)` whose logical definition remains `a` (`def dumpWalk ... := a`). Every existing downstream proof using `simp only [SinglePass.dumpWalk]` continues to verify unchanged, with zero new axioms.
- `SinglePass.recordWalkInspect` (likewise logically `a`) hooks the `.error stop` branch of `visitFast` (`@[csimp] theorem visit_eq_fast` still proves by `rfl`), capturing refused partial walks up to their exact `stopNode` and `stopReason` with zero `TSCERT_DUMP` output.
- `WorkTable.lean` defines plain `InspectFact` / `InspectImplication` / `InspectEdge` / `InspectNode` / `InspectWalk` structures (zero new imports) plus `inspectEnabled : IO.Ref Bool` (default `false`) and `inspectWalks : IO.Ref (Array InspectWalk)` (default `#[]`), completely inactive during normal `check-unit` executions.

### Read-Only `"inspect-unit"` Worker Op (`UnitCheck.lean`)

When the user asks for `--explain`, `-dcalculus`, `-dfacts`, or `-deffects`, `pipeline/unit-scheduler.mts` invokes `"inspect-unit"` on `--unit-worker` for the selected main-file unit(s) using the exact same `UnitInput` JSON:

1. Extracts per-member static lowered-calculus data from `f.plans[j]?` (`FunctionPlan.graph name namePos r`):
   - Function `name`, `namePos`, `start`, `cuts`, `inputs`, `goal`, `footprint`, `onThrow`, `fresh`, `entryIndices`, `ensures` (formatted via `DebugText.indexFact`), `assertions` (per-cut written invariants formatted via `DebugText.indexAtom`),
   - Every lowered calculus node `l` (`r.program` nodes): `id`, `term` (`DebugText.term 8`), `continuation` (`DebugText.continuation`), `handler`, `sourceSpan` (`r.sourceMap[l]?.pos`), `role` (`r.sourceMap[l]?.role`), `slotNames` (`r.sourceMap[l]?.context.map (·.name)`),
   - Nested closure `codeSources` graphs (same structure!).
2. Captures every `InspectWalk` from `dumpWalk` and `recordWalkInspect` during `computeUnit u` under `inspectEnabled = true` (including partial refused walks with `stopNode` and `stopReason`):
   - Per node `l`: `visited`, `liveSlots`, `slotsAfter`, `resultType` (formatted via exhaustive `tyText`), `factsAdded`, `factsDropped`, `factsAfter` (each tagged with kind `index`/`value`/`cell`/`link`/`elem`/`sep`), `implies` (`if #test ⇒ #target : <rendered>`), `bounded`, `returned`,
   - Per processed edge: `source`, `target`, `pushed`, `meets` (reachability / dead-branch pruning!), `carried` implications.
3. Includes the published `UnitInterface` (`certified`, `effect`, formatted `ensures`, `guard`, `rowTable` row count) and the caller's `callees` assumptions (`name`, `kind`: `certified`/`stated`/`sameFile`/`ordinary`).

---

## 4. Implementation Plan

1. **Commit 1 (Lean):**
   - `lean/Verification/Programs/WorkTable.lean`: add `inspectEnabled`, `inspectWalks`, `resetInspectWalks`, `takeInspectWalks`.
   - `lean/Verification/Programs/DebugText.lean`: add small helpers for rendering `PromiseCalls.Implication`, `Footprints.Closed`, `EffectSpec`, and `CallEffects.TypePromise` cleanly.
   - `lean/Verification/Programs/SinglePass.lean`: add `walkInspectJson` right beside `walkText` and pass it as the defaulted `_inspect` arg to `dumpWalk` (0 proof edits, 0 new axioms).
   - `lean/Verification/Source/UnitCheck.lean`: add the read-only `"inspect-unit"` op to `unitWorker` (reusing `computeUnit`'s front-end setup + `DebugText` + `takeInspectWalks`, leaving `computeUnit`, `unitResult`, `UnitOutput`, and `unitAccepted_sound` untouched).
   - Verify full Lean build + `Verification.Tests.AxiomCheck` (`0` warnings, `0` `sorry`, `0` project axioms).
2. **Commit 2 (TypeScript CLI & Pipeline):**
   - `pipeline/unit-scheduler.mts`: optionally retain per-unit `UnitInput` payload and published `UnitInterface` summaries when inspection is requested (`collectInspection?: boolean`, default `false` so normal runs allocate nothing extra), and export a helper `inspectUnits(...)` calling `"inspect-unit"` on `--unit-worker`.
   - `pipeline/inspect-cli.mts` (added to `unkeyed` in `pipeline/stage-execution.mts` and documented in `docs/STAGE-STORE.md#keys`):
     - Clean formatters for `--explain`, `--lang`, `-dlowering`, `-dcalculus`, `-dfacts`, `-deffects`, `-dwork`, `-dcontracts`, and `-dall`.
     - Source-line/column mapping (`offsetToLineCol`) and snippet extraction so every node in `-dlowering`, `-dcalculus`, and `-dfacts` displays its exact `L<line>:` TypeScript snippet and `#i:varName` slot bindings.
   - `pipeline/verify-source.mts`: wire `--explain`, `--fn`/`--select`, `--lang`, `-d*`, `--dump=...`, and `--json` into `runCli` (preserving 100% backward compatibility for default JSON & `--batch`!), and update `dev/lowering-dump.mts` / `Makefile` / `docs/AGENT-GUIDE.md`.
   - `tests/cli-inspection.mts` (wired into `test-all.sh`): end-to-end tests of `--lang`, `--explain`, `--fn`, `-dlowering`, `-dcalculus`, `-dfacts`, `-deffects`, `-dwork`, `-dcontracts`, `-dall`, `--json`, and refused-function `-dcalculus -dfacts` inspection, plus `tests/installed-cli.mts` verifying packaged `tscert --lang` and `tscert --explain -dwork`.
