# Modular Architecture Refactor Plan (`tools/` and `lean/`)

## Motivation

After merging the effect-language unification and cleanup stack (#469, #473–#480), both layers of TScert still have a handful of monolithic files in the critical path of compilation and verification:

1. **TypeScript front end (`tools/`, 48.5k lines):** [`tools/declaration-graph.mts`](../../tools/declaration-graph.mts) alone was 9,305 lines (~19% of `tools/`) and imported almost every module below it, forcing a serial ~34-minute Wave 2 bottleneck in Census (`declaration-graph.mts`, `fragment-parse.mts`, `unchecked.mts`) while all 6 Wave 1 shards finish in 2–11 minutes.
2. **Lean verifier (`lean/Verification/`, 310k lines):** Even after WS2 (#476) split `EffectSpecCheck`, `LocalConfinement`, and `TolerantFramesPoly`, 7 files still account for ~59,000 lines (~19% of Lean) and mix definitions, executable checkers/proposers, and long soundness proofs:
   - `Semantics/Facts/HeapKnowledge.lean` (12,905 lines, 6 direct importers)
   - `Programs/IndexWrites.lean` (11,192 lines)
   - `Programs/PromiseCalls.lean` (9,934 lines)
   - `Source/Synthesis.lean` (7,453 lines)
   - `Programs/PolyCalls.lean` (6,379 lines)
   - `Programs/SinglePass.lean` (6,004 lines, 9 direct importers)
   - `Programs/HeapExpressionRules.lean` (5,309 lines)

Splitting these along their natural conceptual boundaries aligns the module graph with the pipeline phases, moves independent front-end phases out of serial Wave 2 into parallel Wave 1 shards, and maximizes `delta3` read-cutoff incremental rebuilds and Lake parallelism in Lean.

## Design principles

- **Zero semantic or wire changes:** every PR is a pure structural refactor preserving all external exports, wire formats, and `SourceClaimJson.PassUnit.mode8Accepted_sound`.
- **Acyclic layering:** leaf utilities never import domain overlays; Lean modules separate stable `Defs`/checkers from untrusted `Propose` and modular `Soundness*` proofs behind thin umbrella modules.
- **Measured gates on every PR:**
  - Front-end PRs: `tsc`, `dev/unchecked.mts`, `tests/docs.mts`, `tests/json-field-names.mts`, `tests/tool-failures.mts`, `tests/trusted-inputs.mts`, `tests/session-reuse.mts`, targeted shallow census (100%), and `run-census-head` PR Census (100.0%).
  - Lean PRs: `LEAN_RECORD_READS=1 LAKE_READ_CUTOFF=1 lake build Verification verifier Verification.Tests.AxiomCheck Verification.FramingLogic.TolerantFrames.Tests.AxiomCheck` (0 warnings, 0 `sorry`, 0 project axioms), `tests/axiom-check-imports.mts`, `tests/docs.mts`, and CI 13/13 green (including Pretext 410/410 under 60 s).

## Phase A — TypeScript Front End (`tools/`)

### PR A1 — `refactor/declaration-graph-stateless`
Extract the 5 stateless subsystems out of `tools/declaration-graph.mts` into acyclic modules:
- `tools/declaration-core.mts`: pure leaf types, error-span registration, `moduleIds`, `declarationOrigin`, `reviewedText`, `mergedParameters`, `targetOf`, `statementsOnPath`, `expressionAt`.
- `tools/declaration-globals.mts`: `SelectionContext`, `selectGlobal*`, `selectImportMeta`, `globalNamespace`, `globalFunction`, `hrefRead`, `fillCall`, `ownStringRead`, `privateDataViewBuffer` (moves to Wave 1).
- `tools/declaration-resolution.mts`: `resolutionClean`, `untypedAmbientField`, `resolutionIdentityOf`, `withoutBounds`, `layoutFree`, `resolutionResolve*`, `resolutionLibrary`, `resolutionSymbolOf`, `resolutionPrivate*`, `compatibility*`, `elaborationComputedMembers`, `elaborationInstanceOf` (moves to Wave 1).
- `tools/declaration-elaborate.mts`: `compilerApiFile`, `libraryTerm`, `libraryArguments`, `hasBinderTerm`, `mergeMembers`, `mergedClass`, `overlaidInterface`, `collect`, `elaborateDeclaration`.
- `tools/declaration-finalize.mts`: `namesArray`, `closeDeclarations`, `collectFrom`, `collectInstances`, `settleDeclarations`, `promisedValues`, `promisedDefinitions`, `finalizeDeclarations`, `externalStatements`, `promisedNames`, `promisedMethods`.

### PR A2 — `refactor/declaration-graph-phases`
Split the remaining `GraphState`-taking phases of `tools/declaration-graph.mts` (~6,050 lines):
- `tools/declaration-state.mts`: `GraphState`, `createGraphState`, project lifecycle (`withProject`, `useProject`, `withOwnProject`), and basic `GraphState` accessors.
- `tools/declaration-instantiate.mts`: value scope, conditional/mapped type evaluation, `graphInstantiateAtScope`, `graphRecordShapeOf`, `graphReferenceKeysOf`.
- `tools/declaration-collect.mts`: `collectImportsAndRoots`, `collectPrototypes`, `collectIterationsAndIntrinsics`, `collectByteAndContextOps`, `collectOpenReads`, `collectRegexpAndLibraryOps`, `collectGlobalValues`, `collectBindingAnswers`, `collectPendingComputedAndContextual`, `collectEnumsAndTypeAnswers`, `sweepGraphApplications`, `closeAndFinalizeGraph`.
- `tools/declaration-graph.mts`: thin public entry point (`collectDeclarations`, `collectDeclarationsFromServices`, `scanFamilySelection`, `clientErrors`, re-exports).

## Phase B — Lean Monolith Splits (`lean/Verification/`)

Each split preserves the existing module name as a thin public re-export umbrella so no external imports break:

### PR B1 — `refactor/lean-split-polycalls`
Split `Verification/Programs/PolyCalls.lean` (6,379 lines) along its existing sections:
- `PolyCalls/Defs.lean` (Sections 1–4: `NoPrivRef`, inert types, `EffectSpec.Same`, `ClosureOrigin`, `ClosureTable`, `CallInst`, `SelfPoly`, `Goal`)
- `PolyCalls/Checkers.lean` (Sections 5–6, 8–9a: proved checkers, `coversWith`, `EntryLinkTable`, `PolyCodeEntry`)
- `PolyCalls/Soundness.lean` (Sections 7, 9b: `SafePostExcV`, `invoke_noPrivRef`, `polyApp`/`polyTree`, Goal soundness)
- `PolyCalls/Propose.lean` (Section 10: untrusted proposers)

### PR B2 — `refactor/lean-split-heap-expr`
Split `Verification/Programs/HeapExpressionRules.lean` (5,309 lines) along its section boundaries (`Defs`, `WriteChanges`, `SpineApartness`, `WeakUpdate`, `StableLinks`).

### PR B3 — `refactor/lean-split-promise-calls`
Split `Verification/Programs/PromiseCalls.lean` (9,934 lines) along its section boundaries (`Refinement`, `CallRules`, `QuantifiedGrowth`, `TwoStatePost`, `Framing`).

### PR B4 — `refactor/lean-split-index-writes`
Split `Verification/Programs/IndexWrites.lean` (11,192 lines) along its section boundaries (`SlotFacts`, `LinearAndBitwise`, `CheckedAccess`, `ElementRegions`, `QuantifiedWrites`, `DenseAppend`).

### PR B5 — `refactor/lean-split-heap-knowledge`
Split `Verification/Semantics/Facts/HeapKnowledge.lean` (12,905 lines) along its section boundaries (`Core`, `ReadBridges`, `GuardedFacts`, `ClassQueries`, `QuantifiedReads`).

### PR B6 — `refactor/lean-split-singlepass-synthesis`
Split `Verification/Programs/SinglePass.lean` (6,004 lines) and `Verification/Source/Synthesis.lean` (7,453 lines) separating executable/proposal core from proofs and helper phases.
