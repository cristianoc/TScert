# Post-Unification Architecture & Front-End Cleanup Plan

This plan covers structural simplification after unifying the effect-language
rules into the proved `verifier` executable (`6cc4c9224`). Every Pretext module
(12/12 files, 410/410 units) verifies through the single proved pass; the work
below reduces proof size, shrinks the trusted TypeScript front end, restores
the 60 s per-stage budget on Pretext, and improves incremental `delta3` build
cutoffs.

---

## The existing mechanism this extends

The unified verifier checks effect contracts and framing across two existing
mechanisms ([general mechanisms](../DESIGN.md#general-mechanisms) and
[footprints](../FOOTPRINTS.md)):

1. **World-tagged allocation ownership and local confinement**
   ([local-object-confinement.md](local-object-confinement.md),
   `Verification/Semantics/Reach/ModuleOwnership.lean`,
   `Verification/Programs/LocalConfinement.lean`,
   `Verification/Programs/ModuleConfinement.lean`):
   - Every heap location carries a world role `Role = ⟨base, owner⟩` where
     `owner : Option Unit` marks module-confined storage (`some ()`) versus
     ordinary allocations (`none`). Plain allocations create `owner = none`,
     which is world-monotone (`WExt_roleAt` in `AllocationWorlds.lean`).
   - `LocalConfinement.Table` tracks eight overlapping per-node slot sets
     (`owned`, `ownedArr`, `publicSlots`, `directPublic`, `noConfined`,
     `publicCells`, `publicSpines`, `modClosure`), and `CallEffects.Effect`
     carries three public-heap flags (`preservesPublic`,
     `preservesPublicHeap`, `publicResult`).
2. **Layered effect contracts on `CallEffects.Effect`**
   ([effect-languages.md](effect-languages.md),
   `Verification/Semantics/Exits/EffectSpec.lean`,
   `Verification/Programs/EffectSpecCheck.lean`,
   `Verification/Programs/PolyCalls.lean`,
   `Verification/Programs/TolerantFramesPoly.lean`):
   - `CallEffects.Effect` holds three parallel representations: legacy
     `Footprints.Footprint` (`exits`, `regions`), closed
     `spec : Option EffectSpec`, and polymorphic `poly : Option PolyEffect`.
   - `tools/type-term.mts` (2,901 lines) parses effect annotations in four
     parallel functions (`statementOf`, `effectSpecOf`, `localEffectSpecOf`,
     `parseEffectArg`), computes declared reach `Acc(T)` (`accOfTypeTerm` and
     `instantiateParams`), and classifies `TypedArray` view regions vs plain
     array spines from syntactic TypeScript type nodes
     (`classifySpineTypeNode`, `classifySpineRoot`).

### Concrete example: `prepareRichInline` and `line-break.ts`

Consider a caller in module $`A`$ (`rich-inline.ts` or `line-break.ts`) that
holds a freshly allocated local array `a: Array<number[] | null>` populated
with freshly allocated `number[]` elements and calls an imported function
`getFontMeasurement` or `getEngineProfile` in module $`B`$ (`measurement.ts`)
with effect `Effects<{ fields: "any"; "@state": "any" }, T>`:

- **As it runs today:**
  1. Because `owner : Option Unit` pools every module's `"@state"` into one
     global owner, module $`A`$ cannot treat module $`B`$'s `"@state"` as
     disjoint by module identity.
  2. `LocalConfinement.Table` must prove that `a`'s spine, cells, and element
     spines stay in `publicSpines` / `publicCells` / `noConfined` across every
     intervening call, requiring `measurement.ts` callees to carry certified
     `preservesPublicHeap` / `preservesPublic` flags (and forcing
     `line-break.ts` to hoist `getEngineProfile()` out of
     `stepPreparedSimpleLineGeometry` because `Table.specsAtPolyBase` omits
     `noConfined`).
  3. On `rich-inline.ts#prepareRichInline@12753`, `PassProposals` still runs
     inference/settlement walks even when a function states an explicit
     `Effects<P, T>`, requiring `TSCERT_STEP_LIMIT=180` in CI instead of the
     default 60 s.
- **Under the cleaned-up design:**
  1. `FreshRegionAt` / `FreshObjectAt` carry world-monotone `owner = none`,
     and module ownership distinguishes `owner : Option ModuleId` (or
     caller-module disjointness from callee-module `"@state"`).
  2. Every fresh array allocated in module $`A`$ — and every cross-module
     object rooted in module $`A`$ when $`A \ne B`$ — is disjoint from
     $`B`$'s `"@state"` directly from `owner`, eliminating the
     `preservesPublic` / `preservesPublicHeap` / `publicCells` /
     `publicSpines` proliferation and the `line-break.ts` hoist.
  3. `PassProposals` fast-paths functions carrying an explicit `Effects<P, T>`,
     returning `prepareRichInline@12753` under the default 60 s stage budget.

### What this duplicates

- `EffectSpecCheck.SpecNode` (13,552 lines, 21 fields) duplicates slot-alias
  and freshness tracking already computed in `SinglePass` (`HeapKnowledge`) and
  `LocalConfinement`.
- `tools/type-term.mts` duplicates type-graph traversal (`accOfTypeTerm`,
  `instantiateParams`) and view-vs-array classification (`classifySpineRoot`)
  that Lean already performs over the elaborated `TypeGraph` in
  `Verification/Source/Lowering/`.
- `CallEffects.Effect` duplicates frame representation across `exits`/`regions`
  and `spec : Option EffectSpec`.

---

## Measured baseline (`6cc4c9224`)

| File | Lines | Role |
| --- | ---: | --- |
| `lean/Verification/Programs/EffectSpecCheck.lean` | 13,552 | 21-field `SpecNode` checker and soundness proofs |
| `lean/Verification/Programs/TolerantFramesPoly.lean` | 11,966 | Polymorphic effect and callback framing proofs |
| `lean/Verification/Programs/LocalConfinement.lean` | 9,406 | 8-set confinement table, proposer, and proofs |
| `lean/Verification/Programs/PolyCalls.lean` | 6,103 | Effect-variable instantiation and call certification |
| `lean/Verification/Programs/ScopedCallbacks.lean` | 2,888 | Non-escaping HOF and `@callbackRequires` proofs |
| `lean/Verification/Programs/ModuleConfinement.lean` | 1,902 | Whole-module confined-binding classification |
| `lean/Verification/Semantics/Exits/EffectSpec.lean` | 1,632 | `AccPath`, `EffectRegion`, `EffectSpec` semantics |
| `tools/type-term.mts` | 2,901 | TypeScript effect parsing, `accOfTypeTerm`, view classification |

CI cold benchmarks at `6cc4c9224`:
- `CI/lean-build` (Linux, `cristianoc/lean4:v4.37.0-rc1-delta3`, 0 cached jobs): **14m 56s**.
- `CI/pretext` (Linux, 12 files, 410/410 units, `TSCERT_STEP_LIMIT=180`): **9m 21s** verification step (**10m 06s** job).

---

## Ordered Workstreams

Each workstream is an independent, mergeable PR preserving `mode8Accepted_sound`,
zero `sorry`, zero project axioms, 410/410 Pretext, and 100% `tools/` shallow
census.

### Workstream 1 — Move semantic type computations from `tools/` into Lean (shrink trust boundary)

1. **Compute declared reach `Acc(T)` in Lean from `TypeGraph`:**
   - Remove `accOfTypeTerm` and `instantiateParams` from `tools/type-term.mts`.
   - Pass only the root parameter index and `"**"` marker on the wire; derive
     `List AccPath` in Lean from the elaborated `TypeGraph` in
     `Verification/Source/Lowering/` (rejecting opaque/recursive types with
     located diagnostics).
   - Retire `AccPath` list wire fields and update `tests/json-field-names.mts`
     and the forged-`AccPath` control in `tests/single-pass-controls.mts`.
2. **Classify `TypedArray` views vs plain arrays in Lean:**
   - Remove `classifySpineTypeNode` and `classifySpineRoot` from
     `tools/type-term.mts`.
   - Emit uniform syntactic spine/cell regions `(x, path, "*" | "#")` for both
     `Modifies`/`Effects` and `AtMost`/`Join`, and resolve `Region.viewBuffer`
     vs `Region.spine`/`Region.pathCells` once in Lean from `TypeGraph`.
3. **Consolidate effect annotation parsing in `tools/type-term.mts`:**
   - Merge `statementOf`, `effectSpecOf`, `localEffectSpecOf`, and
     `parseEffectArg` into one mechanical syntactic AST parser emitting raw
     effect keys, changes, effect variables, and `Join` trees; perform slot
     binding, default-parameter resolution, and `Join` normalization once in
     Lean.

**Acceptance:** `tools/type-term.mts` drops by ~400–600 lines; `tests/json-field-names.mts`,
all `effects-*` / `poly-*` / `modifies-*` cases, `make test`, and shallow
census on `tools/type-term.mts` pass.

### Workstream 2 — Restore 60 s Pretext stage limit & split monolithic Lean modules

1. **Fast-path `PassProposals` for explicit `Effects<P, T>`:**
   - In `Verification/Source/Claims/PassProposals.lean`, skip `settleInferred`
     and `SinglePass.lackingFacts` re-walks when `f.stated` carries an explicit
     `EffectSpec` (`spec.isSome`), running one `directWalk` for auxiliary
     proposals (`freshRegion`, `freshObj`, `preservesPublic*`).
   - Verify `rich-inline.ts#prepareRichInline@12753` completes cold under the
     default 60 s limit and remove `TSCERT_STEP_LIMIT: "180"` from
     `.github/workflows/ci.yml`.
2. **Split the three monolithic Lean files along section boundaries:**
   - Split `EffectSpecCheck.lean` (13.5k lines), `TolerantFramesPoly.lean`
     (12.0k lines), and `LocalConfinement.lean` (9.4k lines) into focused
     3–4k-line submodules (definitions/proposer, step-checker soundness,
     walk/exit soundness) so `delta3` read-cutoff avoids recompiling unrelated
     proofs when a single section changes.

**Acceptance:** `CI/pretext` passes cold with default `TSCERT_STEP_LIMIT` (60 s);
warm incremental `delta3` rebuilds after a single-section edit report read
cutoffs across untouched submodules.

### Workstream 3 — World-monotone `owner = none` & per-module `@state` ownership

1. **Attach `owner = none` (`!isConfined W`) to `FreshRegionAt` / `FreshObjectAt`:**
   - Prove from `AllocationWorlds.lean` (`allocation_safe_plain`,
     `arr_alloc_rule_plain`, `WExt_roleAt`) that every fresh allocation carries
     monotone `owner = none`.
   - Retire `specConfOwnedArr` and collapse `publicCells` / `publicSpines` into
     the uniform `owner = none` predicate.
2. **Per-module ownership (`owner : Option ModuleId`) for `"@state"`:**
   - Tag confined bindings with their declaring module ID rather than a global
     `Option Unit`, so module $`A`$'s allocations and parameters are disjoint
     from module $`B`$'s `"@state"` whenever $`A \ne B`$.
   - Retire `preservesPublicHeap` / `publicResult` where per-module disjointness
     suffices, simplify `LocalConfinement.Table`, and remove the
     `getEngineProfile()` hoist workaround in `dev/paper-rules/pretext/src/line-break.ts`.

**Acceptance:** Net reduction of ~4,000–6,000 lines across
`LocalConfinement.lean`, `TolerantFramesConfined.lean`, `EffectSpecCheck.lean`,
and `docs/SOURCE-CONTRACTS.md` native flags; 410/410 Pretext and `make test`
pass.

### Workstream 4 — Unify `Modifies` / `Effects` representation & repository hygiene

1. **Fold legacy `Footprints.Footprint` into `EffectSpec`:**
   - Represent `Modifies<P, T>` as an `EffectSpec` with `dflt = .keep` (or
     explicit default), eliminating parallel `exits`/`regions` vs `spec`
     branches in `CallEffects`, `EffectCodec`, `ContractExits`, `SinglePass`,
     and `PassProposals`.
2. **Deduplicate `EffectSpecCheck.SpecNode` against `SinglePass`:**
   - Replace overlapping alias/freshness fields in `SpecNode` with queries over
     `SinglePass`'s `HeapKnowledge` / `Separation`.
3. **Relocate Pretext fixture out of `dev/paper-rules/`:**
   - Move `dev/paper-rules/pretext/` to a permanent benchmark/tier path (such as
     `tests/pretext/` or `benchmarks/pretext/`), remove the retired
     `dev/paper-rules/` directory, and update `.github/workflows/ci.yml` and
     [ANNOTATIONS.md](../ANNOTATIONS.md) / [DESIGN.md](../DESIGN.md) links.

**Acceptance:** Single effect representation end-to-end, zero `paper-rules`
directory relics, `make test`, `make test-installed-cli`, `CI/pretext`, and
`node tests/docs.mts` all green.
