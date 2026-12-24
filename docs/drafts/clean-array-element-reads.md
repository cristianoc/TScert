# Clean-array preconditions for indexed element reads

## The existing mechanism this extends

This extends two existing mechanisms documented in [FOOTPRINTS.md](../FOOTPRINTS.md) and [SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md):

1. **Checked local-object confinement (`LocalConfinement`)** (`lean/Verification/Programs/LocalConfinement/Defs.lean`, `Propose.lean`, `Soundness.lean`, `TolerantFramesConfined.lean`):
   - **The fact:** `LocalConfinement.ConfinedWith` tracks a private location set `Priv ⊆ [m₀, h.length)` that is closed from outside (`Confinement.ClosedOut h Priv`), together with `OwnedArrays h ρ nc.ownedArr Priv` (every slot `x ∈ nc.ownedArr` has its array spine and element cells in `Priv`).
   - **Its stable operations:** `LocalConfinement.checkNode` / `Propose.step` admits array allocations (`isFreshArrObjTerm`, `FreshRegion` calls), `.var` copies, in-bounds element writes (`isConfArrElemWrite`), and calls whose checked frame only modifies `owned`/`ownedArr` (`isConfCall`, e.g. `Array.prototype.push`, `pop`, `%ElementAt%`); any escape to external code (passing a slot in `holders` to an unknown function or writing it into a non-owned object) evicts `ownedArr`.
   - **The checked contract:** `SinglePass.checkWalkConfinement` verifies `LocalConfinement.checkStartConfinement` and `LocalConfinement.checkNodeFast` at every visited node; `TolerantFramesConfined` proves `ConfinedAt` preservation on normal and exceptional exits.

2. **Callable preconditions (`CallEffects.Effect.Requires` / `PromiseCalls.requiresApp`)** (`lean/Verification/Semantics/Exits/EffectSignatures.lean`, `lean/Verification/Programs/PromiseCalls.lean`, `lean/Verification/Programs/SinglePass.lean`):
   - **The checked contract:** A signature's `Effect` states `requires : Option ElemPred` and `pre : List IndexFact`. At a call node, `PromiseCalls.preconditionHolds` discharges those preconditions against the node's `Knowledge` and `PromiseCalls.requiresApp_exits_sound` unlocks the signature's postconditions (`exits.normal.ensures`).

### Existing mechanism (pseudo-code from code)

```
-- EffectSignatures.lean
Effect.Requires e r args h :=
  (∀ R, e.requires = some R → ElemsAt R r h) ∧
  (∀ F ∈ e.pre, F.HoldsAt ⟨callEnv r args, h⟩ (callEnv r args) h)

-- Confinement.lean
OwnedArrays h ρ ownedArr Priv :=
  ∀ x ∈ ownedArr,
    (∀ loc, elementsOf (ρ x) = some loc → Priv loc) ∧
    (∀ loc, some loc ∈ spineCells h (ρ x) → Priv loc)

-- PromiseCalls.lean
preconditionHolds k eff t :=
  (eff.requires.isSome || !eff.pre.isEmpty) &&
  checkRequires k eff.requires t &&
  checkPre k eff.pre t

-- tools/intrinsics.mts (%ElementAt%)
%ElementAt%<T>(xs: readonly T[], k: number):
  overload 0: () => T | undefined                          -- no pre, no postcondition
  overload 1: [pre: 0 <= k < xs.length] => T               -- after: result = xs[k]
```

### Concrete example before the change

```ts
export function bumpLast(flag: boolean): number[] {
  const xs: number[] = [];
  if (flag) xs.push(1);
  const last: number | undefined = xs[xs.length - 1];
  if (last !== undefined) {
    xs[xs.length - 1] = last + 1;
  }
  return xs;
}
```

Step by step today:
1. `const xs: number[] = []` allocates a fresh array (`[arraySpineKey, protoKey]`); `LocalConfinement.propose` records `xs ∈ ownedArr`.
2. `if (flag) xs.push(1)` modifies only `xs`'s spine (`extend`), keeping `xs ∈ ownedArr`.
3. `xs[xs.length - 1]` lowers to `%ElementAt%(xs, %12)` where `int(%12)` and `%12 = len(xs) - 1`.
   - Overload 1 requires `0 ≤ %12` (i.e. `1 ≤ len(xs)`), which does not hold because `flag` may be `false`.
   - Overload 0 matches and returns `number | undefined` with no postcondition.
4. On the `last !== undefined` branch, `0 ≤ len(xs) - 1` is still unknown, so `xs[xs.length - 1] = last + 1` is refused (`No rule derives this writeAt`, premise `0 ≤ %18 ✗`).

Why Overload 0 cannot unconditionally state `result === undefined || 1 <= xs.length`: on an external or escaped JS `Array`, external code may have attached an own non-index property such as `xs[-1] = 99` (`pipeline/examples/invalid-array-read-defined.ts`), where `xs[-1] !== undefined` holds while `xs.length` is `0` or `k = -1 < 0`.

### Proposed change

1. **Semantic property (`Footprints.NoNonIndexOwnFields`, `ClosedFootprints.lean`):**
   ```
   NoNonIndexOwnFields v :=
     ∀ k l, (fieldsOf v).lookup k = some l → k = arraySpineKey ∨ k = protoKey
   ```
   - Strengthen `FreshRegionAt` (`ClosedFootprints.lean`) and `OwnedArrays` (`Confinement.lean`) with `NoNonIndexOwnFields` (trivially true of `makeAt .absent [arraySpineKey, protoKey]`, vacuously true of `null`/`undefined`, and audited of every `FreshRegion` native `ArrayCreate`).
   - Because `LocalConfinement` checks `ClosedOut h Priv` and evicts `ownedArr` on any escape to external code or non-owned storage, `x ∈ (conf.at l).ownedArr` establishes both that `ρ x` was allocated as a clean array and that no external JS code has ever held a reference to `ρ x` to attach a non-index property.

2. **Callable precondition (`Effect.preClean : List Nat := []`, `EffectSignatures.lean`, `EffectCodec.lean`, `tools/declaration-types.mts`):**
   - `Effect.Requires` gains `∀ p ∈ e.preClean, NoNonIndexOwnFields (callEnv r args p)`.
   - `Effect.plain` requires `e.preClean.isEmpty`; `Effect.covers` checks `e1.preClean.all (e2.preClean.contains ·)` (contravariant weakening: the weaker effect `e2` may require at least every clean position `e1` requires); `Effect.keeps` requires `e.preClean.isEmpty` and `Effect.drop` preserves `e.preClean`.
   - `PromiseCalls.preconditionHolds` / `requiresApp` / `requiresTree` take `ownedArr : List Nat := []` and check `eff.preClean.all (fun p => match slots[p]? with | some x => ownedArr.contains x | none => false)`.
   - `SinglePass.WalkEnv` carries `ownedArr : Nat → List Nat := fun _ => []`, populated from `confinement.map (fun c l => (c.at l).ownedArr)`. `proposeConfinement` (`Source/Claims/Json.lean`) keeps `some conf` when any node calls a signature with `!eff.preClean.isEmpty` and non-empty `(conf.at l).ownedArr`.
   - `TolerantFramesConfined` discharges `hclean : ∀ j ∈ (conf.at l).ownedArr, NoNonIndexOwnFields (ρ j)` directly from `ConfinedAt`.

3. **Clean-array overload on `%ElementAt%` (`tools/intrinsics.mts`):**
   - Overload 0 (arbitrary array): `() => T | undefined` (unchanged; remains first so synthesis chooses `T | undefined` when bounds are unknown).
   - Overload 1 (proven in-bounds): `[pre: [0 <= k < xs.length]] => T`, `after: [result = xs[k]]` (unchanged; partitioned ahead of Overload 0 by `CertificateProducer` because it states a precondition).
   - Overload 2 (clean confined array, safe integer key): `[preClean: [1], pre: [int(2)]] => T | undefined`, `after: [result === undefined || 1 <= xs.length, result === undefined || 0 <= k, result === undefined || k < xs.length]`.

### Concrete examples after the change

1. **`bumpLast` (and `appendOrExtend`):**
   - At `xs[xs.length - 1]`, `xs ∈ (conf.at n13).ownedArr` and `int(%12)` hold.
   - `directCall` selects Overload 2 (`preClean: [1]`, `pre: [int(2)]`), emitting `(last === undefined) ∨ (1 ≤ len(xs))`, `(last === undefined) ∨ (0 ≤ %12)`, and `(last === undefined) ∨ (%12 < len(xs))`.
   - On `last !== undefined`, `1 ≤ len(xs)` is released; `xs[xs.length - 1] = last + 1` discharges `0 ≤ len(xs) - 1 < len(xs)` and verifies.
2. **`badArrayReadDefined` (external parameter `xs: number[]`):**
   - `xs` is an entry parameter, never in `ownedArr`. Overload 2 fails `preClean: [1]`; Overload 0 gives no bound; refused.
3. **`escapedLocalArrayRead` (local `const xs: number[] = []; leak(xs);`):**
   - `leak(xs)` passes `xs ∈ holders` to an unknown callable; `LocalConfinement` evicts `ownedArr` to `[]` after `leak(xs)`. Overload 2 fails `preClean: [1]`; refused.
4. **`localWriteAfterPop` (local `xs`, read `last !== undefined`, then `xs.pop()`, then `xs[xs.length - 1] = ...`):**
   - `xs.pop()` has footprint `{ this.[]: any }`, so Tolerant Frames drops `1 ≤ len(xs)` after `xs.pop()`; refused.

## What this duplicates

| Concern modeled | Where the rest of the verifier models it | Why this reads it or stays separate |
| --- | --- | --- |
| Freshness and escape of local arrays | `LocalConfinement` (`OwnedArrays`, `checkNode`, `TolerantFramesConfined`) | Reads `ownedArr` directly; adds no second escape analysis or front-end inference. |
| Call preconditions and signature selection | `CallEffects.Effect.Requires`, `PromiseCalls.preconditionHolds`, `SinglePass.directCall` | Extends `Effect.Requires` and `preconditionHolds` directly; adds no new `HasTyWith` or `StepEvidence` constructor. |
| Guarded postcondition release (`last !== undefined`) | `IndexFact.guarded`, `HeapKnowledge.unguardedInstances`, `HeapKnowledge.eliminateEithers` | Extends existing guarded linear facts and variable elimination across edges. |
| Wire encoding of call effects | `tools/declaration-types.mts`, `tools/type-graph.mts`, `EffectCodec.lean`, `tests/json-field-names.mts` | Adds one optional `preClean` field to `CallEffect` alongside `pre` and `requires`. |
| Estimated size (measured from code) | `ClosedFootprints.lean`, `Confinement.lean`, `EffectSignatures.lean`, `PromiseCalls.lean`, `LocalConfinement/{Defs,Soundness}.lean`, `EffectSpecCheck/{Preservation,SoundnessStep,SoundnessNode}.lean`, `SinglePass.lean`, `TolerantFrames{Walk,Confined,Spec,Poly}.lean`, `Source/Claims/Json.lean`, `EffectCodec.lean`, `tools/{declaration-types,type-graph,intrinsics}.mts` | Localized additions to existing structures and proofs. |
