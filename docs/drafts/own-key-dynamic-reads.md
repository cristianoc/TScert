# Own-key dynamic dictionary reads (`ownKey` / `ownIndexRead`)

Guarding a dynamic string-key lookup `map[key]` on a dictionary `{ readonly [k: string]: T }` (or mutable `{ [k: string]: T }`) with `Object.hasOwn(map, key)` guarantees in ECMA-262 (`sec-object.hasown`) that `key` is an own property of `map` and therefore `map[key]` reads that own property directly without consulting `Object.prototype`. By contrast, `key in map` checks inherited prototype properties (such as `toString`, `constructor`, `valueOf`), so `map[key]` may return a function from `Object.prototype` and must remain refused.

## The existing mechanism this extends

This extends [tolerant frames and heap knowledge](../FOOTPRINTS.md) (`HeapKnowledge.IndexFact`, guarded postconditions `IndexFact.guarded`) and the checked expression step rules (`HeapExpressionRules.StepEvidence`, specifically `StepEvidence.boundedRead`), within the [Footprints](../FOOTPRINTS.md) and [Arithmetic / guarded clauses](../ARITHMETIC.md#guarded-clauses) general mechanisms ([general mechanisms](../DESIGN.md#general-mechanisms)).

### Existing mechanism (read from the code)

1. **Dictionary indexing (`HasTyWith.indexDict`, [ProgramTyping.lean](../../lean/Verification/Verifier/Programs/ProgramTyping.lean)):**
   ```text
   HasTyWith Γ a RefT
   Represents G RefT (.dict fs [] vs ix os ms ks cs st)
   HasTyWith Γ key Kt, Represents G Kt (keyClause KK), KK.within K = true
   (K, A) ∈ ix, Represents G U .undef, KK ≠ .strings
   ────────────────────────────────────────────────────────────────────────
   HasTyWith Γ (.indexAt a key) (A ++ U)
   ```
   The side condition `KK ≠ .strings` exists solely because when `flds.lookup f = none`, JavaScript falls back to `Object.prototype` (`Step.indexMissing`), whereas the calculus returns `undefined`.
   Currently, [Lowering/Types.lean](../../lean/Verification/Source/Lowering/Types.lean) also refuses any `.index` with a `.str` key type eagerly during lowering with the `Object.prototype` diagnostic.

2. **Guarded call postconditions (`IndexFact.guarded`, [IndexFacts.lean](../../lean/Verification/Model/Denotational/Footprints/IndexFacts.lean), [PromiseCalls.lean](../../lean/Verification/Verifier/Programs/PromiseCalls.lean)):**
   A native contract stating `@ensures result === false || P` lowers to `IndexFact.guarded 0 [] .fls P`. On the truthy branch of `if (call(...))`, `SinglePass` unwraps the guard (`unwrapGuarded`), making `P` available in `k.indices`.

3. **Knowledge-checked read steps (`StepEvidence.boundedRead`, [HeapExpressionRules/Defs.lean](../../lean/Verification/Verifier/Programs/HeapExpressionRules/Defs.lean), [IndexWrites.lean](../../lean/Verification/Verifier/Programs/IndexWrites.lean)):**
   ```text
   j.term = .elemAt (.var a) (.var i)
   bounded k a i true ∧ Represents G (j.context[a]) (array of E) ∧ E <: j.type
   ───────────────────────────────────────────────────────────────────────────
   StepEvidence.boundedRead a i sub  (normal = .empty, output = shift k)
   ```

### Concrete example

Positive case (`hasown-dynamic-key-read.ts`):
```ts
export function lookupOwn(
  map: { readonly [key: string]: number },
  key: string,
): number | undefined {
  if (Object.hasOwn(map, key)) {
    return map[key];
  }
  return undefined;
}
```

Negative control (`invalid-in-operator-dynamic-key-read.ts`):
```ts
export function lookupIn(
  map: { readonly [key: string]: number },
  key: string,
): number | undefined {
  if (key in map) {
    return map[key];
  }
  return undefined;
}
```

- **Before:** Both functions are refused at `map[key]` in `Lowering/Types.lean` because `key` has type `string` (`KK = .strings`).
- **After:**
  1. `Object.hasOwn(map, key)` calls the audited dictionary overload of `Object.hasOwn` in `tools/contracts/globals.d.ts`:
     ```ts
     /**
      * @spec ECMA-262 sec-object.hasown
      * @host the parameter is a dictionary, whose family admits no host object
      * @ensures result === false || ownKey(o, v)
      */
     function hasOwn(o: { readonly [k: string]: unknown }, v: PropertyKey): Effects<{}, boolean>;
     ```
     Its normal exit produces `IndexFact.guarded r [] .fls (.ownKey map key)`.
  2. On the true branch of `if (Object.hasOwn(map, key))`, `SinglePass` unwraps `.guarded`, releasing `IndexFact.ownKey map key` into `k.indices`.
  3. At `return map[key]`, `Lowering/Types.lean` lowers `map[key]` to `.indexAt (.var map) (.var key)`. `CertificateProducer` finds `IndexFact.ownKey map key` in `k.indices` and emits `StepEvidence.ownIndexRead map key sub` (`sub : number <: number | undefined`). `Checker.boundedWrites` checks `ownIndexReadCheck` and proves `Step.indexField` fires (so `Step.indexMissing` / `Object.prototype` is unreachable) with empty normal effect (`Footprints.Closed.empty`).
  4. In `lookupIn`, `key in map` establishes no `ownKey` fact. At `map[key]`, `HasTyWith.indexDict` rejects `KK = .strings` and `ownIndexReadCheck` finds no `ownKey map key` in `k.indices`; `SinglePass` refuses the node with the `Object.prototype` diagnostic.

### Proposed changes

1. **`IndexFact.ownKey (obj key : Nat)`** ([IndexFacts.lean](../../lean/Verification/Model/Denotational/Footprints/IndexFacts.lean)):
   - Semantics: `∃ fs c oid f l, ρ obj = .objAt fs c oid ∧ propertyKey (ρ key) = some f ∧ fs.lookup f = some l`.
   - Depends only on `ρ obj` and `ρ key` (never on the heap `h`, since an object's field map `fs` is immutable in `Tm.objAt` and TScert admits no `delete` operator): `envOnly = true`, `entrySlots = []`, `slots = [obj, key]`, `support = some ([], .slots)`.
   - Wire & annotation syntax: `ownKey(o, v)` in [tools/bound-annotations.mts](../../tools/bound-annotations.mts), `{ ownKey: { object, key } }` in [tools/declaration-types.mts](../../tools/declaration-types.mts) and [EffectCodec.lean](../../lean/Verification/Source/EffectCodec.lean).

2. **Audited `Object.hasOwn` dictionary overload** ([tools/contracts/globals.d.ts](../../tools/contracts/globals.d.ts)):
   - Scoped to `o: { readonly [k: string]: unknown }` (a dictionary whose family admits neither host exotic objects nor arrays, matching `Object.values<T>(o: { readonly [k: string]: T })` immediately below it in `globals.d.ts`), and `v: PropertyKey`.
   - Under ECMA-262 `sec-object.hasown`, `Object.hasOwn(o, v)` returns `true` iff `ToPropertyKey(v)` (`propertyKey`) is an own property of `o` (stored in `fs` for every plain dictionary object).

3. **Proved step rule `StepEvidence.ownIndexRead (receiver key : Nat) (sub : PositiveCertificates.SubtypeChoices ι)`** ([HeapExpressionRules/Defs.lean](../../lean/Verification/Verifier/Programs/HeapExpressionRules/Defs.lean), [IndexWrites.lean](../../lean/Verification/Verifier/Programs/IndexWrites.lean)):
   - `ownIndexReadCheck G images j k receiver key sub` checks:
     1. `j.term = .indexAt (.var receiver) (.var key)`.
     2. `IndexFact.ownKey receiver key ∈ k.indices`.
     3. `j.context[receiver]? = some RefT`, `j.context[key]? = some Kt`.
     4. For every arm `l ∈ RefT` (`expand G [l] = [.dict fs [] vs ix ...]`), and every arm `lk ∈ Kt` (`expand G [lk] = [keyClause KK]`), there is `(K, A) ∈ ix` with `KK.within K = true` and `PositiveCertificates.checkUsing G images A j.type sub = true` — or, using a single `Represents` matching `indexDict`, `Represents G RefT (.dict fs [] vs ix ...)`, `Represents G Kt (keyClause KK)`, `KK.within K = true`, `(K, A) ∈ ix`, `checkUsing G images A j.type sub = true`.
   - Soundness (`ownIndexRead_sound` & `ownIndexRead_normal_sound`):
     From `ownKey receiver key`, obtain `fs, c, oid, f, l` with `ρ receiver = .objAt fs c oid`, `propertyKey (ρ key) = some f`, and `fs.lookup f = some l`. From `Represents G RefT (.dict ...)` and `Represents G Kt (keyClause KK)`, obtain `dictViewT KK (meaning G A)` and `KK.Admits f`. By `dictViewT_present` and `HeapOk`, `h[l]? = some v` with `meaning G A v`. Thus `Step.indexField hkey hlook hv` fires directly (leaving `h` unchanged and `SafePost` satisfied at `j.type` via `sub`, with `HeapKnowledge.shift k` preserved).
   - Exported automatically via `RuleExportMeta` (`StepEvidence`) into `--export rules catalog`, `--rule ownIndexRead`, `docs/RULES.md`, and `make rules-pdf`.

4. **Defer dynamic string-key refusal from lowering to `SinglePass` + refusal rendering** ([Lowering/Types.lean](../../lean/Verification/Source/Lowering/Types.lean), [Claims/RefusalReport.lean](../../lean/Verification/Source/Claims/RefusalReport.lean), [CertificateProducer.lean](../../lean/Verification/Verifier/Programs/CertificateProducer.lean)):
   - Remove the eager lowering refusal for `.dynamic` string keys in `Lowering/Types.lean` so `map[key]` lowers to `.indexAt`.
   - When `SinglePass` refuses an `.indexAt` expression whose key type expands to include `.str` (because `HasTyWith.indexDict` rejects `KK = .strings` and `ownIndexRead` failed without `ownKey`), `FilePlans.locatedRefusal` in `Claims/RefusalReport.lean` reports the existing `Object.prototype` refusal message (for both top-level functions and closures) so all unguarded negative cases (`invalid-index-signature`, `invalid-in-operator-dynamic-key-read`, etc.) retain the clear, located diagnostic.

## What this duplicates

| Concern | Modeled here | Rest of the verifier | Relation |
| --- | --- | --- | --- |
| Own-property witness fact | `IndexFact.ownKey obj key` | `IndexFact.same`, `IndexFact.int`, `IndexFact.guarded` (`IndexFacts.lean`) | Extends the single `IndexFact` inductive as an `envOnly` fact; reuses `IndexFact.guarded` and `SinglePass` guard unwrapping unchanged. |
| Checked index-read step | `StepEvidence.ownIndexRead` in `Checker.boundedWrites` | `StepEvidence.boundedRead` (`HeapExpressionRules/Defs.lean`, `IndexWrites.lean`) | Sibling knowledge-checked read step for dictionary own keys alongside array bounded reads; reuses `dictViewT_present`, `Step.indexField`, and `RuleExportMeta` unchanged. |
| Native contract | Dictionary overload of `Object.hasOwn` in `tools/contracts/globals.d.ts` | `Object.values` dictionary overload in `tools/contracts/globals.d.ts` | Uses the existing `.d.ts` contract and `@ensures` elaboration pipeline (`tools/bound-annotations.mts`). |
| Dynamic string-key refusal | Deferred to `SinglePass` + `FilePlans.locatedRefusal` (`Claims/RefusalReport.lean`) | `HasTyWith.indexDict` (`KK ≠ .strings`) | Eliminates the duplicate lowering-time check in `Lowering/Types.lean` so proved `SinglePass` knowledge governs acceptance. |
