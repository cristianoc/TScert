# Callback-Postcondition `every` Lifting, Exact-Key `Array.from`, and Nested Array Writes

## The existing mechanism this extends

This design extends five existing mechanisms (no new effect language, no new
calculus construct, no front-end heuristic inference) to verify
multidimensional arrays constructed by higher-order factories (`Array.from`,
`Array.prototype.map`) and indexed or written in nested loops (including
descending loops):

1. **Defined element-read expectations** ([SOURCE-ELABORATION.md](../SOURCE-ELABORATION.md)):
   `Synthesis.lean` (`expectedElement`) already proposes defined (non-`undefined`)
   element types on read sites whose surrounding expectation excludes
   `undefined` (such as `const x: number = xs[i]`), forcing `SinglePass` to
   discharge the bounds check (`%ElementAt%` Overload 1 or `boundedRead`).
2. **Closed own-key bounds `ownKeysT`** ([POSITIVE-TYPES.md](../POSITIVE-TYPES.md), [SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md)):
   `Types.lean` (`ownKeysT`), `PositiveNormalization.lean` (`Clause.keyBounds`),
   and `Synthesis.lean` (`HasTyUsing.alloc`) already give freshly allocated
   object literals such as `{ length: m + 1 }` the exact own-key bound
   `ownKeysT ⟨true, ["length"]⟩` (proving `[Symbol.iterator]` is absent), while
   open structural parameters such as `items: { readonly length: number }`
   carry no own-key bound.
3. **Callback contract extraction `cbSigOf` and `PromiseWith`** ([FOOTPRINTS.md](../FOOTPRINTS.md), [SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md)):
   `PositiveGraphs.cbSigOf` already extracts `(Rc_cb, Acc_cb, R_cb)` for every
   callback parameter of a callable arrow and passes `cbSig` to
   `CallEffects.PromiseWith`. `GraphCodeSpec` (`TypingBasics.lean`) and
   `SinglePass.run` already certify closure bodies (`CodeEntry`) with
   `entryIndices` and `ensures`.
4. **Quantified element invariants `IndexFact.every`** ([ARITHMETIC.md](../ARITHMETIC.md)):
   `IndexFact.every` already represents universal element invariants
   $`\forall a \le i < b.\ \Phi(i, \mathrm{arr}[i])`$ (including element-length
   facts `Bound.project .length []`), with proved preservation across in-bounds
   inner-row overwrites (`IndexWrites.denseWriteFootprint`, `typeSpineQuery`,
   `Survival.lean`).
5. **Element-read witnesses and `instantiateEvery`** ([ARITHMETIC.md](../ARITHMETIC.md)):
   `HeapKnowledge.elementFacts` / `instantiateEvery` already instantiates
   `IndexFact.every` at element-read witnesses `IndexFact.element r arr idx`.

### Existing mechanisms as pseudo-code

```text
-- 1. Synthesis.lean (currently):
on .indexWrite recv idx rhs / .index recv idx / .arith op l r:
  synthesize recv (and numeric operands) with exp = none
  -> dp[i] gets `number[] | undefined`
  -> Lowering/Types refuses dp[i][j] before SinglePass runs

-- 2. tools/contracts/globals.d.ts (currently):
Array.from(items: { readonly length: number }, mapfn): U[]
  has only the open-record `any`-effect overload (necessarily, because an open
  `{ readonly length: number }` may carry `[Symbol.iterator]`, see
  `invalid-array-from-iterator.ts`).
  It cannot distinguish a closed `{ length: m + 1 }` literal (`ownKeysT`), so
  `dp.length === m + 1` and `FreshRegion` / `KeepSpines` are lost.

-- 3. EffectSignatures.lean + CallEffects.PromiseWith + CodeEntry (currently):
CodeEntry checks a local closure body with `entryIndices = []` and `ensures = []`,
discarding proved capture-dependent return facts (e.g. `ret.length === n + 1`).
CallEffects.Effect has no `resultElementsFrom`, so `Array.from` and
`Array.prototype.map` return `FreshRegion<U[]>` with `result.length`, but no
`IndexFact.every` lifting the callback's return postcondition to every element.

-- 4. IndexWrites.lean (.boundedRead) + HeapKnowledge.elementFacts (currently):
Checker.boundedWrites (.boundedRead a i p) returns `HeapKnowledge.shift k`
without emitting an `IndexFact.element 0 (a + 1) ...` witness or calling
`withElementsAfter`, and `elementFacts` only handles slot-valued `IndexShift`s
(`idx.asSlot?`), not constant shifts `⟨[], c⟩`.
```

### Concrete example: `descending-loop-2d-dp` (`lcsTable`)

```ts
export function lcsTable(a: readonly string[], b: readonly string[]): number {
  const m: number = a.length;
  const n: number = b.length;
  const dp: number[][] = Array.from({ length: m + 1 }, (): number[] =>
    new Array<number>(n + 1).fill(0),
  );
  for (let i: number = m - 1; i >= 0; i -= 1) {
    for (let j: number = n - 1; j >= 0; j -= 1) {
      if (a[i] === b[j]) {
        dp[i][j] = dp[i + 1][j + 1] + 1;
      } else {
        const down: number = dp[i + 1][j];
        const right: number = dp[i][j + 1];
        dp[i][j] = down >= right ? down : right;
      }
    }
  }
  return dp[0][0];
}
```

#### Step-by-step trace BEFORE this change

1. `Array.from({ length: m + 1 }, () => new Array<number>(n + 1).fill(0))`
   selects the open `any`-effect overload, producing `number[][]` with no
   `dp.length === m + 1` and no `every` fact on row lengths.
2. `dp[i][j] = dp[i + 1][j + 1] + 1`:
   `dp[i]` and `dp[i + 1]` get `number[] | undefined`, causing lowering to
   refuse the nested indexing before `SinglePass` runs.
3. Even with row lengths known, `return dp[0][0]` reads `dp[0]` via
   `.boundedRead` at constant index `0`, which emits no `element` witness and
   cannot instantiate `every` for `dp[0].length === n + 1`.

#### Proposed changes

1. **Defined element-read expectations (`Synthesis.lean`):**
   Add `requireDefined : Bool := false` to `expr`, `exprCall`, `exprCallAt`,
   `actuals`, `called`, and `applyCall`, alongside `expectedDefinedElement` and
   `calleeReqDefs`. Pass `requireDefined := true` for non-optional dereference
   and method receivers (`.read`, `.write`, `.index`, `.indexWrite`, `.elemAt`,
   `.invoke`), for operands of numeric-only operators (plus `.add` when `exp`
   excludes `string` and `undefined`), and for call arguments where every
   fitting signature excludes `undefined` (`Answers G P .isUndef false`). When
   `requireDefined` or a defined expected type is active and a fitting overload
   returns `result \ {undefined}`, propose that defined type. `SinglePass`
   still independently discharges the bounds check (`%ElementAt%` Overload 2 or
   `boundedRead`); out-of-bounds reads/writes remain refused.
2. **Exact-key contract wrapper `Exact<T>` (`helpers.d.ts`, `foreign-contracts.mts`, `Equations/Core.lean`):**
   Expose `Exact<T>` in native contract declarations, lowering to the existing
   `ownKeysT ⟨true, fieldKeys⟩` key bound on `Clause.refs`. Give `Array.from`
   on `Exact<{ readonly length: number }>` an audited pure (`Effects<{}, U>`)
   overload with `@requires safeInteger(items.length) && 0 <= items.length`,
   `@ensures result.length === items.length`, `FreshRegion<U[]>`, and
   `@resultElementsFrom mapfn` (requiring `{}` because `items.length` is a plain
   object field that an aliased mutable record could otherwise have mutated by
   `mapfn`), plus an `AtMost<KeepSpines>` overload without the post-call
   `result.length === items.length` clause, and an `AtMost<KeepSpines>` overload
   on `Dense<readonly V[]>` with `@ensures result.length === items.length` and
   `@resultElementsFrom mapfn`. An open `items: { readonly length: number }`
   lacks `ownKeysT` and continues to take the open `any`-effect overload
   (`invalid-array-from-iterator.ts` stays refused). Also add
   `@resultElementsFrom callbackfn` to `Array.prototype.map`'s `KeepSpines`
   overload in `tools/contracts/arrays.d.ts`, and resolve `.alloc` literal field
   reads (`{ length: m + 1 }.length` $`\mapsto`$ `m + 1`) in
   `HeadInference.substCallLinear`.
3. **Proved `Callback-Post` (`resultElementsFrom` on `Effect` + certified closure `IndexFact.closure`):**
   - Add `resultElementsFrom : Option Nat := none` to `CallEffects.Effect`
     (`EffectSignatures.lean`, `EffectCodec.lean`, `tools/`).
   - In `CallEffects.PromiseWith`, when `effect.resultElementsFrom = some p`,
     conjoin `effect.resultElementsPost Ξ Acc r args j U h' u`: for any
     predicate `Q_elem : Val → Heap → Prop` preserved by
     `effect.schema.normal.frame` and established on every normal return of
     `args[p]` (under a callback signature admitted by `AdmitsCbAt` at `Acc`),
     every index `k` of `u`'s dense spine (`0 ≤ k < s.length`) is present and
     satisfies `Q_elem v_el h'`. Vacuously `True` when `none`.
   - Extend `CodeEntry` (`TypingBasics.lean`) with optional heap-independent
     `capturePre : List IndexFact := []` and `returnBody : List BodyClause := []`
     (default `[]`), certified by `SinglePass.run` (`entryIndices := capturePre`,
     `ensures := returnBody.map toReturnFact`) via `computeCbPostCodes` in
     `Json.lean` (cached on `MemberPrep`, reading proved return-node knowledge
     from the closure's walk — zero front-end inference) and recorded in
     `PassChecker.ordinary (cbPosts)`.
   - Add heap-independent `IndexFact.closure (slot code : Nat) (captures : List Nat)`
     holding when `ρ slot` is the closure for `code` with environment
     `captures.map ρ`. Emitted at `Tm.makeAt` (`IndexWrites.closureAtoms`);
     consumed by `PromiseCalls.callbackResultEveryAtoms` /
     `PromiseCalls.withEnsures` when `eff.resultElementsFrom = some p`,
     `cbPosts[code] = true`, `k.indices` entails `ce.capturePre` at the call
     site, and every clause in `ce.returnBody` satisfies
     `BodyClause.preservedByClosed` against `eff.schema.normal.frame.closed?`,
     emitting
     `IndexFact.every 0 [] .zero (.ofTerm (.length 0)) (body.map ...)`.
   - Before `inferredSettle` runs on a unit with loop-head cuts and a
     `resultElementsFrom` call, `FilePlans.seedCutEvery` (`MemberSettle.lean`)
     propagates proved `every`/separation facts arriving on incoming edges into
     cut candidates iteratively across nested/sequential loops; `inferredSettle`
     drops any candidate not preserved on a back-edge, and
     `seedCutEvery_recandidated` (`PassUnitInferred.lean`) preserves `PassUnitSafe`.
4. **Constant-index `boundedRead` & `instantiateEvery` (`IndexWrites.lean`, `HeapKnowledge.lean`):**
   - In `Checker.boundedWrites` (`.boundedRead a i p`), emit
     `IndexFact.element 0 (a + 1) idx` (variable shift `⟨[(.value (s + 1), 1)], 0⟩`
     or constant shift `⟨[], c⟩`) via `boundedReadOutput` and call
     `HeapKnowledge.withElementsAfter`, proved directly from `boundedRead_safe`.
   - Extend `HeapKnowledge.elementFacts` / `instantiateEveryConst` to handle
     constant `IndexShift`s `⟨[], c⟩` (`c ≥ 0`) alongside slot shifts.

#### Step-by-step trace AFTER this change

1. `() => new Array<number>(n + 1).fill(0)` is certified with
   `capturePre = [int(n), 0 <= n, n <= 4294967295]` and
   `returnBody = [elem.length === n + 1]`. At `Tm.makeAt`, `k.indices`
   entails `capturePre`, emitting `closure(cb, code, [n])`.
2. `Array.from({ length: m + 1 }, cb)` matches `Exact<{ readonly length: number }>`
   at `E = {}` (`KeepSpines`), discharges `safeInteger(m + 1) && 0 <= m + 1`,
   and emits `dp.length === m + 1`, `forall k in dp: dp[k].length === n + 1`,
   and `FreshRegion` separation.
3. Descending loops `i = m - 1 .. 0` and `j = n - 1 .. 0` carry `0 <= i <= m - 1`,
   `0 <= j <= n - 1`, `dp.length === m + 1`, and
   `forall k in dp: dp[k].length === n + 1`.
4. `dp[i][j] = dp[i + 1][j + 1] + 1` proposes `number[]` for `dp[i]` and
   `dp[i + 1]` and `number` for `dp[i + 1][j + 1]`, discharges all bounds via
   `every` instantiation, and preserves `every` across the in-bounds dense
   overwrite (`denseWriteFootprint` + `typeSpineQuery`).
5. `return dp[0][0]` discharges `0 < dp.length`, `.boundedRead` emits
   `element(row0, dp, ⟨[], 0⟩)`, `instantiateEvery` derives
   `row0.length === n + 1`, discharges `0 < row0.length`, and returns `number`.

#### Negative controls (all stay refused)

- `invalid-array-from-iterator.ts`: open `items: { readonly length: number }`
  lacks `ownKeysT` → does not match `Exact` overload → stays refused.
- `invalid-array-from-mutates-length.ts`: mutating `spec.length = 5` inside
  `Array.from(spec, ...)` makes the callback impure, so the pure `Exact`
  overload with `result.length === items.length` does not apply → refused (and
  reads `undefined` under Node).
- `invalid-ragged-2d-dp-write.ts`: arbitrary `dp: number[][]` has no `every`
  row-length invariant → stays refused.
- `invalid-descending-loop-2d-dp-underflow.ts`: loop condition `i >= -1` allows
  `dp[-1][0] = 1` → refused (and throws `TypeError` under Node).
- `invalid-callback-post-nonuniform.ts`:
  `Array.from({ length: m }, (_, idx) => new Array<number>(idx).fill(0))` has
  row length depending on `idx` (not capture-only) → refused (and reads
  `undefined` under Node).
- Forged-fragment control in `tests/single-pass-controls.mts`: forging
  `resultElementsFrom` out of range, forging `exact` on an open record, or
  dropping `resultElementsFrom` is refused.

## What this duplicates

| Concern | Modeled here | Existing verifier model | Relation |
| --- | --- | --- | --- |
| Element-read receiver typing | `Synthesis.lean` `requireDefined` + `calleeReqDefs` | `expectedElement` + `%ElementAt%` / `boundedRead` | Extends `expectedElement` to non-optional receivers and defined-argument callees |
| Closed-key record parameter | `Exact<T>` contract wrapper | `ownKeysT ⟨true, ks⟩` (`Types.lean`, `Synthesis.lean`) | Exposes existing `ownKeysT` key bound in contract declarations |
| Callback return postcondition | `resultElementsFrom` on `Effect` + `CodeEntry` `capturePre`/`returnBody` + `IndexFact.closure` + `seedCutEvery` | `PromiseWith` (`AdmitsCbAt`) + `SinglePass.run` `ensures` + `IndexFact.every` + `inferredSettle` | Reuses `AdmitsCbAt`, `SinglePass.run` `ensures`, `IndexFact.every`, and `Recandidated` directly |
| Constant-index element witness | `.boundedRead` emits `element 0 (a+1) ⟨[], c⟩` | `HeapKnowledge.elementFacts` / `instantiateEvery` | Generalizes `IndexShift` witness from `asSlot?` to `asSlot?` or constant `⟨[], c⟩` |
