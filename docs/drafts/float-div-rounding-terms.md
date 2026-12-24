# IEEE-754 Division and Rounding Terms (`floor`, `ceil`, `trunc`)

## The existing mechanism this extends

This extends the integer-projection term layer `HeapKnowledge.Term.Kind` owned
by [ARITHMETIC.md](../ARITHMETIC.md) (specifically `Term.Kind.bitMask`,
`IndexFacts.lean`, `HeapKnowledge.lean`, and `IndexWrites.bitMaskAtoms`),
together with audited bounded global contracts in
[SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md) (`tools/contracts/globals.d.ts`,
same mechanism as `Math.min` and `Math.max`).

### Existing mechanism as read from the code

In `IndexFacts.lean`, a linear term `Term` pairs a root slot and field path with
a `Term.Kind` reading an integer from the value at that path:

```text
Term.Kind := value | length | view | strLength | bitMask (mask : Nat)
Kind.isNum := true for value, bitMask _
Term.envOnly t := t.atEntry || ((t.kind.isNum || t.kind == strLength) && t.path.isEmpty)
kindValue h : Term.Kind → Val → Option Int
  | bitMask m, .num b => if m < 2^31 then some (intAnd (toInt32 b) m) else none
```

`IndexWrites.bitMaskAtoms` emits exact linear facts about `Term.now (.bitMask m) 0 []`
on numeric constants, `.var` copies, `&`, and `|`, and `HeapKnowledge.eliminateLinear`
runs Fourier–Motzkin elimination over all `IndexFact.linear` facts automatically
when dead temporary slots are dropped across CFG edges.

### Concrete example run through the mechanism today

```ts
export function lowerBound(xs: readonly number[], target: number): number {
  let lo: number = 0;
  let hi: number = xs.length;
  while (lo < hi) {
    const mid: number = Math.floor((lo + hi) / 2);
    const val: number = xs[mid];
    if (val < target) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}
```

Today:
1. `HeadInference` (`joined` at `HeadInference.lean:1416`) only proposes entry
   lower bounds (`coeff l < 0`), dropping `hi <= xs.length`.
2. At `n13: %15 = lo + hi`, `lo + hi` cannot be proved below $`2^{53} - 1`$.
3. Even with `int(%15)`, `%17 = %15 / 2` produces a non-integer IEEE-754 double
   (`0.5` when `lo = 0, hi = 1`), and `IndexWrites` emits zero facts for `.div`.
4. `Math.floor(%17)` has only `Effects<{}, number>`, so `%mid` has no `int` or
   range facts and `xs[mid]` fails `number | undefined <: number`.

### Proposed change

1. **Proved IEEE-754 division theorem (`SafeIntegers.lean`):**
   Define pure bit-level decoders `floorIntOfBits`, `ceilIntOfBits`,
   `truncIntOfBits : UInt64 → Option Int` (returning `some z` iff the finite
   double's floor/ceil/trunc is an integer $`z`$ with $`|z| < 2^{53}`$). Prove
   against Lean's constructive `Float.Model.UnpackedFloat.div` that for **every**
   two safe integers `|a| < 2^53` and `0 < |b| < 2^53`, binary64
   round-to-nearest-even division never crosses an integer boundary:
```math
\mathrm{doubleIntOrder}(\mathrm{arithBits}\ \mathtt{div}\ x\ y,\ n) = \mathrm{some}(\mathrm{compare}\ a\ (n \cdot b)) \quad (b > 0).
```
   Hence `floorIntOfBits (a / b) = some (a.fdiv b)`,
   `ceilIntOfBits (a / b) = some (-((-a).fdiv b))`, and
   `truncIntOfBits (a / b) = some (a.tdiv b)` with no extra side condition beyond
   `SafeInt x a`, `SafeInt y b`, and `b ≠ 0`.
2. **Extend `Term.Kind` (`IndexFacts.lean`, `HeapKnowledge.lean`, `EffectCodec.lean`):**
   Add `.floor | .ceil | .trunc` to `Term.Kind` with `Kind.isNum = true` (hence
   `envOnly = true` on empty paths, requiring zero heap framing),
   `kindValue` calling `floorIntOfBits`/`ceilIntOfBits`/`truncIntOfBits`, and
   `termRange` returning `valueRange` ($`-(2^{53}-1) \le t \le 2^{53}-1`$).
3. **Emit division facts in `IndexWrites.divAtoms` (proved sound via `div_doubleIntOrder`):**
   - For constant positive divisor `b = d ≥ 1`:
     - $`d \cdot \mathrm{floor}(0) \le a \le d \cdot \mathrm{floor}(0) + d - 1`$,
     - $`a \le d \cdot \mathrm{ceil}(0) \le a + d - 1`$,
     - $`d \cdot \mathrm{trunc}(0) - a \le d - 1`$, $`a - d \cdot \mathrm{trunc}(0) \le d - 1`$
       (and exact equality with `floor`/`ceil` when $`a \ge 0`$ or $`a \le 0`$),
     - plus `int(0)` and `0 = a` when $`d = 1`$.
   - For arbitrary dynamic positive divisor `b ≥ 1`:
     - safe-integer definedness for `floor(0)`, `ceil(0)`, `trunc(0)`,
     - $`\mathrm{floor}(0) \le \mathrm{trunc}(0) \le \mathrm{ceil}(0) \le \mathrm{floor}(0) + 1`$,
     - sign-preserving bounds ($`0 \le \mathrm{floor}(0) \le a`$ for $`a \ge 0`$;
       $`\mathrm{floor}(0) \le a - 1`$ for $`a \ge 1, b \ge 2`$; $`\mathrm{floor}(0) \le 0, \mathrm{ceil}(0) \le 1`$ for $`0 \le a \le b - 1`$;
       symmetric bounds for $`a \le 0`$).
   - On `.var a`: forward `kind(0) = kind(a + 1)` when defined (mirroring `bitMaskAtoms`).
   - On `ArithmeticRules.lean`: also add unsigned `ushr` (`>>>`, $`0 \le a < 2^{32}`$,
     $`2^{d'}r \le a \le 2^{d'}r + 2^{d'} - 1`$) inside the existing `ArithRule` table.
4. **Audited global contracts (`tools/contracts/globals.d.ts`, `bound-annotations.mts`):**
   Add bounded overloads on `Math.floor`, `Math.ceil`, and `Math.trunc`
   (checked under Node in `tests/native-contracts.mts`):
   - `@requires safeInteger(Math.floor(x))` / `@ensures safeInteger(result) && result === Math.floor(x)`
   - `@requires safeInteger(x)` / `@ensures safeInteger(result) && result === x`
   (and symmetrically for `Math.ceil` and `Math.trunc`).
5. **Loop-head proposals (`HeadInference.lean`):**
   - `joined` proposes both lower and upper entry bounds (`coeff l != 0`) and
     `0 <= x` filtered by `atEntry x` (`settleInferred` prunes any bound not
     inductive on back-edges).
   - `Ctx.pushed` records `-xs.length <= -args.length` for `xs.push(...)`.

### Concrete example run through the change

1. At `while (lo < hi)`: `HeadInference` proposes `int(lo)`, `int(hi)`,
   `0 <= lo`, `lo <= 2^32 - 1`, `hi <= len(xs)` (all inductive; non-inductive
   `lo <= 0` and `len(xs) <= hi` are pruned in one proposal round).
2. Inside `lo < hi`: `lo + hi <= 2^33 - 2 < 2^53 - 1`, so `%15 = lo + hi` gets
   `int(%15)` and `%15 = lo + hi`.
3. At `%17 = %15 / 2`: `divAtoms` emits `2*floor(%17) - %15 <= 0` and
   `%15 - 2*floor(%17) <= 1`. On the edge dropping `%15`, `eliminateLinear`
   projects `%15` out to `2*floor(%17) - lo - hi <= 0` and `lo + hi - 2*floor(%17) <= 1`.
4. At `%mid = Math.floor(%17)`: `@requires safeInteger(Math.floor(%17))` is
   entailed by `floor(%17)`'s presence, and `@ensures` emits `int(%mid)` and
   `%mid = floor(%17)`. Dropping `%17` yields `2*%mid <= lo + hi <= 2*%mid + 1`.
5. Integer GCD tightening in `Linear.prove` derives `lo <= %mid` (hence `0 <= %mid`)
   and `%mid <= hi - 1` (hence `%mid < len(xs)`). `xs[mid]` verifies at `number`;
   `lo = mid + 1` and `hi = mid` preserve every head invariant.
6. On `invalid-binary-search-inclusive-hi.ts` (`while (lo <= hi)`):
   `2*(mid - hi) <= 0` gives only `mid <= hi <= len(xs)`, NOT `mid < len(xs)`,
   so `xs[mid]` stays refused.

## What this duplicates

| Concern | Modeled here | Modeled elsewhere | Relationship |
| --- | --- | --- | --- |
| Numeric term projections | `Term.Kind.{floor, ceil, trunc}` | `Term.Kind.bitMask` (`IndexFacts.lean`) | Extends the same inductive and `Kind.isNum`/`envOnly` pipeline; zero new `IndexFact` constructors or solver passes. |
| IEEE-754 binary64 arithmetic proofs | `SafeIntegers.div_doubleIntOrder` | `SafeIntegers.{add,sub,mul}_safe` | Uses the same `Float.Model.UnpackedFloat` and `canonical` helpers. |
| Bounded `Math.*` contracts | `Math.{floor,ceil,trunc}` overloads in `globals.d.ts` | `Math.{min,max}` overloads in `globals.d.ts` | Reuses the exact same `@requires`/`@ensures` overload + Node test harness (`tests/native-contracts.mts`). |
| Bitwise shift rules | `ArithmeticRules.ushr` | `ArithmeticRules.shr`, `shl` | Entry in the same `ArithRule` table (`ArithmeticRules.rules`). |
