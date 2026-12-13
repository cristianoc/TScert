# Named bounds for native contracts

## The existing mechanism this extends

[Prototype contracts](../SOURCE-CONTRACTS.md#prototype-contracts), library
globals (`tools/library-globals.mts`), and intrinsics (`tools/intrinsics.mts`)
supply reviewed signatures and effects. For `"a".indexOf("")`, the string
spec's `stated` signatures first require a positive needle length (`0 <
needle.length`). Zero fails that test. The general signature supplies a safe
integer between −1 and the receiver length, inclusive (`result <=
this.length`). The result is 0.

```
elaborateRequires(clauses, names, assumptions, checkSteps) returns IndexFacts or refuses
nativeBounds({receiver?, params?, result?, requires?, ensures?}) -> {pre, ensures}
footprintEffect(footprint, {..., ...nativeBounds(...)}) attaches the facts to a call
```

Give the annotation elaborator named bindings at the call slots (`this` at 0
when `receiver` is present, parameters at `1..`) and prepend `result` at 0
(shifting every call slot by 1) on return, with `checkSteps = false` so
mathematical native specifications (such as `codePointAt`'s surrogate-pair
bound and `slice`/`subarray`'s `end - start`) do not emit JavaScript
intermediate-expression safe-integer bounds. All pure linear, guarded, and
quantified native bounds across `array-prototype.mts`, `library-globals.mts`,
and `intrinsics.mts` go through `nativeBounds`; `%ByteSet%` reuses
`exactWritePre` directly. Only internal `IndexFact` constructors outside the
clause language (`pastSafe` on TypedArray constructors, `element` on `%ByteAt%`
and `%ElementAt%`, and `bound` on `%ElementAt%`) remain structured. Check the
emitted facts against live Node execution in `tests/trusted-inputs.mts`.

## What this duplicates

[Annotation clauses](../ANNOTATIONS.md#the-clause-language) own arithmetic,
guards, quantifiers, and path typing. Each library spec owns its declared
types, footprint, and audit. The test independently evaluates emitted facts on
concrete Node values; its observations catch specification bugs on sampled
calls and have no role in acceptance.
