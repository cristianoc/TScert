# Named bounds for native methods

## The existing mechanism this extends

[Prototype contracts](../SOURCE-CONTRACTS.md#prototype-contracts) supply a
reviewed signature and effect. For `"a".indexOf("")`, the string spec's
`stated` signatures first require a positive needle length. Zero fails
that test. The general signature supplies a safe integer between −1 and
the receiver length, inclusive. The result is 0.

```
prototype.field(entry) reads entry.stated and its CallEffect
elaborateRequires(clauses, names, assumptions) returns IndexFacts or refuses
footprintEffect(footprint, {pre, ensures}) attaches the facts to a call
```

Give the annotation elaborator the receiver and named arguments at entry,
and prepend the result on return. For the same call, `0 < needle.length`
reads argument 1. The general bound `result <= this.length` reads result 0
and receiver 1 on return. Check these facts on actual Node results, including
`"a".lastIndexOf("")`, where 1 refutes a strict upper bound.

## What this duplicates

[Annotation clauses](../ANNOTATIONS.md#the-clause-language) own arithmetic
and path typing. The prototype spec owns the declared types, footprint and
audit. The test independently evaluates integer comparisons on concrete
values. Its observations cover sampled calls and have no role in acceptance.
