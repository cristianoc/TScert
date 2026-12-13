# Declarative `.d.ts` foreign contracts with enforced Node-test coverage

## The existing mechanism this extends

Foreign contracts in TScert are currently split across three existing mechanisms:

1. **Audited library specifications** ([Prototype contracts](../SOURCE-CONTRACTS.md#prototype-contracts),
   [Library globals](../SOURCE-CONTRACTS.md#library-globals),
   [Library modules](../SOURCE-CONTRACTS.md#library-modules)):
   TypeScript data tables (`primitiveSpec` in `tools/array-prototype.mts`,
   `globalsSpec` in `tools/library-globals.mts`, `modulesSpec` in
   `tools/library-modules.mts`) hand-construct `TypeTerm` AST nodes, `CallEffect`
   option bags, `BuiltinTrust` records, and `nativeBounds` calls.
2. **TypeScript declaration and annotation readers** (`tools/type-term.mts`,
   `tools/bound-annotations.mts`, `tools/named-record.mts`):
   `signatures` and `typeTerm` already parse TypeScript declarations together
   with `Effects<P, T>`, `Fresh<T>`, `Dense<T>`, and `SafeInt`
   (`tools/resolvable.d.ts`); `requiresTags` / `ensuresTags` and `nativeBounds`
   already elaborate `@requires` and `@ensures` clauses; `withConditions`
   (`tools/type-graph.mts`) attaches them to a `CallEffect`; `checkTrust`
   (`tools/builtin-trust.mts`) validates the trust rows against the effects.
3. **Trust-surface enforcement** (`tests/builtin-trust.mts`,
   `pipeline/verify-source.mts --contracts=ts`):
   `tests/builtin-trust.mts` enumerates every built-in marked as outside code
   across all registries and fails if any lacks a Node witness or explicit
   browser-only exemption; `--contracts=ts` renders the external contracts a
   unit relied on as TypeScript declarations.

Existing flow for `String.prototype.slice` on `"abc".slice(1, 3)`:

```
tools/array-prototype.mts:
  primitiveSpec.string entry "slice" hand-builds:
    signature: "slice(start?: number, end?: number): string;"
    trust: withinB("ECMA-262 sec-string.prototype.slice", "top")
    stated: [
      nativeMethod({ receiver: atomOf("string"), params: [["start", atomOf("number")], ...],
                     result: atomOf("string"), footprint: emptyFootprint,
                     requires: ["safeInteger(start) && ..."], ensures: ["result.length === end - start"] }),
      { params: [optionalNumber, optionalNumber], result: atomOf("string") }
    ]
prototype() checks entry.signature against lib.es*.d.ts, checks checkTrust, builds StringProto.slice
tests/trusted-inputs.mts manually lists "slice" in a hand-maintained list of checked methods
verify-source.mts --contracts=ts prints `/* requires ... */` and omits `ensures`
```

Notice four weaknesses:
- Parameter names and types in `stated` are hand-assembled AST nodes separate
  from the TypeScript signature, so `tsc` never checks the contract itself and
  parameter order is not cross-checked against the declared overload.
- Adding a new bound contract does not fail any test if a Node check is omitted.
- `--contracts=ts` hides `@ensures` postconditions from an auditor.
- Adding foreign contracts for global namespaces or modules requires hand-coding
  internal `TypeTerm` objects in `tools/`.

### Proposed change

Read declarative `.d.ts` contract files (`tools/contracts/*.d.ts`, typechecked
by `tools/tsconfig.json` against `tools/resolvable.d.ts` and hashed into the
stage-store code identity by `pipeline/stage-execution.mts`) through one loader,
`tools/foreign-contracts.mts`:

```
tools/contracts/primitives.d.ts:
  interface String {
    /**
     * @spec ECMA-262 sec-string.prototype.slice
     * @reviewed slice(start?: number, end?: number): string;
     * @requires safeInteger(start) && safeInteger(end) && 0 <= start && start <= end && end <= this.length
     * @ensures result.length === end - start
     */
    slice(start: number, end: number): Effects<{}, string>;
    slice(start?: number, end?: number): string;
  }

tools/foreign-contracts.mts:
  parseForeignContracts(text, fileName)
    -> ts.createSourceFile
    -> for each interface / declare namespace / declare module member:
         signatures(scope, params, ret, decl)  // Effects, Fresh, Dense, SafeInt
         requiresTags / ensuresTags -> nativeBounds -> withConditions
         trust tags (@spec, @onThrow, @stores, @callsArgs, @passesOwnAllocations) -> checkTrust
    -> SpecEntry[] / GlobalEntry[] / ModuleEntry[]

tests/native-contracts.mts:
  enumerates EVERY contract carrying IndexFacts across primitiveSpec, arraySpec,
  interfaceSpec, globalsSpec, modulesSpec, and intrinsics; fails unless every
  one has a live Node check (exercising all bounded signatures) or an explicit
  notInNode exemption.

pipeline/verify-source.mts --contracts=ts:
  prints both `requires` and `ensures` facts on every external signature.
```

Running `"abc".slice(1, 3)` through the change:
1. `tools/tsconfig.json` typechecks `tools/contracts/primitives.d.ts` directly
   against `tools/resolvable.d.ts`.
2. `tools/array-prototype.mts` loads `primitiveSpec` from
   `tools/contracts/primitives.d.ts` via `loadPrimitiveContracts` (all 38
   entries of `String`, `Number`, `BigInt`, and `Boolean`, zero hand-built
   `primitiveSpec` entries left). `tools/library-globals.mts` loads `Number.*`
   from `tools/contracts/globals.d.ts` via `loadGlobalContracts`.
3. `tools/foreign-contracts.mts` parses both overloads of `slice` with
   `signatures()`, binds `this: string`, `start: number`, `end: number`,
   `result: string` straight from the TypeScript AST into `nativeBounds()`,
   attaches them via `withConditions()`, validates `@spec` / `@onThrow` via
   `checkTrust()`, and emits the exact same `SpecEntry` that `prototype()`
   checks verbatim against `lib.es*.d.ts`.
4. `tests/native-contracts.mts` automatically discovers `String.prototype.slice`
   (and every other `IndexFact`-bearing native contract across all registries)
   and verifies every emitted `pre`/`ensures` fact against Node.
5. `verify-source.mts --contracts=ts` prints both `requires` and `ensures`.

## What this duplicates

| Concern | Owned by | Why not duplicated / trade-off |
| --- | --- | --- |
| Type syntax (`Effects`, `Fresh`, `Dense`, `SafeInt`, unions, optionals, rest) | `tools/type-term.mts` (for source files via `tsgo`); `tools/foreign-contracts.mts` (for static `.d.ts` contract files via `typescript/unstable/ast/scanner`) | TypeScript 7 (`tsgo`) exposes no synchronous JS `createSourceFile` without spawning a child compiler process; using TypeScript 7's official `createScanner` keeps module load < 1 ms and avoids perturbing compiler-process telemetry (`tests/observed-stages.mts`), while `tsc -p tools/tsconfig.json` still checks every `tools/contracts/*.d.ts` file against `tools/resolvable.d.ts`. |
| Clause syntax (`@requires`, `@ensures`, linear/guard/forall) | `tools/bound-annotations.mts` + `tools/named-record.mts` (`nativeBounds`) | Called directly on parameter names/types read from the `.d.ts` file; zero clause duplication. |
| Trust validation (`onThrow`, `stores`, `callsArgs`, `passesOwnAllocations`, `spec`) | `tools/builtin-trust.mts` (`checkTrust`) | Called directly on every loaded entry. |
| Upstream `.d.ts` text verification | `prototype()` (`tools/array-prototype.mts`) & `selectGlobal`/`selectModule` (`tools/declaration-globals.mts`) | `foreign-contracts.mts` produces standard `SpecEntry` / `GlobalEntry` / `ModuleEntry` values consumed unchanged by existing loaders. |
| Stage-store code identity | `pipeline/stage-execution.mts` (`directoryIdentity`) | Extended to hash `tools/contracts/*.d.ts` alongside `tools/*.mts`; no parallel cache key. |
| Runtime fact evaluation | `tests/native-contracts.mts` (`holds`) | Independent concrete evaluator over Node values so the test does not assume the elaborator is bug-free; has no role in verification acceptance. |
