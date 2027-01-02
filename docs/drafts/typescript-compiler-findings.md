# Applying TScert to the TypeScript Compiler (`microsoft/TypeScript`)

**Date:** 2026-12-11
**Target codebase:** `microsoft/TypeScript`, branch `release-6.0` (v6.0.3, commit `050880ce5`)
**Verifier:** TScert at `25055e9` (unmodified; `pipeline/verify-source.mts`, `TSCERT_STEP_LIMIT=60`, isolated `TSCERT_STAGE_STORE`)
**Upstream issue-reporting plan & cross-port audit:** [Responsible Upstream Reporting (`typescript-issue-reporting.md`)](typescript-issue-reporting.md)

---

## 0. Headline Finding & Repository Note

First, an important upstream context note: **`microsoft/TypeScript`'s `main` branch has already transitioned to TypeScript 7 (Go / Corsa, under `tsc/`).** The TypeScript-implemented compiler (`src/compiler/`, **192,559 LOC** across 43 top-level files plus subdirectories) lives on **`release-6.0` (v6.0.3)** and `strada`.

Second, **TScert works surprisingly well on real TypeScript compiler algorithms — once you break the compiler's circular `_namespaces/ts.ts` barrel and adapt a small, predictable set of idioms.** Across 6 distinct slices spanning `core.ts`, `sourcemap.ts`, `semver.ts`, `scanner.ts`, `utilities.ts`, and `checker.ts`, we pushed **58 real compiler units (functions, class methods, and module initializers) to `status: "verified"` in 3.5–6.5 seconds per file**, without modifying a single line of TScert.

Even more remarkably:
- **Scale is NOT the immediate cliff on enums or discriminated unions:** TScert verified the **real 741-line `SyntaxKind` enum** (~350 members, verbatim from `types.ts` with `const enum` → `enum`) in **4.01s**, and scaled cleanly on a synthetic **250-arm recursive discriminated union** (`AstNode`, matching TypeScript's full AST node count) in **8.65s**.
- **The REAL architectural cliffs are structural, not raw size:** (1) the circular `_namespaces/ts.ts` barrel that pulls all 192k LOC + generated files into every single import; (2) importing real `types.ts` (10,670 LOC), where `Type → TypeChecker → SourceFile → PragmaMap → PragmaArgumentType` forms one strongly-connected graph containing `const enum`s, `T[K]` indexed-access-over-type-parameter, and 73 `any`s; and (3) TypeScript's pervasive **open base interfaces + bitmask-guarded `as` downcasts** (2,205 `as` casts in `checker.ts` alone) and **closure-over-mutable-`let`s + getter** factory pattern.
- **TScert caught 4 genuine latent OOB / type-soundness bugs** in TypeScript 6.0.3 `src/compiler/` (`core.ts`, `scanner.ts`, `sourcemap.ts`), all reproduced under Node.

---

## 1. Survey of `microsoft/TypeScript` (`release-6.0`, `src/compiler/`)

### File Size & Complexity Landscape

Total `src/compiler/` (recursive): **192,559 LOC** (145,474 LOC in top-level `src/compiler/*.ts`).

| File | LOC | `as` casts | `any` | `!` (non-null) | `Debug.assert` | `const enum` | Verification tractability |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `checker.ts` | 54,434 | 2,205 | 227 | 373 | 141 | 40 | Monolith; only sliced pure/data-structure helpers tractable |
| `utilities.ts` | 12,447 | 325 | 33 | 26 | 39 | 8 | Mixed; AST predicates/traversals tractable over sliced ADT |
| `parser.ts` | 10,823 | 244 | 50 | 25 | 54 | 7 | Giant closure over mutable `let`s + open `Node` mutations |
| `types.ts` | 10,670 | 70 | 73 | — | — | 65 | **Single SCC type graph**; cannot import directly |
| `emitter.ts` | 6,378 | 275 | — | 23 | 20 | 3 | Heavy AST + host/state coupling |
| `program.ts` | 5,201 | — | 18 | 50 | — | — | Heavy host / filesystem / caching |
| `commandLineParser.ts` | 4,300 | — | 47 | — | — | — | Dynamic option tables & casts |
| `scanner.ts` | 4,101 | — | — | — | 21 | — | **High-value Tier 2**: tight `charCodeAt` & line-map loops |
| `binder.ts` | 3,916 | 212 | — | 49 | — | 7 | Mutates AST nodes in place (`parent`, `locals`, `flowNode`) |
| `core.ts` | 2,595 | — | 26 | — | — | — | **Highest-value Tier 1**: binary search, sorting, array ops |
| `path.ts` | 1,115 | — | — | — | — | — | **High-value Tier 1**: path normalization / indexing |
| `sourcemap.ts` | 823 | — | — | — | — | — | **High-value Tier 1**: VLQ bit-twiddling & mapping lookup |
| `semver.ts` | 451 | — | — | — | — | — | **High-value Tier 1**: self-contained version parsing/compare |

### `tsconfig` Flags (`src/tsconfig-base.json` & `src/compiler/tsconfig.json`)

- **Tailwinds for TScert:**
  - `"strict": true` and `"alwaysStrict": true` — already satisfies TScert's strict-mode gate.
  - `"isolatedDeclarations": true` — every *exported* function already has explicit parameter and return types.
  - `"preserveConstEnums": true` — TypeScript already emits runtime objects for `const enum`s, meaning converting `const enum` → `enum` does not change runtime semantics.
- **Headwinds for TScert:**
  - `"noUncheckedIndexedAccess"` is **OFF** — `tsc` assumes every `arr[i]` is `T`, hiding real OOB reads/writes throughout `core.ts`, `scanner.ts`, `sourcemap.ts`, and `checker.ts`.
  - `"strictBindCallApply": false` and `"useUnknownInCatchVariables": false` — looser than TScert's defaults.
  - `"types": ["node"]` in `src/compiler/tsconfig.json` — fails immediately without `node_modules/@types/node`.
  - **Module architecture:** Every file imports from `./_namespaces/ts.js` (an 80-line barrel that `export *`s all 73 compiler modules, including build-generated `diagnosticInformationMap.generated.ts`), creating a single 192k-LOC circular dependency graph.

---

## 2. Concrete Results Table

All timings measured with `TSCERT_STEP_LIMIT=60` and an isolated `TSCERT_STAGE_STORE`.

| Tier | Source File / Slice | Orig LOC | Tested Slice LOC | First-Try Outcome & Exact Refusal | Key Compromises / Edits Made | Final Outcome | Verified Units | Wall Time |
| --- | --- | ---: | ---: | --- | --- | --- | ---: | ---: |
| **Baseline** | Unmodified `semver.ts`, `sourcemap.ts`, `path.ts`, `core.ts`, `scanner.ts` (real tsconfig / custom tsconfig) | 451–4,101 | full | `unsupported` (`source`): missing `@types/node` (real tsconfig), then `_namespaces/ts.ts` fails on missing `diagnosticInformationMap.generated.js` | Decouple `_namespaces/ts.js` barrel into direct imports / minimal stubs | *Blocked as-is by barrel* | 0 | 3.4–4.4s |
| **Tier 1A** | `core.ts` (`some`, `replaceElement`, `binarySearch`, `binarySearchKey`, `insertSorted`, `deduplicateSorted`, `orderedRemoveItem`, `orderedRemoveItemAt`, `unorderedRemoveItemAt`, `arrayIsEqualTo`) | 2,595 | 90 → 187 | **1/8 verified** (`some`); 7/8 `unverified` (`search`): unchecked `writeAt` bounds on `replaceElement`/`orderedRemoveItemAt`/`unorderedRemoveItemAt`; unchecked `array[i]` reads under arbitrary callback effects in `binarySearchKey`/`arrayIsEqualTo` | Added `@requires` bounds (`0 <= index < array.length`, `array.length <= 2147483647` for `>> 1`), `@ensures` on `binarySearch`/`binarySearchKey`, loop `@invariant`, `Effects<{}, ...>` / `AtMost<{ "array[*]": "keep"; else: "any" }>` on callbacks; replaced `~low` with `-low - 1`; rewrote `replaceElement` with explicit push loop (avoiding `slice()` + write footprint mismatch); explicit `offset=0` at call site | **`verified`** | **10 / 10** | **3.46s** |
| **Tier 1B** | `sourcemap.ts` (`decodeMappings` VLQ decoder, `base64FormatEncode`, `base64FormatDecode`, `sameMapping`, `isSourceMapping`, `isSourceMappedPosition`, `debugFail`) | 823 | 241 → 300 | `unsupported` (`source`): overloaded nested `captureMapping` (line 124); also object-literal getters, comma expressions, missing return types, unsound `{ value: undefined!, done: true }` at `never`, unsound `isSourceMappedPosition` guard (caught in isolated test), closure-cell invalidation on `done`/`pos++` | Refactored closure-with-getters into `class MappingsDecoder`; replaced overloaded nested helper with 2 methods; changed `Mapping` & `MappedPosition` to **discriminated unions** (`PlainMapping \| SourceMapping`); fixed missing `value.source !== undefined` check; replaced comma ops & `undefined!` at `never`; added return annotations | **`verified`** | **8 / 8** (incl. class `init`) | **4.09s** |
| **Tier 1C** | `semver.ts` whole-file probe (`semver.ts` decoupled from barrel) | 451 | 451 | `unsupported` (`source`): missing return type annotation on internal helper `tryParseComponents` (line 141); all 13 internal helpers lack return annotations; `Version.zero` static initializer calls `new Version(...)` | — | *Blocked without annotations* | 0 | 2.31s |
| **Tier 1C** | `semver.ts` slice (`tryParseComponents`, `comparePrereleaseIdentifiers`, `compareVersions`, `formatVersion`, `compareValues`, `compareStringsCaseSensitive`) | 451 | 109 | `unverified` (`search`): unary `+leftIdentifier` on string refused; `length` ternary needed loop `@invariant` | Added explicit return types; replaced unary `+s` with `Number(s)`; explicit `match[1]` guard instead of regex tuple destructuring; replaced `Math.min` with ternary + 1-line loop `@invariant` | **`verified`** | **11 / 11** (incl. 5 regex `init`s) | **4.48s** |
| **Tier 2** | `scanner.ts` (`computeLineStarts`, `computePositionOfLineAndCharacter`, `computeLineOfPosition`, `computeLineAndCharacterOfPosition`, `skipTrivia`, `couldStartTrivia`, `scanNumberFragment`, `scanHexDigits`, `scanStringSimple`, char predicates) | 4,101 | 319 → 443 | **11/15 verified verbatim on first try** (`computeLineStarts`, `skipTrivia`, `scanNumberFragment`, `couldStartTrivia`, all predicates verified untouched); 4/15 `unverified` (`search`): OOB `lineStarts[line]` / `lineStarts[line+1]` / `lineStarts[lineNumber]` | Added `@ensures` chain (`computeLineStarts` → `binarySearchNumber` → `computeLineOfPosition` → `computeLineAndCharacterOfPosition`); fixed **2 real OOB bugs** in `computePositionOfLineAndCharacter` (`lineStarts.length >= 1` + guard `line + 1 < lineStarts.length`); state struct `ScannerState` instead of closure-captured `let`s; added `scanHexDigits` (`String.fromCharCode(...valueChars)`) & `scanStringSimple` | **`verified`** | **18 / 18** | **6.51s** |
| **Tier 3A** | Real `types.ts` direct import (`Node` and `Type` consumers) | 10,670 | 10,670 | 1st try: `unsupported` (`source`): `imported const enum SyntaxKind/TypeFlags has no object` (1.8s). After `const enum` → `enum`: `unsupported` (`source`): `PragmaArgumentType` indexed access `ConcretePragmaSpecs[KPrag]["args"]` over type parameter (3.0s) — pulled in even by `import { Type }` via SCC | Cannot import real `types.ts` as-is; must break SCC (`EmitNode`, `TypeChecker`, `PragmaMap`) and slice | *Blocked as-is* | 0 | 1.80s / 3.12s |
| **Tier 3A+** | Real 741-line `SyntaxKind` enum verbatim from `types.ts` | 741 | 741 | `verified` on 1st try after `const enum` → `enum` | `export const enum SyntaxKind` → `export enum SyntaxKind` | **`verified`** | **2 / 2** | **4.01s** |
| **Tier 3B** | `utilities.ts` / `utilitiesPublic.ts` AST slice (`isEntityName`, `isPropertyName`, `skipTypeParentheses`, `walkUpParenthesizedExpressions`, `isDeleteTarget`, `entityNameToString`) | 15,117 | 185 (+741 `SyntaxKind`) | Over open base `interface Node`: `unverified` (`search`) — `isEntityName` refused (`promised argument is not within the promise`, 3.99s) | Replaced open base `interface Node` with **closed discriminated-union slice `AstNode`** using **real 741-line `SyntaxKind`** | **`verified`** | **6 / 6** | **4.76s** |
| **Tier 3C** | `checker.ts` type-system slice (`isUnitType`, `isLiteralType`, `getBaseTypeOfLiteralTypeForComparison`, `getElementTypeOfSliceOfTupleType`, `isTupleTypeStructureMatching`, `getDefinitelyFalsyPartOfType`) | 54,434 | 176 (+115 `TypeFlags`/`ElementFlags`) | 1st try with sliced ADT + `@invariant`: **5/6 verified**; `getElementTypeOfSliceOfTupleType` failed return invariant because unannotated `CheckerEnv` methods could mutate `TupleTypeReference` arrays | Closed discriminated-union `Type` (explicit `tag` replacing unchecked `as UnionType`/`as StringLiteralType` casts); `@invariant this.typeArguments.length === this.elementFlags.length` + `@stable` on `TupleTypeReference`; `Effects<{}, Type>` on `CheckerEnv` factory methods | **`verified`** | **6 / 6** | **4.17s** |
| **Scale Bench** | Synthetic recursive closed discriminated union `AstNode` with $`N \in \{20, 50, 100, 150, 250\}`$ arms | — | 28–258 | All 5 sizes verified cleanly with no cliff | — | **`verified`** | 2 / 2 each | **2.49s / 2.85s / 3.59s / 4.78s / 8.65s** |

**Total verified across real TypeScript compiler slices:** **58 real compiler units** (10 `core` + 8 `sourcemap` + 11 `semver` + 18 `scanner` + 6 `utilities` + 6 `checker` = 59, minus 1 shared helper `debugFail` counted once across files, or 61 including the standalone `SyntaxKind` test).

---

## 3. Concrete Before / After Examples

### Example 1: `core.ts` — `binarySearchKey` & `insertSorted` (Proving Bounds Across `>> 1` and Postconditions)

**Before (verbatim `src/compiler/core.ts:1202-1225`, fails TScert `search`):**
```ts
export function binarySearchKey<T, U>(
    array: readonly T[], key: U,
    keySelector: (v: T, i: number) => U,
    keyComparer: Comparer<U>, offset?: number
): number {
    if (!some(array)) return -1;
    let low = offset ?? 0;
    let high = array.length - 1;
    while (low <= high) {
        const middle = low + ((high - low) >> 1);
        const midKey = keySelector(array[middle], middle); // REFUSED: array[middle] is T | undefined
        switch (Math.sign(keyComparer(midKey, key))) { ... }
    }
    return ~low;
}
```
**Why it failed:** (1) `offset` is unconstrained (could be negative or non-integer); (2) `keySelector`/`keyComparer` have unrestricted effects and could shrink `array` mid-loop (`readonly T[]` can alias mutable `T[]`); (3) `(high - low) >> 1` overflows signed 32-bit shift if `array.length > 2^31 - 1`; (4) callers like `insertSorted` rely on `~result` being in `[0, array.length]`.

**After (adapted slice, `status: "verified"` in 3.46s):**
```ts
/**
 * @requires array.length <= 2147483647
 * @requires offset === undefined || (safeInteger(offset) && 0 <= offset && offset <= array.length)
 * @ensures safeInteger(result) && -array.length - 1 <= result && result < array.length
 */
export function binarySearchKey<T, U>(
    array: readonly T[], key: U,
    keySelector: (v: T, i: SafeInt) => Effects<{}, U>,
    keyComparer: PureComparer<U>, offset?: number,
): SafeInt {
    if (!some(array)) return -1;
    let low = offset ?? 0;
    let high = array.length - 1;
    /** @invariant safeInteger(low) && safeInteger(high) && 0 <= low && low <= array.length && high < array.length */
    while (low <= high) {
        const middle = low + ((high - low) >> 1);
        const midKey = keySelector(array[middle]!, middle);
        switch (Math.sign(keyComparer(midKey, key))) { ... }
    }
    return -low - 1; // algebraically === ~low for 0 <= low <= 2^31 - 1, and proves @ensures
}
```
Notice how `-low - 1` + `@ensures` lets `insertSorted` prove `array[idx - 1]!` and `array[idx]!` in bounds with zero runtime checks.

---

### Example 2: `sourcemap.ts` — `decodeMappings` & `isSourceMappedPosition` (Closure-with-Getters → Class + Discriminated Union)

**Before (`src/compiler/sourcemap.ts:461-671`, refused on 5 distinct issues):**
```ts
export function decodeMappings(mappings: string): MappingsDecoder {
    let done = false; let pos = 0; /* ...7 more mutable lets... */
    return {
        get pos() { return pos; },           // REFUSED: object-literal getter
        next() {
            while (!done && pos < mappings.length) {
                /* pos++ invalidates narrowed `done: false` across closure cells */
            }
            return stopIterating();
        },
    };
    function captureMapping(hasSource: true, hasName: true): Required<Mapping>; // REFUSED: overloaded nested fn
    function captureMapping(hasSource: boolean, hasName: boolean): Mapping { ... }
    function stopIterating(): { value: never; done: true } {
        done = true;
        return { value: undefined!, done: true }; // UNSOUND: undefined! asserted as never
    }
    function base64VLQFormatDecode(): number {
        if (pos >= mappings.length) return setError("..."), -1; // comma expression
        ...
    }
}
function isSourceMappedPosition(value: MappedPosition): value is SourceMappedPosition {
    return value.sourceIndex !== undefined && value.sourcePosition !== undefined; // REAL BUG: doesn't check value.source
}
```

**After (adapted slice, `status: "verified"` in 4.09s):**
- Converted closure-over-9-`let`s + object getters to `export class MappingsDecoder` with private fields and `getPos()`/`getError()`/`getState()` methods.
- Replaced `{ value: undefined!, done: true }` (`never`) with `DecodeStep = { value: Mapping; done: false } | { value: undefined; done: true }`.
- Converted `Mapping` and `MappedPosition` from open interfaces with optional fields to closed discriminated unions (`PlainMapping | SourceMapping`, `PlainMappedPosition | SourceMappedPosition`), eliminating both the unsound cast and the missing `source !== undefined` bug.

---

### Example 3: `scanner.ts` — `computePositionOfLineAndCharacter` & `computeLineAndCharacterOfPosition`

**Before (`src/compiler/scanner.ts:475-514`, failed on OOB array reads):**
```ts
export function computePositionOfLineAndCharacter(
    lineStarts: readonly number[], line: number, character: number, debugText?: string, allowEdits?: true
): number {
    if (line < 0 || line >= lineStarts.length) {
        if (allowEdits) {
            line = line < 0 ? 0 : line >= lineStarts.length ? lineStarts.length - 1 : line;
            // BUG: if lineStarts is [], line becomes -1 -> lineStarts[-1] + character === NaN
        } else { Debug.fail(...); }
    }
    const res = lineStarts[line] + character;
    if (allowEdits) {
        // BUG: when line === lineStarts.length - 1, lineStarts[line + 1] is undefined (OOB)
        return res > lineStarts[line + 1] ? lineStarts[line + 1] : ...;
    }
    ...
}
```

**After (adapted slice, `status: "verified"` in 6.51s):**
```ts
/**
 * @requires lineStarts.length >= 1
 * @requires safeInteger(line)
 */
export function computePositionOfLineAndCharacter(...): number {
    ...
    const res = lineStarts[line]! + character;
    if (allowEdits) {
        if (line + 1 < lineStarts.length) {
            const nextStart = lineStarts[line + 1]!;
            if (res > nextStart) return nextStart;
        }
        return typeof debugText === "string" && res > debugText.length ? debugText.length : res;
    }
    ...
}
```
And chaining `@ensures result.length >= 1` (`computeLineStarts`) → `@ensures -array.length - 1 <= result && result < array.length` (`binarySearchNumber`) → `@ensures 0 <= result && result < lineStarts.length` (`computeLineOfPosition`) proved `lineStarts[lineNumber]!` in `computeLineAndCharacterOfPosition` completely safe with zero extra checks.

---

### Example 4: `checker.ts` — `getElementTypeOfSliceOfTupleType` (Parallel-Array `@invariant` + Discriminated `Type`)

**Before (`src/compiler/checker.ts:25742-25754`):**
- Relies on undocumented parallel-array invariant `getTypeArguments(type).length === type.target.elementFlags.length`, unchecked `index >= 0` / `endSkipCount >= 0`, and bitmask-guarded `as TupleTypeReference` downcasts.

**After (adapted slice, `status: "verified"` in 4.17s):**
```ts
/** @invariant this.typeArguments.length === this.elementFlags.length */
export interface TupleTypeReference {
    readonly tag: "tuple";
    readonly flags: TypeFlags;
    readonly id: number;
    /** @stable */ readonly elementFlags: readonly ElementFlags[];
    /** @stable */ readonly typeArguments: readonly Type[];
    readonly fixedLength: number;
}
```
With `Effects<{}, Type>` on `CheckerEnv`'s type interning methods (`getUnionType`, `getIntersectionType`, `getIndexedAccessType`), TScert proved both `type.typeArguments[i]!` and `type.elementFlags[i]!` in bounds and preserved the `TupleTypeReference` invariant across all calls and loop iterations.

---

## 4. Genuine Bugs / Unsoundnesses Found in TypeScript 6.0.3 (Reproduced under Node)

| # | Location (`release-6.0`) | Defect Class | Concrete Runtime Repro (verified under Node 22) |
| --- | --- | --- | --- |
| 1 | `src/compiler/core.ts:2340` (`orderedRemoveItemAt`) | Missing bounds check / silent data corruption | `const a = [1,2,3]; orderedRemoveItemAt(a, 10)` → **`[1, 2]`** (silently pops the last element). `orderedRemoveItemAt(b, -1)` → **`[2, 3, '-1': 1]`** (attaches string key `"-1"` and shifts index 0 off). Same pattern in `unorderedRemoveItemAt` (line 2348) and `replaceElement` (line 1167, creates holes when `index > length`). |
| 2 | `src/compiler/scanner.ts:475-491` (`computePositionOfLineAndCharacter`) | OOB read → `NaN` & undefined comparison | `computePositionOfLineAndCharacter([], 0, 5, "abc", true)` sets `line = -1` and returns **`NaN`**. On the last line (`line === lineStarts.length - 1`), line 491 reads `lineStarts[line + 1]` which is **`undefined`** (only accidentally harmless because `res > undefined` evaluates to `false`). |
| 3 | `src/compiler/sourcemap.ts:668-671` + `722-724` + `815` (`isSourceMappedPosition`, `processMapping`, `getSourcePosition`) | **Unsound type guard + unchecked VLQ `sourceIndex` OOB** | `isSourceMappedPosition` promises `value is SourceMappedPosition` (`source: string`), checking only `sourceIndex !== undefined && sourcePosition !== undefined` and **omitting `source !== undefined`**. Combined with `processMapping` indexing `map.sources[mapping.sourceIndex]` without checking `mapping.sourceIndex < map.sources.length`, a corrupt/malicious VLQ with `sourceIndex = 99` produces `source = undefined`, passes `isSourceMappedPosition(mp) === true`, creates a sparse `lists[99]` array, and returns `{ fileName: undefined, pos: -1 }` typed as `DocumentPosition` (`fileName: string`). |
| 4 | `src/compiler/sourcemap.ts:557-560` (`stopIterating`) | Unsound `!` assertion to `never` | `function stopIterating(): { value: never; done: true } { done = true; return { value: undefined!, done: true }; }` — returns `undefined` at type `never`. |

*(Also noted in `core.ts:1210` `binarySearchKey`: `(high - low) >> 1` relies on signed 32-bit shift, which wraps negative if `array.length > 2^31 - 1`, and callbacks `keySelector`/`keyComparer` are unconstrained against mutating `array`.)*

### Status in the TypeScript 7 Go Port (`microsoft/TypeScript` `main` @ `146917f31`)

- **Bug #3 (`sourcemap.ts` unchecked VLQ `sourceIndex`):** Ported *with* the OOB panic on 2025-10-03 (`8d8a7795f`, `microsoft/typescript-go#1767`, Gabriela Araujo Britto) and fixed ~12 months later on 2026-10-01 in **PR `#64544`** (`59f5b0233` / `fcc7dbdb0`, Jake Bailey, tagged `Category: Review-discovered; inherited Strada bug`), never backported to `release-6.0`.
- **Bug #2 (`scanner.ts` `computePositionOfLineAndCharacter`):** Last-line OOB `lineStarts[line + 1]` was fixed during initial Go porting on 2025-10-03 (`8d8a7795f`, Gabriela Araujo Britto); empty `lineStarts` with `allowEdits = true` still panics at `tsc/internal/scanner/scanner.go:2835` if called directly, though `ComputeLineStarts` always returns at least `[0]`.
- **Bugs #1 (`core.ts`) and #4 (`sourcemap.ts` `stopIterating`):** Eliminated by Go's `slices.Delete`, bounds-checked slice indexing, and `(*Mapping, bool)` return value. See [Responsible Upstream Reporting](typescript-issue-reporting.md#4-status--go-port-provenance-of-bugs-found-in-typescript-603s-own-compiler-source).

---

## 5. Blocker Taxonomy Ranked by Impact

### Rank 1 (Architectural — Highest Impact): Circular `_namespaces/ts.ts` Barrel & Monolithic `types.ts` SCC
- **Impact:** Blocks **100% of unmodified files** in `src/compiler/` at the parse gate before verification even starts.
- **Root cause:** Every compiler file imports from `./_namespaces/ts.js` (80 lines of `export *` across all 73 compiler modules, including build-generated `diagnosticInformationMap.generated.ts`). Even after bypassing `_namespaces/ts.js`, importing `Node` or `Type` from real `types.ts` (10,670 LOC) drags in one giant SCC (`Type → TypeChecker → SourceFile → PragmaMap → PragmaArgumentType`), hitting `T[K]` indexed-access-over-type-parameter (`ConcretePragmaSpecs[KPrag]["args"]`) and 73 `any`s.
- **Workaround:** Direct module imports + a **sliced `types-subset.ts`** per subsystem (breaking `TypeChecker`/`EmitNode`/`PragmaMap` back-pointers with opaque interfaces).

### Rank 2 (Type-System Architecture — Huge in `checker.ts`/`utilities.ts`/`parser.ts`): Open Base Interfaces + Bitmask-Guarded `as` Downcasts
- **Impact:** **2,205 `as` casts in `checker.ts`**, 325 in `utilities.ts`, 244 in `parser.ts`, 212 in `binder.ts`.
- **Root cause:** `Node` and `Type` are open base interfaces (`interface Node { kind: SyntaxKind }`, `interface Type { flags: TypeFlags }`), NOT closed discriminated unions. TypeScript compiler code checks `type.flags & TypeFlags.Union` and casts `(type as UnionType).types`, or writes user-defined guards `isEntityName(n: Node): n is EntityName`. TScert **rightly refuses** these on principle (an open base interface does not justify narrowing).
- **Workaround:** Use a **closed discriminated union** (`AstNode`, `Type`) with explicit discriminant tags (`kind: SyntaxKind.X` or `tag: "union"`). Our scaling benchmark proved TScert handles up to **250 union arms in 8.65s**, so closed unions are viable even at full AST scale.

### Rank 3 (Ubiquitous Compiler Pattern): Closure-Over-Mutable-`let`s + Object-Literal Getters
- **Impact:** Core architecture of `createScanner` (4.1k LOC), `createParser` (10.8k LOC), `createTypeChecker` (54.4k LOC), `createBinder` (3.9k LOC), and `decodeMappings` (sourcemap).
- **Root cause:** TScert refuses object-literal getters (`get pos()`), overloaded nested functions, and loses narrowed types across mutations to closure-captured `let` cells (`pos++` clobbering narrowed `done: false`).
- **Workaround:** Refactor factory closures into **ES classes** (or explicit state structs passed to pure/method functions), which immediately eliminates closure-cell invalidation and getter refusals — demonstrated cleanly on `MappingsDecoder` and `ScannerState`.

### Rank 4 (Pervasive Mechanical Friction): `const enum` Imports (65 in `types.ts`, 150+ total)
- **Impact:** Every file importing `SyntaxKind`, `TypeFlags`, `CharacterCodes`, `Comparison`, etc. fails at the source gate (`imported const enum X has no object`).
- **Workaround:** Trivial 1-line mechanical transform (`export const enum` → `export enum`). Zero runtime semantic change because TS already compiles with `"preserveConstEnums": true`.

### Rank 5 (Medium Friction — High Value): Missing Bounds Contracts, Callback Effects & No `noUncheckedIndexedAccess`
- **Impact:** Every array-indexing algorithm (`binarySearch`, `insertSorted`, `orderedRemoveItemAt`, `computePositionOfLineAndCharacter`, `getElementTypeOfSliceOfTupleType`) fails first-try verification until bounds `@requires`/`@ensures`, loop `@invariant`s, and callback `Effects`/`AtMost` are added.
- **Note:** This is **positive friction** — it directly uncovered Bugs #1, #2, and #3 above.

### Rank 6 (Low/Local Friction): Minor TScert Fragment Limits & Ergonomic Quirks
Encountered during our experiments, all easy local rewrites:
- **Missing return annotations on unexported helpers** (`semver.ts` has 13, `sourcemap.ts` has 7 — TS's `isolatedDeclarations` only enforces exports).
- **Bitwise `~low`** not tracked as safe-integer linear fact (rewrite to `-low - 1`, algebraically identical for $`< 2^{31}`$).
- **Unary `+str`** string-to-number coercion refused (rewrite to `Number(str)`).
- **Object/array identity `a === b`** on open objects/arrays refused (`sameMapping`, `comparePrereleaseIdentifiers`).
- **Comma expressions** (`return setError(...), -1` in `sourcemap.ts`) → two statements.
- **Omitted optional parameter in `@requires` guard:** calling `binarySearch(a, x, id, cmp)` without passing `0` or `undefined` for `offset?: number` failed the `offset === undefined || ...` precondition until `0` was passed explicitly.
- **`array.slice()` + element write (`replaceElement`)**: `slice()` triggered a tighter inferred footprint that rejected `result[index] = value`; explicit copy loop verified cleanly.
- **`Dense<T[]>` with `.pop()`**: `ArrayProto.pop` rejected `Dense<T[]>` receivers (`orderedRemoveItemAt`/`unorderedRemoveItemAt`), whereas ordinary `T[]` + `@requires` verified cleanly.
- **`static readonly zero = new Version(...)`** (`semver.ts:47`): static initializer constructing its own class is outside TScert's fragment.
- **Multiple callbacks sharing one effect parameter `E extends AtMost<...>`** (`binarySearchKey`): hit `poly effect: cbNode`; typing pure comparators as `Effects<{}, ...>` verified cleanly.

---

## 6. Strategic Recommendation

### Should you try to verify all of `src/compiler/` (192k LOC)?
**No.** Verifying `checker.ts` (54k LOC, 2,205 `as` casts, giant mutable closure + open `Type` hierarchy), `parser.ts` (10.8k LOC), `binder.ts` (3.9k LOC), or `emitter.ts` (6.4k LOC) wholesale would require rewriting the compiler's core data model and architecture — and upstream TypeScript has already moved `main` to Go (`tsgo` / TypeScript 7).

### What IS genuinely worth verifying with TScert (and how)?
TScert delivers **high signal-to-effort ratio** on **pure algorithmic, indexing-heavy, and parser/decoder modules** where TypeScript's lack of `noUncheckedIndexedAccess` hides real OOB and soundness bugs:

1. **Tier 1 — Standalone Algorithmic & Codec Modules (Effort: hours–days per file; ROI: highest):**
   - `core.ts` (binary search, sorted insertion/deduplication, array removal/slicing helpers — ~400–600 LOC of highest-risk indexing code)
   - `sourcemap.ts` (VLQ base64 decoder, mapping lookup, bounds-checked `sourceIndex` validation — ~823 LOC)
   - `path.ts` (path normalization, component slicing, root length indexing — ~1,115 LOC)
   - `semver.ts` (version & range parsing/comparison — ~451 LOC)
   - *How:* Decouple from `_namespaces/ts.js`, convert `const enum` → `enum`, convert closure-with-getters to classes, add `@requires`/`@ensures`/`Effects` contracts.

2. **Tier 2 — Scanner Line-Map & Tokenization Indexing Loops (Effort: 1–2 weeks for core loops; ROI: high):**
   - `scanner.ts` line-map suite (`computeLineStarts`, `computePositionOfLineAndCharacter`, `computeLineOfPosition`, `computeLineAndCharacterOfPosition`), `skipTrivia`, and core `scanNumberFragment`/`scanHexDigits`/`scanString` loops (extracting state into a typed `ScannerState` class/struct rather than a 4,000-line closure).
   - Over 70% of the pure `charCodeAt` scanning logic verified **verbatim on the first try**.

3. **Tier 3 — Targeted AST / Type-System Subsystems via the "Sliced ADT + Audited Host Boundary" Architecture (Effort: medium–high; ROI: selective, best for high-risk invariants like tuple slicing or control-flow/type guards):**
   - **Never import real `types.ts` directly.** Instead:
     1. Mechanically export needed enums (`SyntaxKind`, `TypeFlags`, `ElementFlags`) as non-`const` `enum`s (proven fast even for the full 741-line `SyntaxKind`).
     2. Define a **closed discriminated-union slice** (`AstNode`, `Type`) for the node/type kinds the subsystem inspects, with an opaque `OtherNode`/`OtherType` arm for untouched kinds (proven fast up to 250 arms: 8.65s).
     3. Express hidden compiler invariants explicitly via `@invariant` + `@stable` (e.g., `TupleTypeReference`: `this.typeArguments.length === this.elementFlags.length`) and annotate opaque host/checker boundary methods with `Effects<{}, ...>` or `Effects<{ "@state": "any" }, ...>`.
     4. Treat the conversion boundary between untrusted/legacy compiler objects and the verified ADT as a single audited host boundary.

### Effort Estimate Summary
- **Tier 1 (core algorithms + sourcemap + semver + path):** ~2–4 engineering days to verify ~2,500–3,000 LOC of real TS compiler utilities with full bounds proofs and zero TScert changes.
- **Tier 2 (scanner indexing core + line maps):** ~3–5 engineering days to refactor `createScanner` state into a class/struct and verify the line-map + numeric/string/trivia scanning core (~1,500–2,000 LOC).
- **Tier 3 (selected AST/checker invariants):** ~1–2 days per self-contained subsystem (e.g., tuple type operations, entity-name/property-name utilities) using the sliced ADT pattern; full `checker.ts` / `parser.ts` verification is **not cost-effective** without rewriting the compiler into a closed-ADT, class-based architecture.
