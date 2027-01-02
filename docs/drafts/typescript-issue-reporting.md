# Responsible Upstream Reporting of TypeScript Compiler Issues Found via TScert

**Date:** 2026-12-11
**Compilers & runtime tested:**
- **TypeScript JS (Strada):** `6.0.3` (`release-6.0`, commit `050880ce5`)
- **TypeScript 7 (npm release):** `7.0.2`
- **TypeScript 7 Go (`tsgo`, `main`):** `7.2.0-dev` (`146917f31`)
- **Node.js:** `v26.13.0`
- **Max-strict check flags:** `--strict --noUncheckedIndexedAccess --exactOptionalPropertyTypes --noImplicitOverride --target es2022 --module esnext --moduleResolution bundler --noEmit`

**Companion study:** [Applying TScert to the TypeScript Compiler (`typescript-compiler-findings.md`)](typescript-compiler-findings.md)

---

## 1. Upstream Reporting Checklist & Policy

Tick each box and fill in the `microsoft/TypeScript#...` link as issues are filed (one or two at a time, never in bulk):

### Wave 1 — Report first (TS 7 Go regression)
- [x] **A1 — `for-of` over union iterables misses `TS2763`, `TS2489`, and `TS2490` in TypeScript 7** *(Strada 6.0.3 rejects all three; TS 7.0.2 & `tsgo 7.2.0-dev` accept all three)* — Issue: [microsoft/TypeScript#65915](https://github.com/microsoft/TypeScript/issues/65915)

### Wave 2 — Curated unreported CFA / checker bugs (both Strada 6.0.3 & TS 7 Go)
- [ ] **A3 — CFA drops `finally` assignments along `break` and `continue` edges** — Issue: *(pending)*
- [ ] **A2 — Out-of-bounds `TypedArray` write narrows element, violating `--noUncheckedIndexedAccess`** — Issue: *(pending)*
- [ ] **A8 — Type predicate on a defaulted parameter narrows caller's `undefined`** — Issue: *(pending)*
- [ ] **A6 — Destructuring assignment default evaluates against pre-assignment narrowing** — Issue: *(pending)*
- [ ] **A7 — `asserts` call overrides direct syntactic mutation in a later argument** — Issue: *(pending)*

### Wave 3 — Optional / secondary edge cases (file only if warranted)
- [ ] **A14 (inherited statics) — `{ ...Derived }` and rest destructuring copy inherited superclass statics** — Issue: *(pending)*
- [ ] **A9 — `enum` `"__proto__"` setter, computed `NaN` reverse-mapping overwrite, forward IIFE** — Issue: *(pending)*
- [ ] **A10 — `lib.es2019.array.d.ts`: `FlatArray<object, 1>` and generic `flatMap<U>`** — Issue: *(pending)*
- [ ] **AST `.d.ts` — `typescript/unstable/ast` mismatches (`isTypeNode`, `isImportDeclaration`, `NodeList.hasTrailingComma`, required fields `undefined`)** — Issue: *(pending)*

---

### Responsible Reporting Policy

TScert's negative test suite (`2,032` cases in [`pipeline/cases.mts`](../../pipeline/cases.mts)) and our verification study of `microsoft/TypeScript` `release-6.0` surface hundreds of programs where TypeScript accepts unsafe code. Almost all of them are **known, deliberate TypeScript design trade-offs** (structural typing, mutable covariance, optimistic narrowing across calls, `noUncheckedIndexedAccess: false`, `Promise<Promise<T>>`) and **must not** be filed as upstream bugs.

Per `microsoft/TypeScript`'s `CONTRIBUTING.md` and `microsoft/TypeScript-skills` (`typescript-report-issue`, Skill Version 1.0):
- **Tracker:** File only on `https://github.com/microsoft/TypeScript/issues` (`microsoft/typescript-go` is archived; the Go port / TypeScript 7 is now `microsoft/TypeScript`'s `main` branch under `tsc/internal/`).
- **No bulk / at-scale filing:** Report only a small, curated set of unambiguous, novel defects that reproduce on `main` (`tsgo 7.2.0-dev`), each backed by a minimal self-contained single-file repro, a verified Node runtime failure, and a duplicate search.
- **Template & content hygiene:** Human-filed reports use `.github/ISSUE_TEMPLATE/bug_report.yml`; AI-assisted reports use `.github/ISSUE_TEMPLATE/agent.yml` (`Skill Version 1.0`), stating clearly that the repro came from static verification / test comparison, and **omitting internal root-cause speculation and proposed fixes** (which `typescript-report-issue` reserves for PRs). Do **not** open unsolicited PRs unless an issue is accepted and assigned a milestone.

### Do NOT File

- **Already tracked upstream:** **A4** (`#47027`), **A5** (`#47350`), **A11** (`#60941`), **A16** (`#29052`, `#60838`), **A14 non-enumerables** (`#9726`).
- **Closed as Won't Fix / Working as Intended:** **A12** (`#18879`), **A13** (`#17360`, `#39064`), **A16 `documentElement`** (`#50078`), **A15** (variadic rest assignability, borderline design).
- **TS 6.0.3 compiler-source bugs (#1–#4 in §4):** Already fixed in Go `main` (`source_mapper.go` by Jake Bailey in PR `#64544`, `scanner.go` by Gabriela Araujo Britto in `typescript-go#1767`) or internal-helper preconditions without a user-facing repro.
- **All 1,483 Tier B cases (§5):** Deliberate TypeScript design trade-offs or TScert-only annotations.

---

## 2. Ready-to-File Issue Drafts (Wave 1 & Wave 2)

### Wave 1: `A1` — Ready-to-Submit Issue Body (`microsoft/TypeScript`, Skill Version 1.0)

**Title:** `for-of over union iterables misses TS2763, TS2489, and TS2490 in TypeScript 7`

````markdown
## TypeScript Version

The tested TypeScript version is **7.0.2** and **7.2.0-dev** (`main` @ `146917f31`).

(Regression from TypeScript **6.0.3**, which reports all three errors.)

## User Goal

A static verification test suite comparison between TypeScript 6.0.3 and TypeScript 7 surfaced a regression where invalid union iterables accepted by TypeScript 7 crash at runtime, and the user asked to report this regression.

## Setup and Action

Type-check the following single file with `--strict --target es2022 --noEmit`:

```ts
class ValidIter {
  next(): IteratorResult<number, undefined> {
    return { done: true, value: undefined };
  }
  [Symbol.iterator](): ValidIter {
    return this;
  }
}

class NeedsArgIter {
  next(start: number): IteratorResult<number, undefined> {
    return { done: false, value: start };
  }
  [Symbol.iterator](): NeedsArgIter {
    return this;
  }
}

class OptionalNextIter {
  next?(): IteratorResult<number, undefined>;
  return(): IteratorResult<number, undefined> {
    return { done: true, value: undefined };
  }
  [Symbol.iterator](): OptionalNextIter {
    return this;
  }
}

class NonObjectResultIter {
  next(): number {
    return 1;
  }
  [Symbol.iterator](): NonObjectResultIter {
    return this;
  }
}

function caseArity(it: ValidIter | NeedsArgIter): number {
  for (const v of it) return v;
  return 0;
}

function caseOptionalNext(it: ValidIter | OptionalNextIter): number {
  for (const v of it) return v;
  return 0;
}

function caseNonObjectResult(it: ValidIter | NonObjectResultIter): number {
  for (const v of it) return v;
  return 0;
}
```

## Expected and Actual Behavior

**What actually happened**:

TypeScript 7.0.2 and `tsgo` 7.2.0-dev (`146917f31`) report **no errors**.

At runtime under Node, calling the functions with the invalid union member fails:
- `caseArity(new NeedsArgIter())` returns `undefined` at type `number` (subsequent `.toFixed(1)` throws `TypeError`).
- `caseOptionalNext(new OptionalNextIter())` throws `TypeError: undefined is not a function`.
- `caseNonObjectResult(new NonObjectResultIter())` throws `TypeError: Iterator result 1 is not an object`.

**What I expected**:

The same three diagnostics TypeScript 6.0.3 reports:
- `TS2763` on `caseArity`: `Cannot iterate value because the 'next' method of its iterator expects type 'number', but for-of will always send 'undefined'.`
- `TS2489` on `caseOptionalNext`: `An iterator must have a 'next()' method.`
- `TS2490` on `caseNonObjectResult`: `The type returned by the 'next()' method of an iterator must have a 'value' property.`

(Note: each invalid iterable class alone is rejected by TypeScript 7; the diagnostics are only lost when unioned with a valid iterable.)

## Agent Info

Antigravity + Skill Version 1.0
````

*(Internal reference note — omit from the upstream issue body per `typescript-report-issue`: in `tsc/internal/checker/checker.go`, `getIterationTypesOfIterableWorker` at lines 6511–6527 loops over union constituents passing `errorNode = nil`, suppressing `TS2489`/`TS2490`, and `combineIterationTypes` at lines 6644–6650 unions contravariant `nextType` instead of intersecting it, suppressing `TS2763`.)*

### Wave 2 Candidates (Both Strada `6.0.3` and TS 7 `7.0.2` / `7.2.0-dev`)

1. **`A3` — CFA drops `finally` assignments along `break` and `continue` edges** (`tsc/internal/binder/binder.go:2050-2088` redirects `currentReturnTarget` and `currentExceptionTarget` through `finally`, omitting `break`/`continue`):
   ```ts
   function breakThroughFinally(n: number): "a" {
     let x: "a" | "b" = "a";
     for (let i = 0; i < n; i++) {
       try { break; } finally { x = "b"; }
     }
     const y: "a" = x; // accepted; returns "b" at runtime
     return y;
   }
   ```
   *(Identical bug with `continue` inside `try` before `finally { x = "b"; }`.)*

2. **`A2` — OOB `TypedArray` write narrows element, violating `--noUncheckedIndexedAccess`** (under ECMA-262 `IntegerIndexedElementSet`, out-of-bounds writes are silent no-ops and reads return `undefined`):
   ```ts
   function writePastEnd(): number {
     const a = new Int32Array(0);
     a[0] = 1;
     return a[0]; // narrowed to number under --noUncheckedIndexedAccess; runtime undefined
   }
   writePastEnd().toFixed(1); // TypeError
   ```

3. **`A8` — Type predicate on a defaulted parameter narrows caller's `undefined`**:
   ```ts
   function isStr(x: unknown = "fallback"): x is string {
     return typeof x === "string";
   }
   function unwrap(v: unknown): string {
     return isStr(v) ? v : ""; // narrows v = undefined to string
   }
   unwrap(undefined).toUpperCase(); // TypeError
   ```

4. **`A6` — Destructuring assignment default evaluates against pre-assignment flow state** (`tsc/internal/binder/binder.go:1852-1884` binds the whole LHS before emitting `FlowFlagsAssignment` for earlier targets):
   ```ts
   type Key = { kind: "name"; text: string } | { kind: "num"; value: number };
   type Box = { key: Key };
   function keyText(first: Box, other: Box): string {
     let target = first;
     let out = "";
     if (target.key.kind === "name") {
       [target, out = target.key.text] = [other, undefined];
     }
     return out;
   }
   keyText({ key: { kind: "name", text: "ok" } }, { key: { kind: "num", value: 1 } }).toUpperCase(); // TypeError
   ```

5. **`A7` — `asserts` call overrides direct syntactic mutation in a later argument** (`FlowFlagsCall` is emitted after all argument expressions):
   ```ts
   function assertStr(a: string | number, _b: unknown): asserts a is string {
     if (typeof a !== "string") throw new Error("not string");
   }
   function run(x: { v: string | number }): string {
     assertStr(x.v, (x.v = 42));
     return x.v; // narrowed to string despite x.v = 42
   }
   run({ v: "hello" }).toUpperCase(); // TypeError
   ```

---

## 3. Full Audit of TScert's 2,032 Negative Cases

### Corpus-Wide Scan Totals

| Scope | Total negative cases | Strada 6.0.3 accepts | TS 7.0.2 accepts | `tsgo` `7.2.0-dev` accepts | Strada vs. Go disagreements |
|---|---:|---:|---:|---:|---:|
| Default (`examples/`, `--strict`) | 1,648 | 1,261 | 1,265 | 1,265 | **4** (`invalid-bind-union-host-*`) |
| Default (`examples/`, max-strict) | 1,648 | 1,185 | 1,189 | 1,189 | **4** (`invalid-bind-union-host-*`) |
| Project-scoped (26 fixture projects) | 384 | 326 | 326 | 326 | **0** |
| **Total** | **2,032** | — | — | — | **4** |

### Tier A — All 16 Distinct Genuine TypeScript Bugs

| ID | Bug / Root Cause | TScert Case(s) | Strada 6.0.3 | TS 7.0.2 & `tsgo` 7.2-dev | Node v26.13.0 Runtime | Upstream Status | Wave |
|---|---|---|---|---|---|---|---|
| **A1** | **TS 7 Go regression:** Union iterable loop passes `errorNode = nil` (swallowing `TS2489`/`TS2490`) and unions contravariant `nextType` (missing `TS2763`) | `invalid-bind-union-host-{arity,optional,non-object,overload}` | **REJECT** | **ACCEPT** | `TypeError` / `undefined` as `number` | **Filed:** [microsoft/TypeScript#65915](https://github.com/microsoft/TypeScript/issues/65915) | **Wave 1** |
| **A2** | **CFA:** Out-of-bounds `TypedArray` write (`a[0] = 1`) narrows `a[0]` to `number`, violating `--noUncheckedIndexedAccess` | `invalid-typed-array-write-past-end` | ACCEPT | ACCEPT | `undefined` as `number` (`TypeError`) | Apparently unreported | **Wave 2** |
| **A3** | **CFA:** `bindTryStatement` omits `break`/`continue` from `finally` flow redirection, dropping `finally` writes | `invalid-try-finally-{jump,continue}` | ACCEPT | ACCEPT | Returns `"b"` typed as `"a"` | Apparently unreported (`#63583` was `switch`/`return`) | **Wave 2** |
| **A4** | **Checker:** `++`/`--` and compound assignments (`+=`, `-=`, …) skip assignability back to literal/union target types | `invalid-compound-contract`, `invalid-update-closed-expression`, `invalid-annotated-pattern-let-written` | ACCEPT | ACCEPT | `2` as `1`; `"ax"` as `"a"` | **Open:** `#47027` | Do not file |
| **A5** | **Checker/Emit:** Uninitialized optional class field emits own `undefined` under ES2022 class fields, violating `--exactOptionalPropertyTypes` | `invalid-class-optional-field` | ACCEPT | ACCEPT | `TypeError` on `o.alias.toUpperCase()` | **Open (related):** `#47350` | Do not file |
| **A6** | **CFA:** Destructuring assignment `[target, out = target.key.text] = [other, undefined]` evaluates later default against pre-assignment flow state | `invalid-slot-path-pattern` | ACCEPT | ACCEPT | `undefined` as `string` (`TypeError`) | Apparently unreported | **Wave 2** |
| **A7** | **CFA:** Direct mutation of narrowed property in later argument of `asserts` call (`assertStr(x.v, (x.v = 42))`) is overwritten by `FlowFlagsCall` | `invalid-guard-field-assertion-{later-write,reread}` | ACCEPT | ACCEPT | `42` as `string` (`TypeError`) | Apparently unreported | **Wave 2** |
| **A8** | **Checker:** Type predicate on defaulted parameter (`(x: unknown = "fallback"): x is string`) narrows caller's `undefined` | `invalid-type-guard-default` | ACCEPT | ACCEPT | `undefined` as `string` (`TypeError`) | Apparently unreported | **Wave 2** |
| **A9** | **Enum emit/checker:** `enum P { "__proto__" = 1 }` triggers `__proto__` setter; computed `NaN` reverse mapping overwrites `enum Q { NaN = 1 }`; annotated IIFE bypasses forward-ref check | `invalid-enum-{proto-member,computed-nan-name,computed-forward}` | ACCEPT | ACCEPT | `Object.prototype` at `1`; `"X"` at `1`; `undefined` at `number` | Apparently unreported (distinct from `#21959`/`#54981`) | Wave 3 |
| **A10** | **`lib.es2019.array.d.ts`:** `FlatArray<object, 1>` forgets arrays extend `object`; `flatMap<U>` flattens generic `U` when `U` is an array | `invalid-array-flat-objects`, `invalid-array-flat-map-value` | ACCEPT | ACCEPT | `1` (`number`) as `object` / `number[]` | Apparently unreported | Wave 3 |
| **A11** | **`lib.es5.d.ts`:** `String.prototype.split(RegExp)` returns `string[]` instead of `(string \| undefined)[]` for unmatched capture groups | `invalid-regexp-split-captures` | ACCEPT | ACCEPT | `TypeError` in `.map(p => p.toUpperCase())` | **Open:** `#60941` | Do not file |
| **A12** | **`lib.es5.d.ts`:** `JSON.stringify` returns `string` instead of `string \| undefined` | `invalid-json-stringify-undefined` | ACCEPT | ACCEPT | `TypeError` on `s.toUpperCase()` | **Closed (Won't Fix):** `#18879` | Do not file |
| **A13** | **CFA:** `x instanceof C` unconditionally narrows to `C` even when `static [Symbol.hasInstance](x: unknown): boolean` has no type predicate | `invalid-class-has-instance` | ACCEPT | ACCEPT | `undefined` as `number` (`TypeError`) | **Closed (related):** `#17360` / `#39064` | Do not file |
| **A14** | **Checker:** Object spread `{ ...x }` and rest `const { own, ...r } = x` include non-enumerable (`Array.length`, `Error.name`/`message`) and inherited superclass static properties (`{ ...Derived }`) | `invalid-array-spread-length`, `invalid-class-static-inherited-{copy,rest}`, `invalid-error-{name,subclass}-spread` | ACCEPT | ACCEPT | `undefined` for all (`TypeError`) | **Open (related):** `#9726`; inherited statics unreported | Wave 3 (inherited statics only) |
| **A15** | **Checker:** Under `--strictFunctionTypes`, `(s: string) => void` & `new (a: number, b: number) => C` are assignable to variadic `(...xs: T[]) => ...` (callable with 0 args) | `invalid-variadic-offer-parameter`, `invalid-constructor-rest-class` | ACCEPT | ACCEPT | `TypeError` on `name.toUpperCase()` | Design / borderline | Do not file |
| **A16** | **`lib.dom.d.ts`:** `document.documentElement` typed non-null `HTMLElement` (can be `null` or SVG `Element` lacking `.lang`); `getComputedStyle(el)` typed mutable `CSSStyleDeclaration` | `invalid-dom-document-element-lang`, `invalid-pretext-computed-style-write` | ACCEPT | ACCEPT | Browser DOM (`undefined` / `NoModificationAllowedError`) | **Open:** `#29052`, `#60838`; `#50078` WAI | Do not file |

#### Minimal Repros for Wave 3 Candidates (`A9`, `A10`, `A14`)

```ts
// A9: enum "__proto__", computed NaN reverse-mapping overwrite, and forward IIFE
enum P { "__proto__" = 1 }                               // P.__proto__ === Object.prototype (typed 1)
enum Q { NaN = 1, X = "x".charCodeAt(1) }                // Q.NaN === "X" (typed 1)
enum F { A = ((): number => F.B)(), B = 1 }              // F.A === undefined (typed number)

// A10: FlatArray<object, 1> and generic flatMap<U>
function flatObjects(values: object[]): object[] { return values.flat(); } // flatObjects([[1]])[0] === 1
function each<U>(xs: number[], g: (x: number) => U): U[] { return xs.flatMap(g); } // each([1], x => [x])[0] === 1

// A14 (inherited statics): JS CopyDataProperties copies only own enumerable properties
class Base { static inherited = 1; }
class Derived extends Base { static own = 2; }
const c: { inherited: number } = { ...Derived };         // c.inherited === undefined
const { own, ...r }: typeof Derived = Derived;           // r.inherited === undefined
```

#### Bonus: TypeScript 7.0.2 `typescript/unstable/ast` Declaration Mismatches

TScert's `pipeline/compiler-api-project` and `pipeline/exact-optional-project` also record concrete mismatches in TypeScript 7.0.2's unstable AST `.d.ts`:
- `ts.isTypeNode` (`invalid-compiler-api-type-node`) returns `true` for `ExpressionWithTypeArguments` (kind 234), which is not part of `TypeNode`.
- `ts.isImportDeclaration` / `ts.isTypeAliasDeclaration` (`invalid-compiler-api-js-import-guard`, `invalid-compiler-api-js-alias`) accept JSDoc `@import` (kind 346) and `@typedef` (kind 345).
- `NodeList.hasTrailingComma` (`invalid-compiler-api-node-list-trailing-comma`) is an own property with value `undefined`, violating `{ readonly hasTrailingComma?: boolean }` under `--exactOptionalPropertyTypes`.
- 10 required AST properties in `invalid-compiler-api-corrected-*` (including `SourceFile.parent`, `PropertySignature.initializer`, `DefaultClause.expression`, `TemplateLiteral.rawText`) are `undefined` at runtime.

---

## 4. Status & Go-Port Provenance of Bugs Found in TypeScript 6.0.3's Own Compiler Source

Our separate study applying TScert to `microsoft/TypeScript` `release-6.0` (`src/compiler/`, [typescript-compiler-findings.md](typescript-compiler-findings.md#4-genuine-bugs--unsoundnesses-found-in-typescript-603-reproduced-under-node)) found 4 latent OOB / soundness bugs in TypeScript's own source code. Checking `microsoft/TypeScript` `main` (`146917f31`) and its git history confirms **none of these 4 should be filed upstream against `main`**:

| # | TS 6.0.3 (`release-6.0`) Defect | Status in Go (`main` @ `146917f31`) | Exact Go History & Provenance | File upstream? |
|---|---|---|---|---|
| 1 | `src/compiler/core.ts:2340` (`orderedRemoveItemAt`, `unorderedRemoveItemAt`, `replaceElement`) silent OOB corruption / sparse arrays | **Not present** | Replaced by Go `slices.Delete` and bounds-checked `core.ReplaceElement` (`tsc/internal/core/core.go:363-367`) from day one. | **No** (internal helper preconditions; gone in Go) |
| 2 | `src/compiler/scanner.ts:475-491` (`computePositionOfLineAndCharacter`): (a) last-line OOB `lineStarts[line + 1]`, (b) empty `lineStarts` with `allowEdits = true` | **(a) Fixed; (b) Still panics if called with `[]`** | **(a)** Fixed at initial port time on **2025-10-03** (`8d8a7795f`, `microsoft/typescript-go#1767`, by Gabriela Araujo Britto `@gabritto`), adding `if line+1 < len(lineStarts)` because Go panics where JS evaluated `res > undefined` to `false`. **(b)** Carried over in `tsc/internal/scanner/scanner.go:2821-2835`, though `ComputeLineStarts` always returns at least `[0]`. | **No** ((a) fixed; (b) unreachable via `ComputeLineStarts`) |
| 3 | `src/compiler/sourcemap.ts:668-671, 722-724, 815` (`isSourceMappedPosition` omits `source !== undefined` + unchecked VLQ `sourceIndex` OOB) | **Fixed in Go** (`tsc/internal/sourcemap/source_mapper.go:124-126`) | Ported *with* the OOB panic bug on **2025-10-03** (`8d8a7795f`, `microsoft/typescript-go#1767`), where it lived for ~12 months until **2026-10-01** (**PR `#64544`**, `59f5b0233` / `fcc7dbdb0`, by Jake Bailey `@jakebailey` during review of strongly-typed file paths PR `#64159`, tagged `Category: Review-discovered; inherited Strada bug`). Never backported to `release-6.0`. | **No** (already fixed on `main`; 6.0 is maintenance-only) |
| 4 | `src/compiler/sourcemap.ts:557-560` (`stopIterating` returns `undefined!` at `never`) | **Not present** | Go `decoder.go:178-181` (`8d8a7795f`) returns `(*Mapping, bool)` (`nil, true`). | **No** (internal typing quirk; gone in Go) |

---

## 5. Tier B — Excluded Known / Intentional TypeScript Unsoundnesses & TScert-Only Checks

For completeness, here is how the remaining **1,157** default max-strict-accepted cases (out of `1,189` accepted by `tsgo`) and **326** project-scoped cases break down — none of these should be reported as TypeScript bugs:

| Family | Default max-strict count | Why excluded from upstream reporting |
|---|---:|---|
| **TScert-only type-level contracts, bounds & assertions** (`Effects`, `SafeInt`, `Dense`, `Fresh`, `@invariant`, `!`, `as`) | 410 | TypeScript erases TScert's type aliases and intentionally trusts `!` and `as`. |
| **Structural typing, open records, excess properties, host lookalikes, getters & coercion hooks** | 306 | Core TypeScript structural design (`toString`/`valueOf`/`toJSON`, open object widths, `Reflect.apply`/`Object.values` returning `any`). |
| **TScert fragment exclusions (`status: unsupported`)** | 149 | Valid JS/TS constructs intentionally outside TScert's fragment (accessors, `Proxy`, `eval`, local `class`, `Object.defineProperty`, etc.). |
| **Aliasing, callback, closure & call invalidation of CFA narrowing** (`#9998`) | 126 | Known deliberate TypeScript trade-off. |
| **Promises, thenables & `Promise<Promise<T>>`** (`#27711`, `#59111`, `#49946`, `#55408`) | 46 | Long-standing tracked TypeScript limitation around JS promise flattening. |
| **Array higher-order callback spine mutations** (`map`/`find`/`filter`/`reduce`/`splice`/`sort`) | 39 | Known trade-off: TypeScript does not model callback mutations shrinking an array mid-iteration. |
| **`Object.prototype` / inherited keys / `__proto__` / `Object.create` counterfeits** | 30 | Known TypeScript limitation on prototype-chain properties and dynamic dictionary keys. |
| **Covariant mutable arrays, objects, tuples & `Readonly<T>` → `T` assignability** | 20 | Intentional TypeScript unsoundness (`Object.freeze`, tuple `.splice()`, `string[]` → `(string \| number)[]`). |
| **Method bivariance, unbound methods & loose overload implementation checks** | 16 | Intentional TypeScript design (method syntax stays bivariant under `--strictFunctionTypes`). |
| **Initialization order, TDZ & captured unassigned `let`** | 11 | Known TypeScript limitation on closures reading `let`/`const` before initialization. |
| **Unchecked type predicate / assertion bodies & false-arm narrowing** | 4 | Intentional TypeScript design (user predicates are trusted unchecked). |
| **Project-scoped fixtures** (across 26 projects) | (326) | Host/Node prototype tampering, global lib augmentation, cross-module `Effects`, and unstable Compiler API `.d.ts` gaps (noted in §3 above). |
