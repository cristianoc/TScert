# Audited Foreign Contracts (`tools/contracts/`)

This directory is the single source of truth for TScert's audited foreign-code
contracts: built-in prototypes, stated host/library types, generic symbol-keyed
views and iterators, standard and Node globals, Node built-in modules, static
verifier intrinsics, open-read allowlist keys, and host-family overlays and
guard tables.

Every `.d.ts` file here is:

- **Strictly typechecked by TypeScript** via
  [`tsconfig.json`](tsconfig.json) (`skipLibCheck: false`, `types: []`),
  running in `test-all.sh` (`make test-checks`) and CI.
- **Loaded by one unified loader**, [`tools/foreign-contracts.mts`](../foreign-contracts.mts),
  which validates every trust annotation through
  [`checkTrust` / `checkStatedTrust`](../builtin-trust.mts) and elaborates
  every `@requires` / `@ensures` clause through
  [`elaborateRequires`](../bound-annotations.mts).
- **Content-keyed in the stage store** (`inProcessCode` in
  [`pipeline/stage-execution.mts`](../../pipeline/stage-execution.mts)), so any
  edit to a contract `.d.ts` file invalidates cached parse stages.
- **Enforced under Node**:
  - [`tests/native-contracts.mts`](../../tests/native-contracts.mts) discovers
    every contract carrying `IndexFact` bounds across all registries and
    requires a live Node check exercising every bounded signature.
  - [`tests/builtin-trust.mts`](../../tests/builtin-trust.mts) checks every
    built-in marked as outside code against Node (or requires an explicit
    browser-only exemption).
  - [`tests/compiler-api.mts`](../../tests/compiler-api.mts) and
    [`tests/compiler-api-guards.mts`](../../tests/compiler-api-guards.mts)
    check the compiler-API host-family overlay (`typescript.d.ts`) and its
    generated audit lockfile (`typescript.audit.json`, `node dev/host-audit.mts lock --check`)
    against the installed `typescript` package under Node.
  - [`tests/contract-rows.mts`](../../tests/contract-rows.mts) keeps
    [`verify-source.mts --contracts`](../../pipeline/verify-source.mts) and the
    [Trust surface](../../docs/DESIGN.md#trust-surface) aligned.

## Contract Files

| File | Contents | Count | Consumed by |
| --- | --- | --- | --- |
| [`helpers.d.ts`](helpers.d.ts) | Internal foreign-contract type wrappers (`Sparse`, `Exact`, `FreshRegion`, `FreshObject`, `FreshBuffer`, `NonHost`, `NonHostObject`, `Callable`, `NativeIterator`, `NativeSetView`, `NativeMapView`, `SyncIterable`, `Guards`, `Asserts`, `Self`, `HostRequests`, `HostTables`, `Callbacks`) kept separate from user-facing [`tools/resolvable.d.ts`](../resolvable.d.ts). | — | All contract `.d.ts` files |
| [`types.d.ts`](types.d.ts) | Stated standard-library, Node, Intl, and DOM host types (`Uint8Array`, `Uint16Array`, `Int32Array`, `Float64Array`, `Buffer`, `ArrayBuffer`, `PrivateArrayBuffer`, `DataView`, `PrivateDataView`, `BigIntStats`, `Dirent`, `TextDecoder`, `URL`, `Hash`, `Intl.Segmenter`/`Segments`/`SegmentData`/`DateTimeFormat`, `TextMetrics`, `CanvasRenderingContext2D`, `OffscreenCanvas`, `Element`, `InlineStyle`, `HTMLElement`, `CSSStyleDeclaration`, `Document`, `Navigator`), 9 DOM/Canvas host getters & setters, and `@openRead` keys. | 23 types (29 definitions, 87 member trust rows, 9 host accessors) | [`tools/library-types.mts`](../library-types.mts), [`tools/intrinsics.mts`](../intrinsics.mts), [`tools/host-operations.mts`](../host-operations.mts) |
| [`primitives.d.ts`](primitives.d.ts) | Primitive wrapper prototype contracts: `String` (27), `Number` (6), `BigInt` (3), `Boolean` (2). | 38 | [`tools/array-prototype.mts`](../array-prototype.mts) |
| [`arrays.d.ts`](arrays.d.ts) | `Array.prototype` and `ReadonlyArray.prototype` contracts, `@nominal` `StringConvertible`, and the absent `[Symbol.toPrimitive]` and `[Symbol.isConcatSpreadable]` prototype hooks (`@absentHook`). | 30 + 2 hooks | [`tools/array-prototype.mts`](../array-prototype.mts) |
| [`collections.d.ts`](collections.d.ts) | Standard collection and prototype interface contracts (`Set` (11), `WeakMap` (5), `Map` (12), `ReadonlySet` (7), `ReadonlyMap` (8), `Date` (22), `Function.prototype.toString` (1)), plus `@symbolMark` `CollectionIterator` and generic `@typeModule` templates `NativeCollectionIterator<T>`, `NativeSetView<T>`, `NativeMapView<K, V>`, and `SyncIterable<T>`. | 66 + 4 templates | [`tools/array-prototype.mts`](../array-prototype.mts) |
| [`globals.d.ts`](globals.d.ts) | Standard ECMA-262 and DOM global contracts (`BigInt`, `Symbol`, `String`, `Number`, `Boolean`, `Math`, `Object`, `Array`, `RegExp`, `Error` hierarchy, `Reflect`, `Map`, `Set`, `WeakMap`, `Date`, `Promise`, `JSON` + `JsonValue`/`ParsedJson`, `ArrayBuffer`, `DataView`, TypedArrays, `Intl`, DOM constructors & globals, `parseInt`, `parseFloat`, `isFinite`, `atob`) and `@openRead` keys. | 118 | [`tools/library-globals.mts`](../library-globals.mts), [`tools/host-operations.mts`](../host-operations.mts) |
| [`node-globals.d.ts`](node-globals.d.ts) | `@types/node` global contracts (`process`, `Buffer`, `TextDecoder`, `URL`, `import.meta`, Node `console`, `clearTimeout`, `setTimeout`, `structuredClone`) and `@openRead` keys. | 38 | [`tools/library-globals.mts`](../library-globals.mts), [`tools/host-operations.mts`](../host-operations.mts) |
| [`node-modules.d.ts`](node-modules.d.ts) | Node built-in module contracts (`node:assert/strict`, `node:module`, `node:child_process`, `node:fs`, `node:crypto`, `node:path`, `node:os`, `node:util/types`, `node:url`). | 52 | [`tools/library-modules.mts`](../library-modules.mts) |
| [`intrinsics.d.ts`](intrinsics.d.ts) | Static/fixed-signature verifier intrinsics (`%AsyncComplete%`, `%ForIn%`, `%Iterate:ForIn%`, `%HasProperty%`, `%ByteLength%`, `%ByteSubarray%`, `%ByteFill%`, `%ByteCopyWithin%`, `%ByteCopy%`, `%TypeOf:*%`, `%PromiseAll%`, `%PromiseReject%`, `%NewPromise%`, `%NewDateTimeFormat%`, `%NewSegmenter%`, `%NewPrivateBuffer%`, `%NewPrivateDataView%`, `%SymbolFor%`, `%SymbolKeyFor%`, `%OrdinaryHasInstance%`, `%InstanceOf:*%`, `%OwnKeys%`, `%PrototypeIs:Object%`, `%OwnString%`, `%AssertionFailure%`, `%ThrowUninitialized%`, `%ImportMeta:*%`, `%ArrayLength%`, `%ArrayFilled%`, `%URL:href%`, `%PathToFileURL:href%`). | 38 | [`tools/intrinsics.mts`](../intrinsics.mts) |
| [`typescript.d.ts`](typescript.d.ts) | Human-authored host-family overlay for `typescript@7.0.2`, strictly typechecked against `typescript/unstable/{ast,sync}`: 8 `@hostEnum`s, 2 `@branded` strings, `@familyRoot`, 2 `@auditedShape`s, 10 `@corrections`, 2 `@omit`s, 11 node method footprints (`Effects<Callbacks | { onThrow: true }, …>`), 4 `@nodeListMembers`, 11 `Pick<…>` `@hostView`s, 8 `@statedGuard`s, 5 `@auditedSync` names, and `@openRead` / `@openReadReceiver` keys. | 1 host family overlay | [`tools/compiler-api.mts`](../compiler-api.mts), [`tools/host-operations.mts`](../host-operations.mts) |
| [`typescript.audit.json`](typescript.audit.json) | Machine-generated audit lockfile for `typescript@7.0.2` (`node dev/host-audit.mts lock --write`, checked by `--check`, summarized by `audit`): declaration inventory digest, executable guard-closure SHA-256s and import edges, 27 helpers, 337 guards, 3 excluded guards, and exact upstream `.d.ts` / JS snapshots for every item in `typescript.d.ts`. | 337 guards, 27 helpers, 26 closure files | [`tools/compiler-api.mts`](../compiler-api.mts) |
| [`tsconfig.json`](tsconfig.json) | Isolated strict TypeScript configuration checking every `*.d.ts` file here against [`../resolvable.d.ts`](../resolvable.d.ts) without merging ambient `declare module "node:*"` declarations into `@types/node`. | — | [`test-all.sh`](../../test-all.sh) |

## Built-In Exceptions

A small, fixed set of language- and calculus-internal models intentionally
remains in TypeScript code rather than static `.d.ts` files because their
signatures are tied directly to internal Lean calculus descriptors or
synthesized per checked source file from its AST. Every exception is listed
here with its exact location and reason:

1. **Resolution intrinsics (`%Await%`, `%AsyncReturn%`, `%PromiseResolve%`, and `%Stable%`)**
   in [`tools/intrinsics.mts`](../intrinsics.mts):
   their quantifiers carry Lean's internal `Resolvable` / `Awaitable`
   resolution descriptor slots (`resolutionSlots`, `resolvableSlots` in
   [`tools/type-term.mts`](../type-term.mts)), which are not ordinary
   TypeScript type parameters.
2. **Indexed element/view access and exact-write primitives (`%ElementAt%`, `%ByteAt%`, `%ByteSet%`)**
   in [`tools/intrinsics.mts`](../intrinsics.mts):
   their effects emit internal `IndexFact.bound` / `IndexFact.element` facts
   and `CallEffects.ElementKind` / `exactWritePre` payloads (`exactUint8`,
   `exactUint16`, `exactInt32`, `exactFloat64`) that lie outside the `@requires`
   / `@ensures` clause language.
3. **Parametric AST- and type-indexed intrinsic families** in
   [`tools/intrinsics.mts`](../intrinsics.mts):
   - `%Iterate%`, `%Iterate:*%`, and `%Spread:*%` (`iterationIntrinsic`):
     synthesizes signatures for arbitrary unions of iterable host kinds with
     distinct per-kind binder suffixes and fresh-iterator vs. fields-step
     effects.
   - `%RestFrom:k%` (`restFromIntrinsic`): indexed by the integer prefix arity
     `k` of an array destructuring pattern.
   - `%Freeze:[k₁,…,kₙ]%` (`freezeIntrinsic`): indexed by the literal field
     names of a fresh `Object.freeze({ … })` object literal.
   - `%Enum:E%` (`enumIntrinsic`): indexed by the enum's computed and
     runtime member names and values (`enumMembersTerm`).
   - `%Read:k%` (`openReadIntrinsic`): synthesized per audited open-read key
     loaded from `@openRead` / `@openReadReceiver` declarations in
     `tools/contracts/*.d.ts`.
4. **RegExp literal capture-shape and symbol-dispatch generators** in
   [`tools/regexp.mts`](../regexp.mts) and
   [`tools/regexp-shape.mts`](../regexp-shape.mts):
   `%RegExp:Σ%`, `%Dispatch:*%`, and the `RegExp` / `RegExpExecArray` /
   `RegExpMatchArray` definitions depend on each regex literal's parsed capture
   groups and the document's symbol-table indices.
5. **Per-file literal-separator `split` specialization and parser `@lowering` triggers**:
   - `nonEmptySplit` in [`tools/array-prototype.mts`](../array-prototype.mts):
     prepends a non-empty-tuple signature to `String.prototype.split`
     parameterized by the non-empty string literal separators appearing in the
     checked file (`splitSeparators`).
   - Syntactic `@lowering` rewrites in
     [`tools/declaration-globals.mts`](../declaration-globals.mts) and
     [`tools/fragment-parse.mts`](../fragment-parse.mts): each rewritten call
     (`Array.isArray`, `Object.freeze`, `Object.getPrototypeOf`,
     `Object.getOwnPropertyDescriptor`, `Reflect.apply`, `String.raw`,
     `new Array(n).fill(v)`, `new URL(…).href`, `pathToFileURL(…).href`,
     `new DataView(new ArrayBuffer(n))`, `assert(v, m)`,
     `typeof document`/`navigator`/`OffscreenCanvas`) declares its trigger
     explicitly via a `@lowering …` tag in `.d.ts`, while the AST rewrite
     itself remains in the parser.

## Authoring and Auditing

For any external host library (including `typescript` itself), use
[`dev/host-audit.mts`](../../dev/host-audit.mts) to scaffold a starter manual
overlay `.d.ts`, generate/check its `.audit.json` lockfile against the live
installed package, and print an audit summary:

```sh
# 1. Start a manual overlay for any installed npm package
node dev/host-audit.mts scaffold <pkg> --from <dir> --entry <subpath> --root <Node> --tag <field>:<number|string>:<Enum> --out <overlay.d.ts>
# 2. Edit the manual overlay (Pick<...> views, @omit, @corrections, footprints), then lock & audit
node dev/host-audit.mts lock <overlay.d.ts> --write
node dev/host-audit.mts audit <overlay.d.ts>
```

See [`docs/SOURCE-CONTRACTS.md`](../../docs/SOURCE-CONTRACTS.md#declarative-foreign-contracts)
for the complete specification of contract syntax, JSDoc tags, and review
obligations. After editing any file here, run:

```sh
(cd tools && npx tsc -p tsconfig.json && npx tsc -p contracts/tsconfig.json)
node dev/host-audit.mts lock --check
node tests/compiler-api.mts
node tests/compiler-api-guards.mts
node tests/builtin-trust.mts
node tests/native-contracts.mts
node tests/trusted-inputs.mts
node tests/contract-rows.mts
node tests/observed-stages.mts --reads
```
