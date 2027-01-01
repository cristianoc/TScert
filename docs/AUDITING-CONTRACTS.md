# Auditing Foreign Contracts for TScert

When your TypeScript code calls a function whose implementation TScert cannot
see — an ambient `declare function`, a third-party npm package, or a native
binding — TScert must be conservative. Unless you supply an audited contract,
TScert assumes an external call can mutate any reachable object or array.

This guide walks you through auditing an outside function, stating its contract
in a `.d.ts` file, pinning it to the exact code you read, testing it under Node,
and adopting it explicitly in your project. You do not need to know TScert's
internals to follow it.

> **What TScert checks vs. what you vouch for.**
> TScert checks your contract's syntax, TypeScript types, internal consistency,
> pins (`@reviewed`, `@package`, `@pin`, manifest `sha256`), and every caller's
> `@requires` preconditions mechanically. TScert **does not** prove that the
> outside JavaScript satisfies the contract — that assumption rests on your
> audit, and `--contracts` always reports user-adopted contracts separately
> from TScert's own library contracts.

---

## 1. A worked example: `total`

Suppose your project calls a local or third-party helper `format(x: number): string`
inside a loop over an array `xs`:

```ts
declare function format(x: number): string;

export function total(xs: number[]): number {
  let n = 0;
  for (let i = 0; i < xs.length; i++) {
    format(xs[i]!);
    n += xs[i]!;
  }
  return n;
}
```

Without an audited contract for `format`, TScert refuses `total`: `format` is
outside code, so as far as TScert knows `format` might shrink `xs`, leaving
`xs[i]` out of bounds on the next line.

You can make `total` verify in five short steps:

### Step 1: Scaffold a contract file

```sh
npx tscert contracts scaffold \
  --source src/total.ts \
  --name format \
  --impl src/format.js \
  --out contracts/format.d.ts
```

For an npm package instead of an ambient declaration, use `--package`:

```sh
npx tscert contracts scaffold \
  --package my-formatter \
  --from . \
  --export format \
  --out contracts/my-formatter.d.ts
```

`scaffold` copies the exact declaration text into `@reviewed` and computes the
SHA-256 digest of `src/format.js` (`@pin`) or the installed package version
(`@package`).

### Step 2: Read the implementation and complete the audit

Open `src/format.js` (or the installed JS inside `node_modules/my-formatter/`)
and answer the audit questions in [Section 2](#2-what-to-read-and-what-to-ask).
Suppose `format` is:

```js
export function format(x) {
  return String(x);
}
```

It only reads its `number` argument, calls no callbacks, mutates nothing on
normal return or throw, and returns a `string`. Update `contracts/format.d.ts`:

```ts
/**
 * @origin ambient
 * @spec Converts a primitive number to its decimal string; mutates no heap state on return or throw.
 * @pin ../src/format.js sha256:<digest-from-scaffold>
 * @tests ./format.contract.test.mts
 * @reviewed declare function format(x: number): string;
 */
declare function format(x: number): Effects<{}, string>;
```

`Effects<{}, string>` states that `format` leaves all previously allocated
objects and arrays unchanged on normal return. Because the contract does not
set `@onThrow`, TScert verifies `onThrow` consistency: a pure `{}` contract
must also not mutate modeled state before throwing (or state `@onThrow`
explicitly if it can mutate before throwing).

### Step 3: Check the contract mechanically

```sh
npx tscert contracts check contracts/format.d.ts
```

This runs TScert's unified contract loader, trust-tag validator, user-scope
rules, pin checks, overlap checks, and strict TypeScript typechecking.

### Step 4: Write and run Node tests as audit evidence

Write a small test script using `@cristianoc/tscert/contract-test` (the same
fact and frame harness TScert uses for its own library contracts):

```ts
// contracts/format.contract.test.mts
import { checkContract } from "@cristianoc/tscert/contract-test";
import { format } from "../src/format.js";

checkContract(
  new URL("./format.d.ts", import.meta.url).pathname,
  { ambient: "format" },
  [[0], [-1], [42], [3.14], [Number.NaN]],
  ([x]) => format(x),
);
```

Run it with:

```sh
npx tscert contracts test contracts/format.d.ts
```

Passing tests check `@requires`, `@ensures`, and claimed array-frame
preservation on the samples you supply. They catch regressions and mistakes
early, though they are evidence for your audit rather than a proof for all
inputs.

### Step 5: Adopt the contract explicitly and verify

Create `tscert.contracts.json` next to your project's `tsconfig.json`:

```json
{
  "contracts": [
    "contracts/format.d.ts"
  ]
}
```

Or pass `--adopt contracts/format.d.ts` on the command line for a one-off run.
Now verify `src/total.ts` and inspect `--contracts`:

```sh
npx tscert src/total.ts --project . --contracts
```

`total` verifies, and the `--contracts` output explicitly attributes `format`
to **your project** (with its file, line, checked `@pin` / `@reviewed` pins,
`@spec` summary, and `@tests` path) separately from TScert's built-in library
contracts.

---

## 2. What to read and what to ask

Never write a contract from a `.d.ts` file or README alone. Read the actual
JavaScript implementation (and every helper it calls), or the specification of
the native binding. Answer every question below before writing `Effects<...>`,
`@requires`, or `@ensures`:

1. **Callbacks and implicit hooks.**
   Does the function invoke a passed callback, getter, `valueOf`, `toString`,
   `Symbol.toPrimitive`, `Symbol.iterator`, `then`, or `toJSON` on any input or
   nested property? If a parameter can be an object and the implementation
   coerces it (for example `"" + x` or `Number(x)`), JavaScript can execute
   arbitrary user code through `valueOf` / `toString`. Either restrict the
   parameter type in the contract to primitives (`number`, `string`, `boolean`),
   or declare the callback/mutation effect honestly.
2. **Aliasing and mutation of reachable state.**
   What if two arguments point to the same array or object? Does the function
   mutate any array's length, array elements, object fields, typed-array
   buffers, or module-level state reachable by callers?
   - `Effects<{}, R>` means **no** previously allocated object, array, or view
     is mutated.
   - `Effects<{ "xs[*]": "extend" }, R>` (or `"grow"`, `"any"`) documents
     specific mutations.
   - If the function mutates arbitrary state, do not give it a narrow `Effects`
     type.
3. **Normal returns AND thrown exceptions.**
   Trace every `throw` path, including throws from helpers. If a function
   mutates an array and then throws on a later element, its exceptional exit
   mutated the array! By default, `Effects<{}, R>` guarantees preservation on
   normal return only (`@onThrow top`); when throwing also respects the same
   frame, write `Effects<{ onThrow: true }, R>` together with
   `@onThrow footprint`.
4. **Retained arguments and returned aliases.**
   Does the function store a reference to an input array or object in a cache,
   closure, or global (`@stores`) where a later call could mutate it? Does it
   return one of its inputs directly, or a freshly allocated object/array
   (`Fresh<R>`)? Never mark a result `Fresh<R>` if it can alias any existing
   object or a cached value.
5. **Preconditions (`@requires`) and postconditions (`@ensures`).**
   If the implementation only behaves safely when a numeric bound or array
   length holds (for example `0 <= i && i < xs.length`), state `@requires` so
   TScert proves every caller establishes it before calling the function.
   Only state `@ensures` facts that hold on **every** normal return matching
   that overload's `@requires`.

---

## 3. Contract syntax and tags

User contracts use the exact same declarative `.d.ts` contract language as
TScert's own library specs (`tools/contracts/*.d.ts`). You can import helper
types from `@cristianoc/tscert/effects` (included automatically by
`tscert contracts check`) and `@cristianoc/tscert/contract-helpers`.

### Supported targets

- **Ambient declarations** (`declare function ...` / `declare const ...`):
  mark with `@origin ambient` and pin the exact declaration with `@reviewed`.
- **npm packages and local modules** (`declare module "pkg" { ... }`):
  pin the package version with `@package pkg@1.2.3` (for npm packages) and each
  overload's upstream declaration text with `@reviewed`.
- **Globals and global namespaces** (`declare namespace Foo { ... }`,
  `declare function ...`): specify `@origin library` or `@origin @types/...`
  and `@reviewed`.
- **Interfaces / prototypes and stated types**: `interface MyHost { ... }` with
  `@spec` and `@reviewed`.

### Metadata and pinning tags

| Tag | Required? | Meaning |
| --- | --- | --- |
| `@spec <text>` | Required | Short audit justification summarizing what you verified by reading the implementation. |
| `@reviewed <decl>` | Required on ambient, module, global, and interface entries | Exact declaration text (matching the project's `.ts` / `.d.ts`) that you audited. Repeatable for alternative pinned versions. |
| `@package <name>@<ver>` | Recommended for npm modules | Pins the installed package name and exact `package.json` version; verification fails if the installed version differs. |
| `@pin <rel-path> sha256:<hex>` | Recommended for local JS / native bindings | Pins a file's SHA-256 bytes relative to the contract `.d.ts`; verification fails if the file changes. |
| `@tests <rel-path>` | Optional | Records a Node test script for `tscert contracts test`. Surfaced neutrally in `--contracts` (not executed during verification). |
| `@override` | Only when intentionally replacing a TScert library contract | Without `@override`, overlapping an existing TScert contract is refused so you never shadow one by accident. |
| `@onThrow <top\|footprint>` | Optional | Documents exceptional-exit mutation (`top` by default; `footprint` when paired with `onThrow: true` in `Effects<...>`). |
| `@stores` / `@callsArgs` / `@passesOwnAllocations` | Optional | Trust disclosures checked for consistency with the declared `Effects` frame. |
| `@requires <clause>` | Optional | Precondition enforced by Lean at every caller. |
| `@ensures <clause>` | Optional | Postcondition assumed after normal return (supported on audited contracts, never on un-audited plain `.d.ts`). |

### What stays with TScert (Scope)

Language-level contracts that alter AST lowering or define built-in calculus
primitives cannot be written or overridden by user contracts. TScert refuses
user contracts containing `@lowering`, `@intrinsic`, `interface Intrinsics`,
`@absentHook`, `@symbolMark`, `@openRead`, `@openReadReceiver`, `@view`,
`@hostTag`, or `@prototype`, and refuses `@override` on any built-in contract
carrying `@lowering`.

---

## 4. Explicit adoption and sharing contracts safely

TScert **never** auto-loads contracts from `node_modules/`. Installing a
dependency that ships a `.d.ts` contract or its own `tscert.contracts.json`
does not adopt a single assumption.

To adopt contracts in your project, either:

1. List them in `tscert.contracts.json` next to your `tsconfig.json`:

   ```json
   {
     "contracts": [
       "contracts/format.d.ts",
       {
         "path": "node_modules/some-contracts-pkg/contracts/foo.d.ts",
         "sha256": "<64-hex-sha256-of-that-file>"
       }
     ]
   }
   ```

   When an entry points into `node_modules/` (or outside your project root),
   TScert **requires** an explicit `sha256` digest in `tscert.contracts.json`
   so a silent dependency update cannot change what your project assumes.

2. Or pass `--adopt <file.d.ts>` on the CLI (repeatable).

Editing an adopted contract file, `tscert.contracts.json`, or any `@pin` target
automatically invalidates TScert's cached parse stages.

---

## 5. When to re-audit

Every pin fails closed with a located diagnostic telling you what changed:

- **Declaration changed** (`@reviewed` mismatch): the source or package `.d.ts`
  signature changed. Re-read the implementation, update `@reviewed` and the
  contract signature, and re-run `tscert contracts check` and `test`.
- **Package upgraded** (`@package` mismatch): `package.json` has a new version.
  Diff the package implementation between the old and new versions, verify your
  audit still holds, then update with `tscert contracts pin --write`.
- **Local JS changed** (`@pin` mismatch): a pinned implementation file changed
  bytes. Review the diff, verify the contract still holds, then update with
  `tscert contracts pin --write`.
- **Shared contract changed** (manifest `sha256` mismatch): a shared contract
  file changed. Review its diff before updating its `sha256` in
  `tscert.contracts.json`.

You can check all pins in CI with:

```sh
npx tscert contracts check --project .
npx tscert contracts pin --check --project .
```

---

## 6. CLI reference

```sh
# Scaffold a starter contract from ambient declarations, an npm package, or a host family
npx tscert contracts scaffold --source <file.ts> [--name <sym>] [--impl <file.js>] [--out <file.d.ts>]
npx tscert contracts scaffold --package <pkg> [--from <dir>] [--export <name>] [--out <file.d.ts>]
npx tscert contracts scaffold --host-family <pkg> --root <Interface> --tag <field>:<number|string>:<Enum> [--out <file.d.ts>]

# Mechanically validate syntax, trust tags, bounds, scope, pins, overlap, and strict tsc
npx tscert contracts check [<file.d.ts> ...] [--project <dir>] [--manifest <tscert.contracts.json>]

# Check or update @pin digests, @package versions, and manifest sha256s
npx tscert contracts pin [<file.d.ts> ...] [--check | --write] [--project <dir>] [--manifest <tscert.contracts.json>]

# Run contract test scripts recorded via @tests (or --run) under Node
npx tscert contracts test [<file.d.ts> ...] [--run <test.mts>]

# Verify with explicit adoption and inspect attributed contracts
npx tscert src/file.ts --project . --adopt contracts/format.d.ts --contracts
npx tscert src/file.ts --project . --contracts=ts
```
