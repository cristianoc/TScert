# Draft: library contracts audited by TScert's users

The properties expected of a design that lets a user of TScert state, audit
and use contracts for the libraries their program calls. The draft states
what the design must achieve; how it does so belongs to a design that
answers it.

**Goal.** A user has the toolkit TScert's developers have for establishing
trust in outside code, and is guided through the process they should follow.
TScert's developers can do their own library audits by the same route.

## The existing mechanism this extends

[Declarative foreign contracts](../SOURCE-CONTRACTS.md#declarative-foreign-contracts):
audited `.d.ts` files that state a library's signatures, effects, bounds and
trust tags. [Modeling a library](../SOURCE-CONTRACTS.md#modeling-a-library)
says what an audit covers. The mechanism serves TScert's developers:

| Step of an audit | TScert's developers | TScert's users |
| --- | --- | --- |
| State an ordinary type | a contract file | a package's `.d.ts`, or a `declare` |
| State a stronger promise (a limited effect, a postcondition) | a contract file | none |
| Load contracts, checking they are well formed | fixed files of `tools/contracts/` | none |
| Scaffold a contract and pin what it was audited against | `@reviewed` texts; `dev/host-audit.mts` for a host family | none: the tool is outside the npm package |
| Test a contract under Node | TScert's suites, such as `tests/native-contracts.mts` | no harness supplied |
| Follow a documented process | sections across the internal documents | advice to keep host boundaries small and audited ([AGENT-GUIDE.md](../AGENT-GUIDE.md)) |
| List the contracts a verdict relies on | `--contracts` | `--contracts` |

## The example

`total` is outside code that reads its array and changes nothing:

```ts
declare function total(xs: number[]): number;

export function f(xs: number[]): number {
  if (xs.length === 0) return 0;
  total(xs);
  return xs[0];
}
```

`f` is refused at `xs[0]`: an ordinary type lets `total` empty the array.
Declaring the result `Effects<{}, number>` is refused as well, since it
"states an effect of code no run checks". The user has read `total` and knows
the promise holds, and has nowhere to say so.

Under the design, the user states the promise in a contract of their own
project, follows the audit process, and adopts the contract. `f` is then
expected to verify, and the report names the contract on `total` as the
user's.

## Expected properties

### For the user

1. **Complete toolkit.** From the installed npm package, a user can perform
   every step of the table above: state, check, scaffold, pin, test and list.
2. **Guided process.** One guide, written for a reader who knows TypeScript
   and not TScert's internals, takes the user through an audit: what to read
   in the library, the questions to answer (callbacks, aliases, coercions,
   retained arguments, normal and exceptional exits), what evidence to
   collect, and when to audit again.
3. **The user vouches.** The audit is the user's responsibility. TScert
   states what it checked mechanically and that the rest is assumed. It
   does not claim to confirm that the process was followed or that the
   tests suffice.
4. **Useful diagnostics.** A malformed contract, or one that no longer
   matches the declaration it was audited against, is refused with its
   location and what to do about it.

### For trust

5. **Explicit adoption.** A user's contract takes effect because the user's
   project adopts it. Installing a dependency that ships contracts adopts
   none of them.
6. **Attribution.** The report of what a verdict relies on says, for each
   contract, whether TScert or the user's project supplies it.
7. **The same meaning of `verified`.** A user's contract is an assumption of
   the kind TScert's library contracts are, and the theorem is relative to
   it in the same way
   ([what "verified" means](../DESIGN.md#what-verified-means)). A false
   contract can make a verdict false of the running program.
8. **Callers are checked.** Every precondition a contract states is
   established at each call. A clause TScert cannot represent is refused,
   never dropped.

### For TScert's developers

9. **One route.** A library contract has one language, one loader and one
   set of checks, whoever writes it. TScert's library contracts use that
   route.
10. **Movable contracts.** Moving one of TScert's library contracts to a
    user's project leaves every verdict that relies on it unchanged; only its
    attribution differs. This is the test that the two toolkits are equal.

## Scope

The properties concern contracts for libraries and host code. Contracts that
define how the language itself is modeled stay with the verifier: the
[built-in exceptions](../../tools/contracts/README.md#built-in-exceptions),
and entries whose `@lowering` tag changes how a program is translated.

## Relation to PR 527

[PR 527](https://github.com/cristianoc/TScert/pull/527) makes callers
establish an ambient or `.d.ts` declaration's `@requires`, and refuses
stronger promises written directly on such declarations. Both agree with
properties 7 and 8, and it can proceed without waiting for this design. It
names `tools/contracts/` as the place for a stronger promise about outside
code; this design gives users a place of their own.

## Questions for the design

- **What an ambient declaration is pinned to.** A package has a version and
  a declaration text. The code behind a `declare function` may have neither.
- **Overlap.** Whether a user's contract may replace or strengthen one that
  TScert supplies for the same operation, and how the report shows it.
- **Sharing.** How a contract audited in one project is reused in another,
  given explicit adoption.
- **Evidence in the report.** Whether the report shows what evidence a
  contract records, such as its pin and its tests, and how it avoids
  presenting that as confirmation.

---

## Design

### How the existing mechanism works (read from the code)

TScert's built-in library contracts flow through four layers:

```text
1. Static load at module init (tools/foreign-contracts.mts + tools/library-*.mts):
   parseForeignContracts(text, fileName, options)
     ├─ parses interface / declare namespace / declare module / declare function / declare const
     ├─ validates every JSDoc tag against knownTags (rejects typos)
     ├─ requires @spec and checks @onThrow / @stores / @callsArgs via checkTrust (tools/builtin-trust.mts)
     └─ elaborates @requires / @ensures via attachBounds -> elaborateRequires (tools/bound-annotations.mts)
   Built-in registries loaded once from fixed files under tools/contracts/:
     typesSpec       <- loadTypeContracts("tools/contracts/types.d.ts")
     arraySpec       <- loadForeignContracts("tools/contracts/arrays.d.ts")
     primitiveSpec   <- loadPrimitiveContracts("tools/contracts/primitives.d.ts")
     interfaceSpec   <- loadForeignContracts("tools/contracts/collections.d.ts")
     globalsSpec     <- loadGlobalContracts("tools/contracts/{node-,}globals.d.ts")
     modulesSpec     <- loadModuleContracts("tools/contracts/node-modules.d.ts")

2. Declaration collection (tools/declaration-graph.mts, tools/declaration-globals.mts,
   tools/declaration-elaborate.mts):
   - Imported Node built-in modules:
       collectImportsAndRoots -> moduleEntries(specifier, imported)
       -> graphModuleValue(g, nodes, reviewed, name)
         checks declaring file is in @types/node/, matches exact @reviewed text, emits ValueRoot
   - Non-Node imports:
       collectImportsAndRoots -> graphValueOf(g, reading, valueNodes, name)
         reads declared type; refuses Effects/Fresh/@ensures on external .d.ts (PR #527)
   - Ambient declarations (`declare function total(...)`):
       collectImportsAndRoots -> rootsRequested.ambient -> graphValueOf(...)
         reads declared type; refuses Effects/Fresh/@ensures (PR #527)
   - Globals (`Math.abs`, `process.argv`, `parseInt`):
       collectGlobalValues -> selectGlobal(checker, uses, { spec: globalsSpec, ... })
         matches globalEntry by global, member, exact @reviewed text, and declarationOrigin
   - Prototypes and library interfaces:
       arrayPrototype / primitivePrototype / overlaidInterface consult arraySpec,
       primitiveSpec, interfaceSpec; typeEntry consults typesSpec.

3. Stage caching (pipeline/parse-stage.mts, pipeline/stage-execution.mts):
   - tools/contracts/*.d.ts and *.audit.json are hashed into inProcessCode.
   - parseCall / moduleCall run inside observed stages where all filesystem reads
     go through tools/files.mts.

4. Reporting and tooling (pipeline/verify-source.mts, dev/host-audit.mts, tests/native-contracts.mts):
   - Lean's VerdictLine records every ContractRead ({ value } or { member }) read by a unit.
   - contractsOf(units, document) classifies each read via valueSpec / typeSpec into
     contractSpecs (each mapped to a row of docs/DESIGN.md#trust-surface).
   - Host-family scaffolding/locking lives in dev/host-audit.mts (not packaged).
   - Runtime Node fact checking (`holds`, `checkEffects`) lives in tests/native-contracts.mts (not packaged).
```

#### Walking `total` through the existing mechanism

1. `parseFragment` (`tools/fragment-parse.mts`) sees `declare function total(xs: number[]): number;` and records its identifier span in `rootsRequested.ambient`.
2. `collectImportsAndRoots` (`tools/declaration-graph.mts`) resolves `total` and calls `graphValueOf(...)`. No foreign contract table is consulted for ambient declarations.
3. With plain `number`, `total` receives `ordinaryEffect` (may mutate any value or array spine). At `xs[0]`, the length fact `0 < xs.length` established by `if (xs.length === 0) return 0` is cleared by the call, and Lean refuses `f` (`unverified`).
4. If the user writes `declare function total(xs: number[]): Effects<{}, number>;`, `graphStatement` (`tools/declaration-graph.mts`) refuses at parse time: `` `Effects` outside the program's sources, or in an ambient declaration, states an effect of code no run checks ``.

### Proposed change

Extend the exact same loader, declaration collector, stage boundary, CLI, and npm package so user-adopted contracts travel the same route as TScert's library contracts:

```text
1. One contract language & loader (tools/foreign-contracts.mts + tools/user-contracts.mts):
   - Extend knownTags with four general audit/adoption tags:
       @package <name>@<version>        (optional package version pin)
       @pin <rel-path> sha256:<64-hex>  (optional repeatable file digest pin)
       @override                        (explicit opt-in to replace a non-lowering built-in)
       @tests <rel-path>                (optional repeatable recorded test path)
   - Every parsed entry records source provenance (file, 1-based line, spec, reviewed texts,
     packagePin, filePins, tests, override).
   - validateUserContracts(files, options) parses each adopted file through parseForeignContracts,
     rejects language-level constructs (Scope: @lowering, @intrinsic, Intrinsics namespace,
     @absentHook, @requiredBy, @symbolMark, @openRead, @openReadReceiver, @view, @hostTag),
     verifies every @pin digest through tools/files.mts, checks for accidental overlaps with
     built-ins (refusing unless @override on a non-lowering/non-intrinsic library contract) and
     for duplicates across adopted files, and produces a MergedContracts view combining
     TScert's built-ins with the user's adopted contracts.

2. Explicit adoption (tools/user-contracts.mts + pipeline/parse-stage.mts):
   - No automatic discovery inside node_modules/.
   - A project adopts contracts explicitly in either or both ways:
       (a) `tscert.contracts.json` in the project directory (beside tsconfig.json),
           owned by the project:
             { "contracts": ["./contracts/total.d.ts",
                             { "path": "./node_modules/@org/contracts/math.d.ts", "sha256": "..." }] }
           Any path resolving into node_modules/ or outside the project root REQUIRES "sha256".
       (b) CLI flag `--adopt <file.d.ts>` (repeatable).
   - `parseCall` and `moduleCall` carry the canonical adopted contract list in stage `inputs`,
     and all reads of `tscert.contracts.json`, adopted `.d.ts` files, `@pin` files, and
     `@package` `package.json` files pass through `tools/files.mts` (observed stage cache
     invalidates automatically on any edit).

3. Unified declaration collection (tools/declaration-graph.mts, tools/declaration-globals.mts,
   tools/declaration-elaborate.mts, tools/declaration-resolution.mts):
   - DeclarationPolicy carries `contracts?: ActiveContracts` (defaults to TScert's built-ins).
   - All five lookup sites read from `policy.contracts` instead of hardcoded module constants:
       • Ambient declarations (`rootsRequested.ambient`): consult ambient entries (`@origin ambient`),
         verify exact `@reviewed` match against resolved ambient node(s) and `@pin` digests,
         emit stated signature + `CallEffect` + record provenance.
       • Module imports (`collectImportsAndRoots` -> `graphModuleValue`): consult merged module
         entries for ANY specifier (Node built-ins, npm packages, or project `.d.ts` modules);
         verify `@reviewed`, `@package` (when declared), `@pin`, and `.d.ts` / `@types/node`
         origin; record provenance.
       • Globals (`selectGlobal`): pass merged globals entries; verify `@package` and `@pin`;
         record provenance.
       • Prototypes and interfaces (`arrayPrototype`, `primitivePrototype`, `overlaidInterface`):
         consult merged prototype/interface entries; record provenance.
       • Stated types (`typeEntry`): consult merged type entries; record provenance.
   - Lean's Fragment wire format and soundness theorem are completely unchanged.
   - `Parsed` (pipeline/parse-stage.mts) records `contractProvenance: ContractProvenance[]`
     alongside `out` (the Fragment JSON) so warm stage replays preserve exact attribution.

4. Attribution and non-endorsement reporting (pipeline/verify-source.mts, docs/DESIGN.md):
   - Add `userContracts` to `ContractSpec` and a dedicated trust row in `docs/DESIGN.md#trust-surface`.
   - Every `ContractEntry` carries `supplier: "tscert" | "user" | null` (`null` when `spec === null`,
     matching `trust: null` for plain structural reads) and optional `userContract` metadata
     (`file`, `line`, `spec`, `reviewed`, `packagePin`, `filePins`, `tests`, `overrides`).
   - Provenance records the exact value binding `(specifier, imported, local)` or emitted
     `DeclarationIdentity` `(declModule, declName, memberKey)` so `contractsOf` attributes
     module exports, globals (including constructor-interface members), prototypes, interfaces,
     stated types, and ambient declarations unambiguously with zero string heuristics.
   - `--contracts` and `--contracts=ts` clearly attribute each contract to TScert or the user's
     project, surface checked pins neutrally, list any recorded `@tests` as unverified user
     metadata, and state what TScert checked mechanically vs. what the user vouches for.

5. Complete user toolkit in `@cristianoc/tscert` (pipeline/contracts-cli.mts,
   tools/contract-harness.mts, dev/pack-cli.mts, docs/AUDITING-CONTRACTS.md):
   - `tscert contracts scaffold` — starter `.d.ts` from a `--source` ambient declaration or a
     `--package` export. (Host-family overlays with `.audit.json` lockfiles remain a separate
     internal tool `dev/host-audit.mts`, out of scope for the per-declaration foreign-contract CLI.)
   - `tscert contracts check` — unified loader + scope/overlap/pin checks + isolated strict
     `tsc` check (matching `tools/contracts/tsconfig.json`).
   - `tscert contracts pin` — check or write `@pin` file SHA-256s, `@package` versions, and
     manifest `sha256` digests.
   - `tscert contracts test` — run recorded `@tests` or `--run <file>` under Node, backed by
     the shared `@cristianoc/tscert/contract-test` harness (`tools/contract-harness.mts` with
     emitted `.d.mts` declarations, also used by `tests/native-contracts.mts`).
   - `@cristianoc/tscert/contract-helpers` (`tools/contracts/helpers.d.ts`) and
     `@cristianoc/tscert/auditing-contracts` (`docs/AUDITING-CONTRACTS.md`).
```

#### Walking `total` through the proposed change

1. User runs `tscert contracts scaffold --source src/f.ts --name total --impl ./runtime/total.js --out contracts/total.d.ts`.
   TScert reads `src/f.ts`, extracts `declare function total(xs: number[]): number;`, hashes `./runtime/total.js`, and writes `contracts/total.d.ts`:
   ```ts
   /**
    * @spec Audited runtime/total.js: sums xs[0..xs.length-1], mutates nothing, invokes no callbacks
    * @origin ambient
    * @reviewed declare function total(xs: number[]): number;
    * @pin ../runtime/total.js sha256:<hex>
    * @tests ../tests/total.contract.test.mts
    * @onThrow footprint
    */
   declare function total(xs: number[]): Effects<{ onThrow: true }, number>;
   ```
2. User writes a Node test using `@cristianoc/tscert/contract-test` (`checkContract`), checks the contract with `tscert contracts check contracts/total.d.ts`, and runs `tscert contracts test contracts/total.d.ts`.
3. User adopts the contract explicitly via `tscert.contracts.json` (`{ "contracts": ["./contracts/total.d.ts"] }`) or `--adopt contracts/total.d.ts`.
4. User runs `tscert src/f.ts --project . --contracts`:
   - `parseCall` (and each nested `moduleCall` independently) reads `tscert.contracts.json`, `contracts/total.d.ts`, and `runtime/total.js` via `tools/files.mts`.
   - `loadUserContracts` parses `contracts/total.d.ts` with `parseForeignContracts` (`userScope: true`), checks `@spec`, `@onThrow`, scope rules, and `@pin` SHA-256.
   - `collectImportsAndRoots` verifies `total` is a genuine ambient `declare function`, checks that it carries no inline `@requires`/`@ensures`/`@invariant`/`@callbackRequires` tags that would be bypassed, matches `declare function total(xs: number[]): number;` verbatim against `@reviewed`, attaches `Effects<{ onThrow: true }, number>`, and records provenance `{ supplier: "user", file: "contracts/total.d.ts", line: ..., spec: ..., filePins: [...] }`.
   - Lean verifies `f`: `total(xs)` has an empty frame `{}`, so `0 < xs.length` survives the call and `xs[0]` verifies (`status: "verified"`).
   - `--contracts` attributes `total` to the user's project (`supplier: "user"`), names `contracts/total.d.ts`, reports the checked `@reviewed` and `@pin` digests, lists `@tests` neutrally, and states that TScert checked syntax, trust-tag consistency, pins, and caller preconditions while the user vouches for the behavioral audit.
5. If `src/f.ts` later changes `declare function total(xs: number[], scale?: number): number;` or `runtime/total.js` is edited, TScert refuses at parse time with the exact contract location and stale pin, instructing the user to re-audit and run `tscert contracts pin`.

### Decisions on the four open questions

1. **What an ambient declaration is pinned to.** Every contract pins its exact declaration text via `@reviewed` (checked verbatim against TypeScript's resolved declaration node). Package-backed contracts may additionally pin `@package <name>@<version>` (checked against the declaring file's enclosing `package.json`). Ambient or local-module contracts with accessible implementation files on disk may additionally pin one or more `@pin <rel-path> sha256:<hex>` file digests (checked via `tools/files.mts`, invalidating the stage store on edit). When no implementation file exists on disk (e.g., host-injected runtime globals), `@reviewed` and `@spec` remain mandatory and `--contracts` reports plainly that only the declaration text is pinned.
2. **Overlap with TScert's own contracts.**
   - Language-level contracts (`@lowering`, `@intrinsic`, `Intrinsics`, `@absentHook`, `@openRead`, `@view`, `@hostTag`, `@symbolMark`, `@nominal`, `@typeModule`, `@prototype`) stay strictly with the verifier and are refused unconditionally in user contracts (on every declaration, overload, member, property, and type alias), even with `@override`.
   - Different targets or additional overloads of an existing library symbol extend the contract set with no conflict.
   - An entry targeting the exact same symbol and `@reviewed` text as a TScert built-in library contract is refused by default (preventing silent override); adding `@override` permits explicitly replacing a non-lowering, non-intrinsic library contract, and `--contracts` attributes the active contract to the user while noting which built-in it overrides.
   - Duplicate entries across user-adopted contracts are always refused.
3. **Sharing between projects given explicit adoption.** TScert never discovers or loads contracts from `node_modules/`. A project adopts contracts exclusively through its own `tscert.contracts.json` (beside its `tsconfig.json`) or explicit `--adopt` CLI flags. A shared contract located inside `node_modules/` (or outside the project root) may be adopted in `tscert.contracts.json` only with a pinned `"sha256": "<64-hex>"` digest of the contract file's bytes, so upgrading a dependency never silently alters a project's trust assumptions.
4. **Evidence in the report.** `--contracts` (text, `--contracts=ts`, and JSON) separates mechanically verified facts from user-recorded metadata:
   - Attributes every relied-on contract to `supplier: "tscert"` or `supplier: "user"` (and `null` for unstated structural reads where `spec === null`).
   - Reports mechanically checked pins (`@reviewed` text match, `@package` version match, `@pin` SHA-256 match) and any `@override`.
   - Reports `@spec` and optional `@tests` paths neutrally as user-recorded notes ("not run by verification; user vouches for the audit"), never as confirmation that the process was followed or that tests suffice.

### What this duplicates

| Concept | Existing model | How this design reuses it |
| --- | --- | --- |
| Contract syntax, type wrappers, JSDoc parsing | `tools/foreign-contracts.mts` (`parseForeignContracts`) | Extended in place with `@package`, `@pin`, `@override`, `@tests`, `userScope` enforcement, and source line numbers; zero second parser. |
| Trust-tag validation | `tools/builtin-trust.mts` (`checkTrust`, `checkStatedTrust`) | Called identically inside `parseForeignContracts` for both built-in and user contracts. |
| `@requires` / `@ensures` elaboration | `tools/bound-annotations.mts` (`elaborateRequires`) via `attachBounds` | Identical path; unrepresentable clauses refused identically (Property 8). |
| Declaration pin matching & ValueRoot emission | `tools/declaration-graph.mts` (`graphModuleValue`), `tools/declaration-globals.mts` (`selectGlobal`), `tools/array-prototype.mts`, `tools/namespace-members.mts`, `tools/declaration-elaborate.mts`, `tools/library-types.mts` | Parameterized over `ActiveContracts` (defaulting to TScert's built-ins); ambient declarations reuse the exact same callable emission and verbatim `@reviewed` matching. |
| Host-family overlays & lockfiles | `dev/host-audit.mts` | Separate internal mechanism for tagged host-family overlays (`.audit.json` lockfiles); intentionally out of scope for the per-declaration foreign-contract CLI. |
| Runtime Node fact evaluation | `tests/native-contracts.mts` (`holds`, `afterFacts`, `checkEffects`) | Extracted into `tools/contract-harness.mts`, imported by `tests/native-contracts.mts` and exported with `.d.mts` types as `@cristianoc/tscert/contract-test`. |
| Stage-store observation & invalidation | `tools/files.mts` + `pipeline/parse-stage.mts` | All manifest, contract `.d.ts`, `@pin`, and `@package` reads pass through `tools/files.mts` independently inside both `parseCall` and nested `moduleCall`; `--adopt` paths enter both stages' inputs. |
| Attribution & trust surface | `pipeline/verify-source.mts` (`contractSpecs`, `contractsOf`, `contractsText`, `contractsDeclarations`) + `docs/DESIGN.md#trust-surface` | Adds one `userContracts` spec/trust row and exact-identity `supplier` attribution; zero parallel reporting format. |

