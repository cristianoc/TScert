<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/lockup-dark.png">
    <img src="assets/readme/lockup-light.png" width="410" alt="TScert: a sound core for TypeScript">
  </picture>
</p>

<p align="center">
  <a href="https://arxiv.org/abs/2612.39996"><strong>Paper (arXiv:2612.39996)</strong></a> ·
  <a href="https://arxiv.org/pdf/2612.39996">PDF</a> ·
  <a href="docs/RULES.md">Rules</a> ·
  <a href="docs/DESIGN.md">Design</a>
</p>

TScert verifies type safety for strict TypeScript functions against a formal
operational calculus in Lean 4. Lean synthesizes untrusted type, effect, and
loop-invariant proposals, then validates each code unit in a single forward
pass proved sound in Lean.

> **Paper:** [*TScert: Foundational Type-Safety Verification for Strict TypeScript*](https://arxiv.org/abs/2612.39996)
> ([PDF](https://arxiv.org/pdf/2612.39996), `arXiv:2612.39996`, v2 updated for v2.1.0; [citation](docs/REFERENCES.md#the-tscert-paper)).

https://github.com/user-attachments/assets/c539cf25-8956-4bd5-88ca-795873acab34

## Why

TypeScript admits unsound patterns (`any`, type assertions, unchecked indexed
reads, covariant mutable arrays, bivariant methods) where `tsc`-accepted code
produces `undefined` at a `string` type or throws `TypeError` at runtime. For
every accepted unit, TScert's Lean soundness theorem guarantees that its
calculus translation never gets stuck and never returns a value outside its
declared type under conforming inputs.

## An example

<img src="assets/readme/checker.png" width="110" align="right" alt="The checker, a turnstile with a magnifying glass">

TypeScript accepts `stale` under `strict` (`noUncheckedIndexedAccess` off);
TScert refuses it because `xs.pop()` invalidates the length bound:

```ts
export function stale(xs: string[]): string {
  const n = xs.length;
  xs.pop();
  return xs[n - 1]; // undefined at run time
}
```

Abridged output:

```text
"status": "unverified"
reject: source expression obligation at [219,228): evidence search failed: no derivation of its return-contract claim
obligation: its operands' claims are undefined | string; its claim is string
```

Changing the return annotation to `string | undefined` verifies. Conversely,
`noUncheckedIndexedAccess` rejects `total`, whereas TScert proves `i < xs.length`
keeps every read in bounds:

```ts
export function total(xs: string[]): number {
  let n = 0;
  for (let i = 0; i < xs.length; i++) n += xs[i].length;
  return n;
}
```

TypeScript also accepts covariant mutable arrays under every compiler flag;
TScert refuses the aliasing assignment because writable arrays are invariant:

```ts
export function shout(xs: string[]): string[] {
  const ys: (string | number)[] = xs;
  ys.push(1);
  return xs.map((x) => x.toUpperCase()); // throws TypeError under Node
}
```

Pipeline cases:
[`invalid-array-last-after-pop.ts`](pipeline/examples/invalid-array-last-after-pop.ts),
[`array-last-element.ts`](pipeline/examples/array-last-element.ts),
[`array-index-loop.ts`](pipeline/examples/array-index-loop.ts), and
[`invalid-array-covariance.ts`](pipeline/examples/invalid-array-covariance.ts).

## How it works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="diagrams/architecture-dark.png">
  <img src="diagrams/architecture-light.png" alt="Pipeline architecture: the front end parses strict TypeScript and collects declarations; Lean plans control flow, synthesizes untrusted type, effect, and loop-head proposals, lowers to the calculus graph, and validates each unit in a proved single forward pass.">
</picture>

1. A front end on TypeScript's compiler API parses strict TypeScript into a
   Fragment AST and collects referenced declarations.
2. Lean constructs control-flow graphs (CFGs), synthesizes untrusted proposals (expression and
   binding types, footprints, generic instantiations, loop-head invariants),
   and lowers each unit to a calculus control-flow graph.
3. A single forward pass (`SinglePass.lean`) checks every node and edge against
   proved rules ([SINGLE-PASS.md](docs/SINGLE-PASS.md),
   [stages](docs/DESIGN.md#stages)).

## What acceptance means

The headline theorem
[`SourceClaimJson.PassUnit.unitAccepted_sound`](lean/Verification/Source/Claims/PassUnitRun.lean)
proves that every function in an accepted unit is safe (`PassUnitSafe` →
`SafeGraph` / `Safe`): for inputs and a heap satisfying their declared types
and kinded-world invariants, the lowered calculus program never gets stuck and
any normal return satisfies its return contract. Divergence and exceptions in
the exception family are permitted.

Trusted boundaries outside the Lean proof:

- faithfulness of TypeScript parsing and AST-to-calculus lowering;
- agreement of audited library/host specifications and the operational calculus with
  JavaScript;
- conformance of callers and external imports to their declared contracts;
- the Lean 4 kernel, compiler, and stage-store replay integrity.

Exact statement and complete TCB:
[What "verified" means](docs/DESIGN.md#what-verified-means) and
[Trust surface](docs/DESIGN.md#trust-surface).

### For PL and verification readers

- **Paper:** [*TScert: Foundational Type-Safety Verification for Strict TypeScript*](https://arxiv.org/abs/2612.39996)
  ([PDF](https://arxiv.org/pdf/2612.39996),
  [REFERENCES.md](docs/REFERENCES.md#the-tscert-paper)) — architecture,
  mechanized soundness in Lean 4, trust boundaries, and evaluation on over 58 kLOC
  of TypeScript.
- **Semantics paper:** [*The Semantics of JavaScript in TScert*](papers/js-semantics/js-semantics.pdf)
  ([LaTeX](papers/js-semantics/paper.tex),
  [REFERENCES.md](docs/REFERENCES.md#the-javascript-semantics-paper)) — formal
  account of the 87-module semantic model (`lean/Verification/Model/`:
  untyped operational calculus + step-indexed realizability types and relational
  tolerant framing), strictly isolated below `Verifier/` and `Source/` by
  [`tests/layer-boundaries.mts`](tests/layer-boundaries.mts).
- **Core calculus & operational TCB:** [docs/SEMANTICS.md](docs/SEMANTICS.md)
  (full `Tm`/`CallCode`/`Step`/`Raises` grammar, kinded `WorldT`, `HeapOk`,
  `Safe`/`SafeGraph`, `Promise`/`PromiseWith`, and exact 13-module TCB list).
- **Headline soundness theorem:**
  [`PassUnitRun.lean`](lean/Verification/Source/Claims/PassUnitRun.lean)
  (`unitAccepted_sound`, `UnitAccepted.unit`, `unitVerdict_sound`,
  `replayedUnit_sound`) and
  [docs/SINGLE-PASS-THEOREM.md](docs/SINGLE-PASS-THEOREM.md).
- **Type system, rules & single pass:** [docs/RULES.md](docs/RULES.md)
  (complete, programmatically exported catalog of all verifier rules; also
  `--rules` / `--rule <name>`), [docs/EXPRESSION-TYPING.md](docs/EXPRESSION-TYPING.md),
  [docs/POSITIVE-TYPES.md](docs/POSITIVE-TYPES.md),
  [docs/RECURSIVE-EQUATIONS.md](docs/RECURSIVE-EQUATIONS.md),
  [docs/FOOTPRINTS.md](docs/FOOTPRINTS.md),
  [docs/ARITHMETIC.md](docs/ARITHMETIC.md), and
  [docs/SINGLE-PASS.md](docs/SINGLE-PASS.md).

## Supported subset

TScert checks strict TypeScript covering `const`/`let`, destructuring,
control flow (`if`, `switch`, loops including `for...of`/`for...in`, labels,
`throw`, `try`/`catch`/`finally`), primitives and literal types, arithmetic and
comparisons, objects with spreads and index signatures, arrays, tuples, typed
arrays, enums, classes, closures, optional/default/rest parameters, generic
functions/classes, `async`/`await` over native promises, and reviewed library
contracts. `any` is refused, and `e as T` / `e!` generate checked obligations.
Excluded constructs are listed in
[SOURCE-FRAGMENT.md](docs/SOURCE-FRAGMENT.md#fragment-boundary).

An `unsupported` result carries a `classification` object with one of two
`reason` values: `unknown` when the refusal has not been classified, or
`discouraged` for an idiom with a preferred alternative (`code` and
`alternative`). Classification is explanatory metadata and does not affect
acceptance. For example, `Object.prototype.hasOwnProperty.call(obj, key)`
reports (abridged):

```json
{
  "status": "unsupported",
  "phase": "source",
  "classification": {
    "reason": "discouraged",
    "code": "prefer-object-has-own",
    "alternative": "Object.hasOwn(obj, key)"
  }
}
```

Other `Object.prototype` reads report `{ "reason": "unknown" }`.

## Verified codebases

At [v2.0.0](https://github.com/cristianoc/TScert/releases/tag/v2.0.0), TScert
verifies two nontrivial TypeScript codebases under its single proved verifier
(`unitAccepted_sound`, zero axioms):

- **TScert's own front end (`tools/`, ~48,600 lines of TypeScript):** all
  48,094 lines of verifiable code across 57 modules (1,178 top-level functions;
  26,583 of 26,583 verifiable statements) pass per-function verification against
  their declared module interfaces (*modular verification*,
  [CENSUS.md](docs/CENSUS.md); census of `c9a8cfafc`, 2026-12-10). The
  remaining 504 lines (4 files; 19 of 1,197 top-level functions) are minimal,
  hand-audited host-boundary wrappers
  ([trusted externs](docs/SOURCE-REWRITES.md#host-boundaries)). CI requires
  100% coverage of verifiable code on `main`. Current status lives in
  [WORK.md](WORK.md#status).
- **[Pretext](https://github.com/chenglou/pretext) (~9,700 lines of
  TypeScript):** all 12 library modules (410 units) of this text-layout library
  verify under TScert's proved verifier (`unitAccepted_sound`, zero axioms)
  with every array read (`a[i]`) left bare—proved in bounds statically, without
  runtime bounds checks
  ([chenglou/pretext#538](https://github.com/chenglou/pretext/pull/538),
  mirrored in [`tests/pretext/`](tests/pretext/)). Explicit
  API and domain runtime checks remain and are audited separately
  ([guard audit](dev/pretext-guard-audit.mts)). Verifying Pretext uncovered
  two upstream out-of-bounds bugs
  ([reproductions](dev/pretext-bug-repros.mts)).

## Install the CLI

`@cristianoc/tscert` ships native binaries for Linux x64 (with Bubblewrap /
unprivileged user namespaces) and Apple Silicon macOS (with the Node version
pinned in [`.nvmrc`](.nvmrc)):

```sh
npm install --save-dev @cristianoc/tscert
npx tscert src/example.ts --project . --contracts
npx tscert src/example.ts --project . --explain
npx tscert --batch src/first.ts src/second.ts --project .
```

Commit-pinned previews are also published per pull request via `pkg.pr.new` and
as GitHub Actions tarballs (`tscert-linux-x64`, `tscert-darwin-arm64`).

`tscert` outputs JSON verdicts (one JSON line per file in `--batch` mode) and
exits 0 only when all inputs verify. Pass `--explain` for colored,
human-readable per-unit verdicts (with `--fn <name>`, `-d*` stage dumps such as
`-dlowering`/`-dcalculus`/`-dfacts`/`-deffects`/`-dwork`, and `--lang` to print
the calculus language). Projects writing effect or arithmetic
annotations (`Effects`, `Footprint`, `AtMost`, `Join`, `Fresh`, `SafeInt`,
`Dense`) add `"@cristianoc/tscert/effects"` to `compilerOptions.types`. To
state, audit, pin, test, and adopt contracts for external libraries or ambient
declarations (`tscert contracts scaffold|check|pin|test`, `--adopt`, or
`tscert.contracts.json`), read the bundled guides shipped in the npm package:
`AGENT-GUIDE.md` (`@cristianoc/tscert/agent-guide`) and
`AUDITING-CONTRACTS.md` (`@cristianoc/tscert/auditing-contracts`), plus
[REQUEST-PROTOCOL.md](docs/REQUEST-PROTOCOL.md).

## Build and test from source

Prerequisites: Node ([`.nvmrc`](.nvmrc)) and Lean
([`lean/lean-toolchain`](lean/lean-toolchain)).

```sh
make setup                                             # Node dependencies
make build                                             # Lean verifier and stage runner
make check FILE=pipeline/examples/array-last-element.ts # verify one file (CONTRACTS=1 or CONTRACTS=ts)
make test                                              # make test-checks && make test-cases
make help                                              # all targets
```

## Read next

- **Architecture & TCB:** [DESIGN.md](docs/DESIGN.md)
  ([documentation map](docs/DESIGN.md#documentation-map)),
  [LANGUAGES.md](docs/LANGUAGES.md), [TRUST-REDUCTION.md](docs/TRUST-REDUCTION.md).
- **Theory:** [SEMANTICS.md](docs/SEMANTICS.md),
  [POSITIVE-TYPES.md](docs/POSITIVE-TYPES.md),
  [RECURSIVE-EQUATIONS.md](docs/RECURSIVE-EQUATIONS.md),
  [EXPRESSION-TYPING.md](docs/EXPRESSION-TYPING.md),
  [STATE-AND-REFINEMENT.md](docs/STATE-AND-REFINEMENT.md),
  [FOOTPRINTS.md](docs/FOOTPRINTS.md), [ARITHMETIC.md](docs/ARITHMETIC.md),
  [SINGLE-PASS.md](docs/SINGLE-PASS.md).
- **Source & contracts:** [SOURCE-MODEL.md](docs/SOURCE-MODEL.md),
  [SOURCE-ELABORATION.md](docs/SOURCE-ELABORATION.md),
  [SOURCE-CONTRACTS.md](docs/SOURCE-CONTRACTS.md),
  [AUDITING-CONTRACTS.md](docs/AUDITING-CONTRACTS.md) (auditing, pinning,
  testing, and adopting user foreign contracts via `tscert contracts`),
  [tools/contracts/README.md](tools/contracts/README.md) (TScert's own
  declarative `.d.ts` foreign contracts and `dev/host-audit.mts` library
  auditing),
  [SOURCE-FRAGMENT.md](docs/SOURCE-FRAGMENT.md),
  [ANNOTATIONS.md](docs/ANNOTATIONS.md), [AGENT-GUIDE.md](docs/AGENT-GUIDE.md).
- **Benchmarks & development:** [CENSUS.md](docs/CENSUS.md),
  [AGENTS.md](AGENTS.md), [WORK.md](WORK.md),
  [tests/README.md](tests/README.md), [REFERENCES.md](docs/REFERENCES.md).

## Citation

If you reference TScert in academic work, please cite the [paper](https://arxiv.org/abs/2612.39996):

```bibtex
@misc{calcagno2026tscert,
  title         = {TScert: Foundational Type-Safety Verification for Strict TypeScript},
  author        = {Cristiano Calcagno},
  year          = {2026},
  eprint        = {2612.39996},
  archivePrefix = {arXiv},
  primaryClass  = {cs.PL},
  url           = {https://arxiv.org/abs/2612.39996}
}
```

## On the shoulders of

TScert builds on
[Appel and McAllester's indexed model](docs/REFERENCES.md#appel-and-mcallester-2001),
[Ahmed's semantics of types for mutable state](docs/REFERENCES.md#ahmed-2004),
[Wright and Felleisen's syntactic type soundness](docs/REFERENCES.md#wright-and-felleisen-1994),
[Reynolds's parametricity](docs/REFERENCES.md#reynolds-1983),
[Abadi and Cardelli's theory of objects](docs/REFERENCES.md#abadi-and-cardelli-1996),
[semantic subtyping](docs/REFERENCES.md#frisch-castagna-and-benzaken-2008),
[JSCert](docs/REFERENCES.md#bodin-et-al-2014-jscert), the
[ECMAScript specification](docs/REFERENCES.md#ecma-262), and
[Lean 4](docs/REFERENCES.md#lean-4). See [REFERENCES.md](docs/REFERENCES.md).

## License

Licensed under the [NON-AI MIT License](LICENSE): MIT terms excluding use in
training or improving machine-learning systems and training datasets, including
derivatives. Text and data mining rights are reserved under Article 4(3) of
Directive (EU) 2019/790 ([ai.txt](ai.txt)).
