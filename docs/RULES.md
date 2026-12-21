# Verifier rules reference

Complete, programmatically exported catalog of every rule in TScert. Every section below is generated directly from the Lean kernel declarations (`verifier --export rules catalog` and `verifier --export rules arithmetic`) by [`dev/generated-sections.mts`](../dev/generated-sections.mts) and checked on every test run (`make generate-sections` rewrites it; see [GENERATED-SECTIONS.md](GENERATED-SECTIONS.md)).

To inspect any rule from the command line, or export the full catalog to LaTeX/PDF:

```sh
node pipeline/verify-source.mts --rules              # list all rules
node pipeline/verify-source.mts --rules typing       # filter by family or substring
node pipeline/verify-source.mts --rule elemStr       # print one rule with premises & proof
node pipeline/verify-source.mts --rule elemStr --json
make rules-pdf RULES_PDF=/tmp/tscert-rules.pdf       # export TeX and compile all rules to PDF
```

Conceptual overviews live in [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md), [POSITIVE-TYPES.md](POSITIVE-TYPES.md), [ARITHMETIC.md](ARITHMETIC.md), [FOOTPRINTS.md](FOOTPRINTS.md), and [REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md).

## Overview

<!-- generated: rules-overview -->
| Family | Count | Lean declaration | Soundness | CLI filter |
| --- | ---: | --- | --- | --- |
| [Expression typing](#expression-typing-rules) | 63 | `Verification.ProgramTyping.HasTyWith` | `HasTyUsing.sound` | `--rules typing` |
| [Derivation certificates](#derivation-certificate-rules) | 62 | `Verification.ProgramCertificates.Rule` | `checkTreeUsing_sound` | `--rules evidence` |
| [Arrow subtyping](#arrow-subtyping-rules) | 7 | `Verification.PositiveRules.CallArrow` / `ArrowCert` | `checkArrowWith_sound` | `--rules arrow` |
| [Heap step evidence](#heap-step-evidence-rules) | 13 | `Verification.HeapExpressionRules.StepEvidence` | `Checker.sound` | `--rules step` |
| [Arithmetic, string, view & library steps](#step-rules-arithmetic-strings-views-library) | 23 | `Verification.ArithmeticRules.rules` | `rules_sound` / audited native contracts | `--rules arithmetic` |
| **Total** | **168** | | | `--rules` / `--rule <name>` |
<!-- end generated: rules-overview -->

## Expression typing rules

All constructors of `Verification.ProgramTyping.HasTyWith`, in declaration order. Write $`\Gamma \vdash t : A`$ for `HasTyWith G images subtyping Γ t A` and $`T \equiv_G c`$ for `Represents G T c`.

<!-- generated: typing-rules -->
### `var`

```math
\frac{\Gamma(i) = A}{\Gamma \vdash \mathsf{var}(i) : A}\ (\textsf{var})
```

Declared by `Verification.ProgramTyping.HasTyWith.var`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.var` (fields: none).

### `nul`

```math
\frac{A \equiv_G \mathsf{null}}{\Gamma \vdash \mathsf{null} : A}\ (\textsf{nul})
```

Declared by `Verification.ProgramTyping.HasTyWith.nul`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.nul` (fields: none).

### `undef`

```math
\frac{A \equiv_G \mathsf{undefined}}{\Gamma \vdash \mathsf{undefined} : A}\ (\textsf{undef})
```

Declared by `Verification.ProgramTyping.HasTyWith.undef`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.undef` (fields: none).

### `tru`

```math
\frac{A \equiv_G \mathsf{boolean}}{\Gamma \vdash \mathsf{true} : A}\ (\textsf{tru})
```

Declared by `Verification.ProgramTyping.HasTyWith.tru`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.tru` (fields: none).

### `fls`

```math
\frac{A \equiv_G \mathsf{boolean}}{\Gamma \vdash \mathsf{false} : A}\ (\textsf{fls})
```

Declared by `Verification.ProgramTyping.HasTyWith.fls`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.fls` (fields: none).

### `truLit`

```math
\frac{A \equiv_G \mathsf{boolLit}(\mathsf{true})}{\Gamma \vdash \mathsf{true} : A}\ (\textsf{truLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.truLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.truLit` (fields: none).

### `flsLit`

```math
\frac{A \equiv_G \mathsf{boolLit}(\mathsf{false})}{\Gamma \vdash \mathsf{false} : A}\ (\textsf{flsLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.flsLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.flsLit` (fields: none).

### `numLit`

```math
\frac{A \equiv_G \mathsf{numLit}(b)}{\Gamma \vdash \mathsf{num}(b) : A}\ (\textsf{numLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.numLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.numLit` (fields: none).

### `num`

Every number is a number, as every Boolean is a Boolean. Without this a literal claimed at the family rather than at its own singleton has no rule.

```math
\frac{A \equiv_G \mathsf{number}}{\Gamma \vdash \mathsf{num}(b) : A}\ (\textsf{num})
```

Declared by `Verification.ProgramTyping.HasTyWith.num`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.num` (fields: none).

### `bigintLit`

A bigint, at its own singleton or at the family, as a number is.

```math
\frac{A \equiv_G \mathsf{bigintLit}(i)}{\Gamma \vdash \mathsf{bigint}(i) : A}\ (\textsf{bigintLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.bigintLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bigintLit` (fields: none).

### `bigint`

```math
\frac{A \equiv_G \mathsf{bigint}}{\Gamma \vdash \mathsf{bigint}(i) : A}\ (\textsf{bigint})
```

Declared by `Verification.ProgramTyping.HasTyWith.bigint`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bigint` (fields: none).

### `strLit`

```math
\frac{A \equiv_G \mathsf{strLit}(s)}{\Gamma \vdash \mathsf{str}(s) : A}\ (\textsf{strLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.strLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.strLit` (fields: none).

### `str`

```math
\frac{A \equiv_G \mathsf{string}}{\Gamma \vdash \mathsf{str}(s) : A}\ (\textsf{str})
```

Declared by `Verification.ProgramTyping.HasTyWith.str`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.str` (fields: none).

### `funGraph`

**Graph code.** A function whose body is a control-flow graph, as a function body is: the code meets each signature it offers (`CodeOffers`: each checked by the graph checker, `GraphCodeSpec`; with a rest, from the frame holding the spine of the further actuals), with its captures, slots of this context, at the types the code was checked with. Its kind binds the receivers of every signature it offers (`KindOffers`): sloppy code offers signatures whose receivers are objects.

```math
\frac{\begin{gathered} F \equiv_G \mathsf{arrs}(L; S) \qquad \mathsf{KindOffers}_G(\mathsf{kind}, L, S) \\ \mathsf{CodeOffers}\, G\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \mathsf{rest}\, L\, S\, \mathsf{As} \\ \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \qquad \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \end{gathered}}{\Gamma \vdash \mathsf{makeFn}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{kind}\, \mathsf{rest}\, \mathsf{comp})\, \mathsf{nul} : F}\ (\textsf{funGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.funGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.funGraph` (fields: `arrays: List (ProgramTyping.Ty ι)`).

### `funGraphSelf`

**A recursive closure.** Graph code of fixed arity checked from the frame whose slot after its captures is its self entry, the invoked object, at the closure's own type `F` (`graphEntry`): the closure meets `F`, by induction on the level (`offers_self`).

```math
\frac{\begin{gathered} F \equiv_G \mathsf{arrs}(L; S) \qquad \mathsf{KindOffers}_G(\mathsf{kind}, L, S) \\ \mathsf{CodeOffers}\, G\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps} \mathbin{+\!+} [F])\, \mathsf{false}\, L\, S\, [] \\ \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \qquad \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \end{gathered}}{\Gamma \vdash \mathsf{makeFn}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{kind}\, \mathsf{false}\, \mathsf{comp})\, \mathsf{nul} : F}\ (\textsf{funGraphSelf})
```

Declared by `Verification.ProgramTyping.HasTyWith.funGraphSelf`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.funGraphSelf` (fields: none).

### `funScheme`

**A generic closure.** The code meets each signature at every permitted assignment of the scheme's binders. Its captures are slots whose types read none of those binders (`FreeOk`), so they mean the same at every instantiation. Arity and rest-spine formation are checked independently of the assignment.

```math
\frac{\begin{gathered} G.\mathsf{params}\, j = \mathsf{false} \qquad G.\mathsf{schemes}\, j = \mathsf{some}\, s \qquad s.\mathsf{construct} = \mathsf{false} \\ \mathsf{KindOffers}_G(\mathsf{kind}, s.\mathsf{signatures}, s.\mathsf{variadic}) \\ \forall (\eta : \mathsf{ParameterAssignment}\, \mathsf{ParameterSpace}.\mathsf{mixed}\, \iota)\, (\mathsf{Bs} : \mathsf{List}\, (\mathsf{ParameterFamily}\, \mathsf{ParameterSpace}.\mathsf{mixed})), \mathsf{Bs}.\mathsf{length} = s.\mathsf{binders}.\mathsf{length} \to G.\mathsf{domain}.\mathsf{allowed}\, s\, \mathsf{Bs} \to \mathsf{CodeOffers}\, (\mathsf{reassign}\, G\, (\mathsf{assign}\, \eta\, s.\mathsf{binders}\, \mathsf{Bs}))\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \mathsf{rest}\, s.\mathsf{signatures}\, s.\mathsf{variadic}\, \mathsf{As} \\ \mathsf{CodeOffersShape}\, G\, \mathsf{arity}\, \mathsf{rest}\, s.\mathsf{signatures}\, s.\mathsf{variadic}\, \mathsf{As} \\ \mathsf{capturesFree}_G(s, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps}) = \mathsf{true} \qquad \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \\ \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \end{gathered}}{\Gamma \vdash \mathsf{makeFn}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{kind}\, \mathsf{rest}\, \mathsf{comp})\, \mathsf{nul} : [j]}\ (\textsf{funScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.funScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `ProgramCertificates.Rule.funGraph`.

### `ctorScheme`

A constructor scheme with its graph checked under every allowed assignment.

```math
\frac{\begin{gathered} G.\mathsf{params}\, j = \mathsf{false} \qquad G.\mathsf{schemes}\, j = \mathsf{some}\, s \qquad s.\mathsf{construct} = \mathsf{true} \qquad s.\mathsf{variadic} = [] \\ U \equiv_G \mathsf{undefined} \\ \forall (\eta : \mathsf{ParameterAssignment}\, \mathsf{ParameterSpace}.\mathsf{mixed}\, \iota)\, (\mathsf{Bs} : \mathsf{List}\, (\mathsf{ParameterFamily}\, \mathsf{ParameterSpace}.\mathsf{mixed})), \mathsf{Bs}.\mathsf{length} = s.\mathsf{binders}.\mathsf{length} \to G.\mathsf{domain}.\mathsf{allowed}\, s\, \mathsf{Bs} \to \forall p \in s.\mathsf{signatures}.\, \mathsf{GraphCodeSpec}\, (\mathsf{reassign}\, G\, (\mathsf{assign}\, \eta\, s.\mathsf{binders}\, \mathsf{Bs}))\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \{\, \mathsf{receiver} \mathrel{:=} U, \mathsf{arguments} \mathrel{:=} p.\mathsf{arguments}, \mathsf{result} \mathrel{:=} p.\mathsf{result}, \mathsf{effect} \mathrel{:=} p.\mathsf{effect}\, \} \\ \mathsf{capturesFree}_G(s, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps}) = \mathsf{true} \qquad \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \\ \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \end{gathered}}{\Gamma \vdash \mathsf{makeFn}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{Invoke}.\mathsf{construct}\, \mathsf{false}\, \mathsf{comp})\, \mathsf{nul} : [j]}\ (\textsf{ctorScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.ctorScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ctorScheme` (fields: `undef: ProgramTyping.Ty ι`).

### `ctorGraph`

**A class value.** Construct-only graph code, checked at each construct signature, with its effect, from the frame with `undefined` for the receiver `new` passes, and at each variadic one, whose effect is plain, with an element rest `El` at the row `ctorRestParams` gives: the further positions it binds at `El` or `undefined`; allocated with its code field and its static fields, named by the program, as a callable object's bag is. Each static field's key fits an ordinary property (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} F \equiv_G \mathsf{ctors}\, L\, S\, (\mathsf{withRole}\, \mathsf{field}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts})) \\ U \equiv_G \mathsf{undefined} \qquad (\mathsf{codeField} \mathbin{::} \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts}).\mathsf{Nodup} \\ \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \forall p \in L.\, \mathsf{GraphCodeSpec}\, G\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \{\, \mathsf{receiver} \mathrel{:=} U, \mathsf{arguments} \mathrel{:=} p.\mathsf{arguments}, \mathsf{result} \mathrel{:=} p.\mathsf{result}, \mathsf{effect} \mathrel{:=} p.\mathsf{effect}\, \} \\ \forall s \in S.\, s.\mathsf{effect}.\mathsf{plain} = \mathsf{true} \land \exists \mathsf{El}, \mathsf{restElem}_G(s.\mathsf{arguments}.\mathsf{snd}) = \mathsf{some}\, \mathsf{El} \land \mathsf{GraphCodeSpec}\, G\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \{\, \mathsf{receiver} \mathrel{:=} U, \mathsf{arguments} \mathrel{:=} \mathsf{ctorRestParams}\, \mathsf{arity}\, s.\mathsf{arguments}.\mathsf{fst}\, \mathsf{El}\, U, \mathsf{result} \mathrel{:=} s.\mathsf{result}, \mathsf{effect} \mathrel{:=} s.\mathsf{effect}\, \} \\ \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \qquad \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \\ \forall p \in \mathsf{parts}.\, \mathsf{Payload}_G(\mathsf{stored}\, \mathsf{field}, p.\mathsf{snd}.\mathsf{fst}) \\ \forall p \in \mathsf{parts}.\, \mathsf{field}.\mathsf{fitsKey}\, p.\mathsf{fst} = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{Invoke}.\mathsf{construct}\, \mathsf{false}\, \mathsf{comp})\, (\mathsf{codeField} \mathbin{::} \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts})\, (\mathsf{nul} \mathbin{::} \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow p.\mathsf{snd}.\mathsf{snd})\, \mathsf{parts}) : F}\ (\textsf{ctorGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.ctorGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ctorGraph` (fields: `undef: ProgramTyping.Ty ι`).

### `callableGraph`

**A callable object.** The bag is allocated as a record's is, its fields named by the program, with graph code that meets the signatures it offers, as a function's does. Each field's key fits an ordinary property (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} F \equiv_G \mathsf{callable}\, (\mathsf{withRole}\, \mathsf{field}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}))\, []\, L\, S \\ (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts}).\mathsf{Nodup} \qquad \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \mathsf{KindOffers}_G(\mathsf{kind}, L, S) \\ \mathsf{CodeOffers}\, G\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{caps})\, \mathsf{rest}\, L\, S\, \mathsf{As} \\ \forall c \in \mathsf{caps}.\, c.\mathsf{snd} < \Gamma.\mathsf{length} \qquad \forall c \in \mathsf{caps}.\, \Gamma \vdash \mathsf{var}(c.\mathsf{snd}) : c.\mathsf{fst} \\ \forall p \in \mathsf{parts}.\, \mathsf{Payload}_G(\mathsf{stored}\, \mathsf{field}, p.\mathsf{snd}.\mathsf{fst}) \\ \forall p \in \mathsf{parts}.\, \mathsf{field}.\mathsf{fitsKey}\, p.\mathsf{fst} = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{graph}\, \mathsf{arity}\, E\, K\, \mathsf{start}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, c \Rightarrow \mathsf{var}\, c.\mathsf{snd})\, \mathsf{caps})\, \mathsf{kind}\, \mathsf{rest}\, \mathsf{comp})\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts})\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow p.\mathsf{snd}.\mathsf{snd})\, \mathsf{parts}) : F}\ (\textsf{callableGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.callableGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callableGraph` (fields: `arrays: List (ProgramTyping.Ty ι)`).

### `construct`

`new f(args)`: `f` at a construct signature with a plain effect, each actual at its parameter, whatever static fields its class states. As a call may, `new` may omit trailing positions whose contracts admit `undefined`, the value the machine binds there.

```math
\frac{\begin{gathered} \Gamma \vdash f : F \quad F \equiv_G \mathsf{ctors}\, L\, S\, a\, \mathsf{bs}\, \mathsf{vs} \\ \{\, \mathsf{receiver} \mathrel{:=} (), \mathsf{arguments} \mathrel{:=} \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs} \mathbin{+\!+} \mathsf{Us}, \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} e\, \} \in L \\ e.\mathsf{plain} = \mathsf{true} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall A \in \mathsf{Us}.\, \Gamma \vdash \mathsf{undefined} : A \end{gathered}}{\Gamma \vdash \mathsf{new}\, f(\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs}) : B}\ (\textsf{construct})
```

Declared by `Verification.ProgramTyping.HasTyWith.construct`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.construct` (fields: `effect: CallEffects.Effect`).

### `constructRest`

**A variadic construction.** `new f(args)` at a variadic construct signature with a plain effect: the fixed actuals at its parameters, then parts that fit its rest (`RestParts`), as a variadic call's do.

```math
\frac{\begin{gathered} \Gamma \vdash f : F \quad F \equiv_G \mathsf{ctors}\, L\, S\, a\, \mathsf{bs}\, \mathsf{vs} \\ \{\, \mathsf{receiver} \mathrel{:=} (), \mathsf{arguments} \mathrel{:=} (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs}, P), \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} e\, \} \in S \\ e.\mathsf{plain} = \mathsf{true} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \mathsf{RestParts}_G(P, \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}) \end{gathered}}{\Gamma \vdash \mathsf{new}\, f(\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs} \mathbin{+\!+} \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow \mathsf{spreadTerm}\, (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{snd}))\, \mathsf{parts}) : B}\ (\textsf{constructRest})
```

Declared by `Verification.ProgramTyping.HasTyWith.constructRest`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.constructRest` (fields: `fixed: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι`).

### `callCallable`

A call writes the actuals it writes, and passes the receiver `r`, typed at the selected signature's receiver. `Us` are the trailing positions the signature declares and this call omits; each admits `undefined`, which is the value the machine binds there. `Us = []` is the exact-arity call.

```math
\frac{\begin{gathered} \Gamma \vdash f : F \quad F \equiv_G \mathsf{callable}\, P\, \mathsf{Ps}\, L\, S\, \mathsf{ms} \\ \{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rt}, \mathsf{arguments} \mathrel{:=} \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs} \mathbin{+\!+} \mathsf{Us}, \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} \mathsf{effect}\, \} \in L \\ \Gamma \vdash r : \mathsf{Rt} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall A \in \mathsf{Us}.\, \Gamma \vdash \mathsf{undefined} : A \\ \mathsf{effect}.\mathsf{plain} = \mathsf{true} \end{gathered}}{\Gamma \vdash f.\mathsf{call}(r, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs}) : B}\ (\textsf{callCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.callCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callCallable` (fields: `effect: CallEffects.Effect`).

### `readCallable`

A field of a value with code: a callable object's bag field, or a class value's static field.

```math
\frac{\Gamma \vdash a : F \quad F \equiv_G c \quad c.\mathsf{bag} = \mathsf{some}\, (P, \mathsf{Ps}) \quad (f, s, A) \in P}{\Gamma \vdash a.f : A}\ (\textsf{readCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.readCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readCallable` (fields: none).

### `readBagView`

A readonly static field of a class value: a view of its own field.

```math
\frac{\Gamma \vdash a : F \quad F \equiv_G c \quad (f, A) \in c.\mathsf{bagViews}}{\Gamma \vdash a.f : A}\ (\textsf{readBagView})
```

Declared by `Verification.ProgramTyping.HasTyWith.readBagView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readBagView` (fields: none).

### `writeCallable`

A write of a bag field, at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash a : F \quad F \equiv_G c \qquad c.\mathsf{bag} = \mathsf{some}\, (P, \mathsf{Ps}) \qquad (f, s, A) \in P \\ \Gamma \vdash b : A \quad N \equiv_G \mathsf{null} \qquad \mathsf{Payload}_G(\mathsf{stored}\, s, A) \end{gathered}}{\Gamma \vdash a.f \mathrel{:=} b : N}\ (\textsf{writeCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.writeCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.writeCallable` (fields: none).

### `app`

```math
\frac{\begin{gathered} \Gamma \vdash f : F \quad F \equiv_G \mathsf{arrs}(L; S) \\ \{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rt}, \mathsf{arguments} \mathrel{:=} \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs} \mathbin{+\!+} \mathsf{Us}, \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} \mathsf{effect}\, \} \in L \\ \Gamma \vdash r : \mathsf{Rt} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall A \in \mathsf{Us}.\, \Gamma \vdash \mathsf{undefined} : A \\ \mathsf{effect}.\mathsf{plain} = \mathsf{true} \end{gathered}}{\Gamma \vdash f.\mathsf{call}(r, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs}) : B}\ (\textsf{app})
```

Declared by `Verification.ProgramTyping.HasTyWith.app`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.app` (fields: `effect: CallEffects.Effect`).

### `letE`

```math
\frac{\Gamma \vdash a : A \quad A \mathbin{::} \Gamma \vdash b : B}{\Gamma \vdash \mathsf{let}\, a\, \mathsf{in}\, b : B}\ (\textsf{letE})
```

Declared by `Verification.ProgramTyping.HasTyWith.letE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.letE` (fields: none).

### `alloc`

**Allocation.** One object, one fresh location per named field. The field names are distinct, which is what makes the object a map from them. Its own keys are exactly those names, so any bound admitting them holds of it. A field among the stable keys `st` is allocated with a contract admitting only its initial value: the clause states it a view and a stable key (POSITIVE-TYPES.md, "Records"). Such an object holds no array spine. Every allocation of named locations is this one rule: an object literal, a binding's cell and its uninitialized marker, an array object with its spine slot. The clause states each field's storage position (`fs`), the key and contract of a part with the role the claim gives its location, which fits the part's key (`StorageRole.fitsKey`: the array spine's role under `[]`, a field's or a cell's under any other key).

```math
\frac{\begin{gathered} (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts}).\mathsf{Nodup} \qquad \neg\mathsf{hostKey} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \mathsf{Stored}.\mathsf{views}\, \mathsf{fs} = \mathsf{stablePart}\, \mathsf{st}\, \mathsf{false}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}) \\ \mathsf{RefT} \equiv_G \mathsf{refs}\, \mathsf{fs}\, []\, (\mathsf{stablePart}\, \mathsf{st}\, \mathsf{true}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}))\, []\, []\, \mathsf{ks}\, \mathsf{st} \\ \forall K \in \mathsf{ks}. \forall p \in \mathsf{parts}.\, K.\mathsf{admits}\, p.\mathsf{fst} = \mathsf{true} \\ \mathsf{allocBuiltins}_G(\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}) = \mathsf{true} \\ \mathsf{st} = [] \lor \neg\mathsf{arraySpineField} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \forall k \in \mathsf{st}.\, k \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \forall p \in \mathsf{parts}.\, \mathsf{Payload}_G(\mathsf{stored}\, (\mathsf{allocRole}\, \mathsf{fs}\, p.\mathsf{fst}), p.\mathsf{snd}.\mathsf{fst}) \\ \forall p \in \mathsf{parts}.\, (\mathsf{allocRole}\, \mathsf{fs}\, p.\mathsf{fst}).\mathsf{fitsKey}\, p.\mathsf{fst} = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, \mathsf{CallCode}.\mathsf{absent}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts})\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow p.\mathsf{snd}.\mathsf{snd})\, \mathsf{parts}) : \mathsf{RefT}}\ (\textsf{alloc})
```

Declared by `Verification.ProgramTyping.HasTyWith.alloc`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.alloc` (fields: none).

### `allocDict`

**Allocation at a dictionary.** A literal allocated directly at a dictionary type: its fields are the clause's first operand, with no key the model keeps for its prototype, and each field whose key an index's class may admit is at exactly that index's type. The object owns no other key, so each index holds of it, writable ones included, and it lacks each optional field the clause states, which a key added at a writable index's contract keeps (the field at that contract, or none meets it). No own-key bound is stated, since code holding the dictionary may add keys. The clause states each field's and each writable index's role: a named field and a writable optional field state the role of every writable index whose class may admit their key, since one location is granted by both. Each field's stated role fits its key (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts}).\mathsf{Nodup} \qquad \neg\mathsf{protoField} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \neg\mathsf{arraySpineField} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \qquad \neg\mathsf{hostKey} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \mathsf{Stored}.\mathsf{views}\, \mathsf{fs} = \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts} \\ \mathsf{RefT} \equiv_G \mathsf{dict}\, \mathsf{fs}\, []\, []\, \mathsf{ix}\, \mathsf{os}\, []\, []\, \mathsf{cs} \\ \forall p \in \mathsf{parts}. \forall y \in \mathsf{ix} \mathbin{+\!+} \mathsf{cellViews}\, \mathsf{cs}.\, y.\mathsf{fst}.\mathsf{may}\, p.\mathsf{fst} = \mathsf{true} \to p.\mathsf{snd}.\mathsf{fst} = y.\mathsf{snd} \\ \forall o \in \mathsf{os}. \neg o.\mathsf{key} \in \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts} \\ \forall o \in \mathsf{os}. \forall y \in \mathsf{cs}.\, y.\mathsf{fst}.\mathsf{may}\, o.\mathsf{key} = \mathsf{true} \to o.\mathsf{type} = y.\mathsf{snd}.\mathsf{snd} \lor \mathsf{Uninhabited}_G(y.\mathsf{snd}.\mathsf{snd}) \\ \forall f \in \mathsf{fs}. \forall y \in \mathsf{cs}.\, y.\mathsf{fst}.\mathsf{may}\, f.\mathsf{fst} = \mathsf{true} \to f.\mathsf{snd}.\mathsf{fst} = y.\mathsf{snd}.\mathsf{fst} \\ \forall o \in \mathsf{os}.\, o.\mathsf{readonly} = \mathsf{false} \to \forall y \in \mathsf{cs}.\, y.\mathsf{fst}.\mathsf{may}\, o.\mathsf{key} = \mathsf{true} \to o.\mathsf{role} = y.\mathsf{snd}.\mathsf{fst} \\ \forall p \in \mathsf{parts}.\, \mathsf{Payload}_G(\mathsf{stored}\, (\mathsf{allocRole}\, \mathsf{fs}\, p.\mathsf{fst}), p.\mathsf{snd}.\mathsf{fst}) \\ \forall f \in \mathsf{fs}.\, f.\mathsf{snd}.\mathsf{fst}.\mathsf{fitsKey}\, f.\mathsf{fst} = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, \mathsf{CallCode}.\mathsf{absent}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{parts})\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow p.\mathsf{snd}.\mathsf{snd})\, \mathsf{parts}) : \mathsf{RefT}}\ (\textsf{allocDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.allocDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `ProgramCertificates.Rule.alloc`.

### `read`

A named field, of a record or of a dictionary, reads at its contract.

```math
\frac{\Gamma \vdash a : \mathsf{RefT} \quad \mathsf{RefT} \equiv_G c \quad \mathsf{namedMembers}\, c = \mathsf{some}\, (\mathsf{fs}, \mathsf{vs}) \quad (f, s, A) \in \mathsf{fs}}{\Gamma \vdash a.f : A}\ (\textsf{read})
```

Declared by `Verification.ProgramTyping.HasTyWith.read`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.read` (fields: none).

### `readView`

A view field reads at its bound: a capability, never a write permission. A view of `length` is read so where its type excludes a number, so that no array meets it (`lengthExcluded`).

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{RefT} \quad \mathsf{RefT} \equiv_G c \qquad \mathsf{namedMembers}\, c = \mathsf{some}\, (\mathsf{fs}, \mathsf{vs}) \\ (f, A) \in \mathsf{vs} \qquad f \ne \mathsf{lengthKey} \lor \mathsf{lengthExcluded}_G(A) = \mathsf{true} \end{gathered}}{\Gamma \vdash a.f : A}\ (\textsf{readView})
```

Declared by `Verification.ProgramTyping.HasTyWith.readView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readView` (fields: none).

### `lenView`

**`length` through a view.** A view of `length` admits an array, whose `length` is its spine's: the read tests the slot's value, and reads an array's spine length, a number the view's type holds, or any other object's own `length` location.

```math
\frac{\begin{gathered} \Gamma(i) = \mathsf{Ref} \qquad \mathsf{Ref} \equiv_G c \qquad \mathsf{namedMembers}\, c = \mathsf{some}\, (\mathsf{fs}, \mathsf{vs}) \\ (\mathsf{lengthKey}, A) \in \mathsf{vs} \qquad \mathsf{numIn}_G(A) = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{lengthRead}\, i : A}\ (\textsf{lenView})
```

Declared by `Verification.ProgramTyping.HasTyWith.lenView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.lenView` (fields: `slot: Nat`).

### `readProto`

**A read through the prototype.** A key one of the object's key bounds does not admit is not its own, so the read continues at the prototype, which the object holds under the reserved key at `P`; the prototype's field or view for the key gives the type.

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{Ref} \quad \mathsf{Ref} \equiv_G \mathsf{refs}\, \mathsf{fs}\, []\, \mathsf{vs}\, \mathsf{os}\, \mathsf{ms}\, \mathsf{ks}\, \mathsf{st} \qquad K \in \mathsf{ks} \qquad K.\mathsf{admits}\, f = \mathsf{false} \\ (\mathsf{protoField}, P) \in \mathsf{Stored}.\mathsf{views}\, \mathsf{fs} \mathbin{+\!+} \mathsf{vs} \qquad \mathsf{viewOf}_G(P, f) = \mathsf{some}\, A \end{gathered}}{\Gamma \vdash a.f : A}\ (\textsf{readProto})
```

Declared by `Verification.ProgramTyping.HasTyWith.readProto`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readProto` (fields: `proto: ProgramTyping.Ty ι`).

### `readOptional`

An optional field, writable or readonly, reads at its type or, where the object lacks the key, as `undefined`.

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{Ref} \quad \mathsf{Ref} \equiv_G \mathsf{refs}\, \mathsf{fs}\, []\, \mathsf{vs}\, \mathsf{os}\, \mathsf{ms}\, \mathsf{ks}\, \mathsf{st} \\ \{\, \mathsf{key} \mathrel{:=} f, \mathsf{readonly} \mathrel{:=} r, \mathsf{role} \mathrel{:=} s, \mathsf{type} \mathrel{:=} A\, \} \in \mathsf{os} \\ U \equiv_G \mathsf{undefined} \qquad \mathsf{inheritedKey}\, f = \mathsf{false} \end{gathered}}{\Gamma \vdash a.f : A \mid U}\ (\textsf{readOptional})
```

Declared by `Verification.ProgramTyping.HasTyWith.readOptional`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readOptional` (fields: `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `readDict`

A dictionary read may miss even when every present value has type `A`. An index says nothing of a key its class does not admit, so a key is read through one only where its class surely admits it: any string key through a string index, a canonical numeric one ("0", "1.5") through a number index, a symbol key through a symbol index.

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{RefT} \quad \mathsf{RefT} \equiv_G \mathsf{dict}\, \mathsf{fs}\, []\, \mathsf{vs}\, \mathsf{ix}\, \mathsf{os}\, \mathsf{ms}\, \mathsf{ks}\, \mathsf{cs}\, \mathsf{st} \qquad (K, A) \in \mathsf{ix} \\ K.\mathsf{surely}\, f = \mathsf{true} \qquad U \equiv_G \mathsf{undefined} \qquad \mathsf{inheritedKey}\, f = \mathsf{false} \end{gathered}}{\Gamma \vdash a.f : A \mid U}\ (\textsf{readDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.readDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readDict` (fields: `keys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `indexDict`

A computed key of the key clause of a class within the index's reads through it: a string through a string index, a number through a number index or a string one, a symbol through a symbol index.

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{RefT} \quad \mathsf{RefT} \equiv_G \mathsf{dict}\, \mathsf{fs}\, []\, \mathsf{vs}\, \mathsf{ix}\, \mathsf{os}\, \mathsf{ms}\, \mathsf{ks}\, \mathsf{cs}\, \mathsf{st} \\ \Gamma \vdash \mathsf{key} : \mathsf{Kt} \quad \mathsf{Kt} \equiv_G \mathsf{keyClause}(\mathsf{KK}) \qquad \mathsf{KK}.\mathsf{within}\, K = \mathsf{true} \\ (K, A) \in \mathsf{ix} \qquad U \equiv_G \mathsf{undefined} \qquad \mathsf{KK} \ne \mathsf{strings} \end{gathered}}{\Gamma \vdash a[\mathsf{key}] : A \mid U}\ (\textsf{indexDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.indexDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.indexDict` (fields: `keys: IndexKeys`, `keyKeys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `write`

A write of a named field, at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash a : \mathsf{RefT} \quad \mathsf{RefT} \equiv_G \mathsf{refs}\, \mathsf{fs}\, []\, \mathsf{vs}\, \mathsf{os}\, \mathsf{ms}\, \mathsf{ks}\, \mathsf{st} \\ (f, s, A) \in \mathsf{fs} \qquad \Gamma \vdash b : A \quad N \equiv_G \mathsf{null} \qquad \mathsf{Payload}_G(\mathsf{stored}\, s, A) \end{gathered}}{\Gamma \vdash a.f \mathrel{:=} b : N}\ (\textsf{write})
```

Declared by `Verification.ProgramTyping.HasTyWith.write`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.write` (fields: none).

### `arith`

A binary operator needs operand types it answers for, pair by pair (`Operands`), and yields the family of its result kind: no singleton, since the result's value is not typed.

```math
\frac{\Gamma \vdash a : A \quad \Gamma \vdash b : B \quad \mathsf{OperatorTypes}_G(\mathsf{op}, A, B, N)}{\Gamma \vdash \mathsf{arith}(\mathsf{op}, a, b) : N}\ (\textsf{arith})
```

Declared by `Verification.ProgramTyping.HasTyWith.arith`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arith` (fields: none).

### `arrLit`

A literal allocates a spine: one fresh location per element, each under the position's contract of the tuple the spine is claimed at, whose bounds the typed-array length respects.

```math
\frac{\begin{gathered} L \equiv_G \mathsf{list}(T) \qquad T.\mathsf{required}.\mathsf{length} \le \mathsf{xs}.\mathsf{length} \\ T.\mathsf{rest} = \mathsf{none} \to \mathsf{xs}.\mathsf{length} \le T.\mathsf{required}.\mathsf{length} + T.\mathsf{optional}.\mathsf{length} \\ \forall p \in \mathsf{xs}.\mathsf{zipIdx}.\, \mathsf{positionTy}\, T\, p.\mathsf{snd} = \mathsf{some}\, p.\mathsf{fst}.\mathsf{fst} \\ \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall p \in \mathsf{xs}.\, \mathsf{Payload}_G(\mathsf{element}, p.\mathsf{fst}) \end{gathered}}{\Gamma \vdash \mathsf{arrLit}\, (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs}) : L}\ (\textsf{arrLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.arrLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arrLit` (fields: none).

### `elem`

A required position, named by a literal index, reads at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash a : L \quad L \equiv_G \mathsf{list}(T) \qquad \Gamma \vdash i : I \quad I \equiv_G \mathsf{numLit}(b) \\ \mathsf{indexOfBits}\, b = \mathsf{some}\, k \qquad T.\mathsf{required}(k) = A \end{gathered}}{\Gamma \vdash a[i] : A}\ (\textsf{elem})
```

Declared by `Verification.ProgramTyping.HasTyWith.elem`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elem` (fields: none).

### `elemOpt`

An optional or rest position, named by a literal index, reads at its contract or `undefined`: it may be a hole or past the end.

```math
\frac{\begin{gathered} \Gamma \vdash a : L \quad L \equiv_G \mathsf{list}(T) \qquad \Gamma \vdash i : I \quad I \equiv_G \mathsf{numLit}(b) \qquad \mathsf{indexOfBits}\, b = \mathsf{some}\, k \\ T.\mathsf{required}(k) = \mathsf{none} \qquad \mathsf{positionTy}\, T\, k = \mathsf{some}\, A \qquad U \equiv_G \mathsf{undefined} \end{gathered}}{\Gamma \vdash a[i] : A \mid U}\ (\textsf{elemOpt})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemOpt`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemOpt` (fields: `undef: ProgramTyping.Ty ι`).

### `elemAny`

Any numeric index into a homogeneous array reads an element or `undefined`; no index is in bounds by type alone.

```math
\frac{\begin{gathered} \Gamma \vdash a : L \\ L \equiv_G \mathsf{list}(\{\, \mathsf{required} \mathrel{:=} [], \mathsf{optional} \mathrel{:=} [], \mathsf{rest} \mathrel{:=} \mathsf{some}\, E, \mathsf{readonly} \mathrel{:=} \mathsf{ro}, \mathsf{presence} \mathrel{:=} \mathsf{presence}\, \}) \\ \Gamma \vdash i : I \quad \mathsf{Answers}_G(I, \mathsf{isNum}) = \mathsf{true} \qquad U \equiv_G \mathsf{undefined} \end{gathered}}{\Gamma \vdash a[i] : E \mid U}\ (\textsf{elemAny})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemAny`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemAny` (fields: `undef: ProgramTyping.Ty ι`).

### `setElem`

A write at a literal index into a position the contract names keeps the contract: into the element's location, or a fresh one the spine records. The index is at most the required length, so the write is in bounds or appends at the end: it never leaves a hole, and the spine stays dense.

```math
\frac{\begin{gathered} \Gamma \vdash a : L \quad L \equiv_G \mathsf{list}(T) \qquad \Gamma \vdash i : I \quad I \equiv_G \mathsf{numLit}(b) \\ \mathsf{indexOfBits}\, b = \mathsf{some}\, k \qquad \mathsf{positionTy}\, T\, k = \mathsf{some}\, A \qquad k \le T.\mathsf{required}.\mathsf{length} \\ T.\mathsf{readonly} = \mathsf{false} \qquad \Gamma \vdash v : A \qquad \mathsf{Payload}_G(\mathsf{element}, A) \end{gathered}}{\Gamma \vdash a[i] \mathrel{:=} v : L}\ (\textsf{setElem})
```

Declared by `Verification.ProgramTyping.HasTyWith.setElem`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.setElem` (fields: none).

### `len`

```math
\frac{\Gamma \vdash a : L \quad L \equiv_G \mathsf{list}(T) \quad N \equiv_G \mathsf{number}}{\Gamma \vdash \mathsf{len}(a) : N}\ (\textsf{len})
```

Declared by `Verification.ProgramTyping.HasTyWith.len`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.len` (fields: none).

### `lenStr`

A string's own `length` is a number.

```math
\frac{\Gamma \vdash a : S \quad \mathsf{Answers}_G(S, \mathsf{isStr}) = \mathsf{true} \quad N \equiv_G \mathsf{number}}{\Gamma \vdash \mathsf{len}(a) : N}\ (\textsf{lenStr})
```

Declared by `Verification.ProgramTyping.HasTyWith.lenStr`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.lenStr` (fields: none).

### `elemStr`

A string read at any numeric index is a string, or `undefined` past its end or at a key that is not an index.

```math
\frac{\begin{gathered} \Gamma \vdash a : S \quad \mathsf{Answers}_G(S, \mathsf{isStr}) = \mathsf{true} \\ \Gamma \vdash i : I \quad \mathsf{Answers}_G(I, \mathsf{isNum}) = \mathsf{true} \qquad T \equiv_G \mathsf{string} \qquad U \equiv_G \mathsf{undefined} \end{gathered}}{\Gamma \vdash a[i] : T \mid U}\ (\textsf{elemStr})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemStr`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemStr` (fields: `str: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `test`

A tag test whose answer the operand's type does not settle is still a Boolean: its type holds both literals.

```math
\frac{\Gamma \vdash a : A \quad \mathsf{boolLit}(\mathsf{true}) \in \mathsf{expand}_G(B) \quad \mathsf{boolLit}(\mathsf{false}) \in \mathsf{expand}_G(B)}{\Gamma \vdash \mathsf{test}(k, a) : B}\ (\textsf{test})
```

Declared by `Verification.ProgramTyping.HasTyWith.test`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.test` (fields: none).

### `ifBool`

```math
\frac{\Gamma \vdash c : C \quad \mathsf{Answers}_G(C, \mathsf{isBool}) = \mathsf{true} \quad \Gamma \vdash t : A \quad \Gamma \vdash e : A}{\Gamma \vdash \mathsf{if}\, c\, \mathsf{then}\, t\, \mathsf{else}\, e : A}\ (\textsf{ifBool})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifBool`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifBool` (fields: none).

### `ifKnown`

The condition still evaluates; its singleton type selects the reachable arm.

```math
\frac{\Gamma \vdash c : C \quad C \equiv_G \mathsf{boolLit}(q) \quad \Gamma \vdash \mathsf{if}\, q = \mathsf{true}\, \mathsf{then}\, t\, \mathsf{else}\, e : A}{\Gamma \vdash \mathsf{if}\, c\, \mathsf{then}\, t\, \mathsf{else}\, e : A}\ (\textsf{ifKnown})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifKnown`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifKnown` (fields: `answer: Bool`).

### `ifBoolVar`

```math
\frac{\begin{gathered} \Gamma(i) = C \qquad \mathsf{Answers}_G(C, \mathsf{isBool}) = \mathsf{true} \qquad T \equiv_G \mathsf{boolLit}(\mathsf{true}) \\ F \equiv_G \mathsf{boolLit}(\mathsf{false}) \qquad \Gamma[i \mapsto T] \vdash t : A \qquad \Gamma[i \mapsto F] \vdash e : A \end{gathered}}{\Gamma \vdash \mathsf{if}\, \mathsf{var}(i)\, \mathsf{then}\, t\, \mathsf{else}\, e : A}\ (\textsf{ifBoolVar})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifBoolVar`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifBoolVar` (fields: `trueType: ProgramTyping.Ty ι`, `falseType: ProgramTyping.Ty ι`).

### `ifTag`

```math
\frac{\Gamma(i) = A \quad \mathsf{Answers}_G(A, \mathsf{tag}) = q \quad q = \mathsf{true} \to \Gamma \vdash u : B \quad q = \mathsf{false} \to \Gamma \vdash e : B}{\Gamma \vdash \mathsf{if}\, \mathsf{test}(\mathsf{tag}, \mathsf{var}(i))\, \mathsf{then}\, u\, \mathsf{else}\, e : B}\ (\textsf{ifTag})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifTag`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `ProgramCertificates.Rule.ifTrue` / `Rule.ifFalse`.

### `unionVar`

Eliminate a finite union in one immutable environment slot. Every member must establish the same term and result, without changing other bindings. A tag set's members are its elements' labels (`members`).

```math
\frac{\Gamma(i) = C \quad \forall a \in \mathsf{members}_G(C.)\, \Gamma[i \mapsto [a]] \vdash t : A}{\Gamma \vdash t : A}\ (\textsf{unionVar})
```

Declared by `Verification.ProgramTyping.HasTyWith.unionVar`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.unionVar` (fields: `slot: Nat`).

### `arrParts`

**A literal with spreads.** `[a, ...s, b]` allocates a fresh spine of its parts' values in order: each plain part at the element type `E`, each spread the elements of the spine it evaluates to, read where it is written, which spread into `E`. The spine's length is not known, so its contract is `E` at every position.

```math
\frac{\begin{gathered} \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \forall p \in \mathsf{parts}.\, \mathsf{if}\, p.\mathsf{fst} = \mathsf{true}\, \mathsf{then}\, \mathsf{SpreadsInto}_G(p.\mathsf{snd}.\mathsf{fst}, E)\, \mathsf{else}\, p.\mathsf{snd}.\mathsf{fst} = E \\ T \equiv_G \mathsf{list}(\{\, \mathsf{required} \mathrel{:=} [], \mathsf{optional} \mathrel{:=} [], \mathsf{rest} \mathrel{:=} \mathsf{some}\, E, \mathsf{readonly} \mathrel{:=} \mathsf{ro}, \mathsf{presence} \mathrel{:=} \mathsf{presence}\, \}) \\ \mathsf{Payload}_G(\mathsf{element}, E) \end{gathered}}{\Gamma \vdash \mathsf{arrLit}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow \mathsf{spreadTerm}\, (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{snd}))\, \mathsf{parts}) : T}\ (\textsf{arrParts})
```

Declared by `Verification.ProgramTyping.HasTyWith.arrParts`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arrParts` (fields: `elem: ProgramTyping.Ty ι`, `spreads: List Bool`).

### `callRest`

**A variadic call.** The fixed actuals meet the selected signature's parameters, less trailing ones `Us` the call omits, each admitting `undefined`, and a call that omits a fixed position writes nothing further. The further parts fit the rest (`RestParts`): with a spread, each part is at the element rest's element or spreads into it; without one, the parts are at the positions of the rest's tuple contract. The signature may be a function's or a callable object's.

```math
\frac{\begin{gathered} \Gamma \vdash f : F \\ \{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rt}, \mathsf{arguments} \mathrel{:=} (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs} \mathbin{+\!+} \mathsf{Us}, P), \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} \mathsf{effect}\, \} \in \mathsf{restSigs}_G(F) \\ \Gamma \vdash r : \mathsf{Rt} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \forall A \in \mathsf{Us}.\, \Gamma \vdash \mathsf{undefined} : A \\ \mathsf{Us} = [] \lor \mathsf{parts} = [] \qquad \forall p \in \mathsf{parts}.\, \Gamma \vdash p.\mathsf{snd}.\mathsf{snd} : p.\mathsf{snd}.\mathsf{fst} \\ \mathsf{RestParts}_G(P, \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{fst}))\, \mathsf{parts}) \qquad \mathsf{effect}.\mathsf{plain} = \mathsf{true} \end{gathered}}{\Gamma \vdash f.\mathsf{call}(r, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs} \mathbin{+\!+} \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, p \Rightarrow \mathsf{spreadTerm}\, (p.\mathsf{fst}, p.\mathsf{snd}.\mathsf{snd}))\, \mathsf{parts}) : B}\ (\textsf{callRest})
```

Declared by `Verification.ProgramTyping.HasTyWith.callRest`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callRest` (fields: `effect: CallEffects.Effect`, `fixed: Nat`, `omitted: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι`).

### `callPacked`

**A spread of a packed value.** A call at a variadic signature whose rest admits a packed binder `t`'s argument lists, after its fixed actuals, spreads the spine of a value of `t`, or of a meet row of it: its elements are one of `t`'s lists.

```math
\frac{\begin{gathered} \Gamma \vdash f : F \\ \{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rt}, \mathsf{arguments} \mathrel{:=} (\mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{fst}\, \mathsf{xs}, P), \mathsf{result} \mathrel{:=} B, \mathsf{effect} \mathrel{:=} \mathsf{effect}\, \} \in \mathsf{restSigs}_G(F) \\ t \in P \qquad \Gamma \vdash r : \mathsf{Rt} \qquad \forall p \in \mathsf{xs}.\, \Gamma \vdash p.\mathsf{snd} : p.\mathsf{fst} \qquad \Gamma \vdash a : A \qquad \mathsf{PackedBy}_G(A, t) \\ \mathsf{effect}.\mathsf{plain} = \mathsf{true} \end{gathered}}{\Gamma \vdash f.\mathsf{call}(r, \mathsf{List}.\mathsf{map}\, \mathsf{Prod}.\mathsf{snd}\, \mathsf{xs} \mathbin{+\!+} [(\mathsf{readAt}\, \mathsf{arraySpineField}\, a).\mathsf{spread}]) : B}\ (\textsf{callPacked})
```

Declared by `Verification.ProgramTyping.HasTyWith.callPacked`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callPacked` (fields: `effect: CallEffects.Effect`, `fixed: Nat`, `packed: ι`, `rest: ProgramTyping.Ty ι`).

### `bindE`

**A bound function.** `.bind` saved its target, receiver and prefix in slots; allocation stores those values, as they are, in a forwarding descriptor with no fields. The result takes the positions the target's selected signatures have after the prefix, with any receiver: the one it is later called with is dropped for the saved one. Each keeps its effect, a promise about a parameter past the prefix shifted onto the positions left.

```math
\frac{\begin{gathered} \Gamma(t) = T \qquad \Gamma(r) = \mathsf{Rt} \qquad \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, x \Rightarrow \Gamma[x]?)\, \mathsf{slots} = \mathsf{List}.\mathsf{map}\, \mathsf{some}\, \mathsf{Ps} \qquad L \ne [] \\ \forall a \in L. \exists s, s \in \mathsf{callSigs}_G(T) \land s.\mathsf{receiver} = \mathsf{Rt} \land s.\mathsf{arguments} = \mathsf{Ps} \mathbin{+\!+} a.\mathsf{arguments} \land s.\mathsf{result} = a.\mathsf{result} \land \mathsf{Effect}.\mathsf{keeps}\, \mathsf{slots}.\mathsf{length}\, s.\mathsf{effect} = \mathsf{true} \land \mathsf{Effect}.\mathsf{drop}\, \mathsf{slots}.\mathsf{length}\, s.\mathsf{effect} = a.\mathsf{effect} \\ F \equiv_G \mathsf{arrs}(L) \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{bound}\, (\mathsf{var}\, t)\, (\mathsf{var}\, r)\, (\mathsf{List}.\mathsf{map}\, \mathsf{var}\, \mathsf{slots}))\, []\, [] : F}\ (\textsf{bindE})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindE` (fields: none).

### `bindRestE`

**A bound variadic function.** As `bindE`, for a variadic signature of the target whose rest is an element rest: the prefix takes its first fixed positions, and past them the element; the result is the positions left, then the rest, at any receiver.

```math
\frac{\begin{gathered} \Gamma(t) = T \\ \{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rt}, \mathsf{arguments} \mathrel{:=} (\mathsf{Ps}, E), \mathsf{result} \mathrel{:=} R, \mathsf{effect} \mathrel{:=} \mathsf{effect}\, \} \in \mathsf{restSigs}_G(T) \\ \mathsf{restElem}_G(E) = \mathsf{some}\, \mathsf{El} \qquad \Gamma(r) = \mathsf{Rt} \\ \mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, x \Rightarrow \Gamma[x]?)\, \mathsf{slots} = \mathsf{List}.\mathsf{map}\, \mathsf{some}\, \mathsf{Qs} \\ \mathsf{Qs} = \mathsf{List}.\mathsf{take}\, \mathsf{slots}.\mathsf{length}\, \mathsf{Ps} \mathbin{+\!+} \mathsf{List}.\mathsf{replicate}\, (\mathsf{slots}.\mathsf{length} - \mathsf{Ps}.\mathsf{length})\, \mathsf{El} \\ \mathsf{Effect}.\mathsf{keeps}\, \mathsf{slots}.\mathsf{length}\, \mathsf{effect} = \mathsf{true} \\ F \equiv_G \mathsf{arrs}([]; [\{\, \mathsf{receiver} \mathrel{:=} \mathsf{Rc}, \mathsf{arguments} \mathrel{:=} (\mathsf{List}.\mathsf{drop}\, \mathsf{slots}.\mathsf{length}\, \mathsf{Ps}, E), \mathsf{result} \mathrel{:=} R, \mathsf{effect} \mathrel{:=} \mathsf{Effect}.\mathsf{drop}\, \mathsf{slots}.\mathsf{length}\, \mathsf{effect}\, \}]) \end{gathered}}{\Gamma \vdash \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{bound}\, (\mathsf{var}\, t)\, (\mathsf{var}\, r)\, (\mathsf{List}.\mathsf{map}\, \mathsf{var}\, \mathsf{slots}))\, []\, [] : F}\ (\textsf{bindRestE})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindRestE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindRestE` (fields: none).

### `bindMember`

**A member bound to its host.** The member is read from the object in a slot, before anything else runs, and bound to that same object: the bound function meets the member's signatures whatever receiver it is later given, and each fixed or variadic signature one of them covers. The host's type is within each type the member's host must meet, by checked proofs. This is how a method call `o.m(args)` keeps JavaScript's order, reading the member before the actuals, while the member's contract stays host-relative.

```math
\frac{\begin{gathered} \Gamma(i) = O \qquad \mathsf{memberOf}_G(O, k) = \mathsf{some}\, m \qquad F \equiv_G \mathsf{arrs}(L; S) \\ \forall q \in L. \exists c, c \in m.\mathsf{calls} \land \mathsf{CoveredCall}_G(q, c) \\ \forall s \in S. \exists c, c \in m.\mathsf{rests} \land \mathsf{CoveredRest}_G(s, c) \\ \forall T \in m.\mathsf{receivers}. \exists p, \mathsf{check}_G(O, T, p) = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{let}\, \mathsf{var}(i).k\, \mathsf{in}\, \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{bound}\, (\mathsf{var}\, 0)\, (\mathsf{var}\, (i + 1))\, [])\, []\, [] : F}\ (\textsf{bindMember})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindMember`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindMember` (fields: `proofs: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι)`, `rests: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι)`, `receivers: List (PositiveCertificates.SubtypeChoices ι)`).

### `bindScheme`

**A member bound to its host, at its quantified signatures.** As `bindMember`, the member is read from the object in a slot and bound to that same object; a generic method's signatures are a scheme the bound function meets, whatever receiver it is later given. A call names its instance below the scheme.

```math
\frac{\Gamma(i) = O \quad \mathsf{memberOf}_G(O, k) = \mathsf{some}\, m \quad F \in m.\mathsf{schemes} \quad \mathsf{expand}_G(F) = []}{\Gamma \vdash \mathsf{let}\, \mathsf{var}(i).k\, \mathsf{in}\, \mathsf{makeAt}\, (\mathsf{CallCode}.\mathsf{bound}\, (\mathsf{var}\, 0)\, (\mathsf{var}\, (i + 1))\, [])\, []\, [] : F}\ (\textsf{bindScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `ProgramCertificates.Rule.bindMember`.

### `throw`

`throw a` has every type: it never produces a value, and a throw is an outcome safety admits. Its operand runs first and must produce a JavaScript value.

```math
\frac{\mathsf{SourceValues}_G(A) \quad \Gamma \vdash a : A}{\Gamma \vdash \mathsf{throw}\, a : B}\ (\textsf{throw})
```

Declared by `Verification.ProgramTyping.HasTyWith.throw`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.throw` (fields: none).

### `merge`

**An allocation from parts.** The accumulator, then the source; the result is what `MergeOkWith` states each pair of their clauses gives under certified covariant field subtyping: a fresh plain object holding the accumulator's own fields and, over them, the own enumerable data properties the source has when it is copied, less the dropped keys (`ObjectMerge.merge_values_safe_with`).

```math
\frac{\begin{gathered} \Gamma \vdash a : A \qquad \Gamma \vdash b : B \qquad \forall e \in \mathsf{subs}.\, e.\mathsf{fst} \mathrel{<:} e.\mathsf{snd}.\mathsf{fst}\, (\mathsf{by}\, e.\mathsf{snd}.\mathsf{snd}) \\ \mathsf{MergeOkWith}\, (\mathsf{subIn}\, (\mathsf{List}.\mathsf{map}\, (\mathsf{fun}\, e \Rightarrow (e.\mathsf{fst}, e.\mathsf{snd}.\mathsf{fst}))\, \mathsf{subs}))\, G\, d\, A\, B\, R = \mathsf{true} \end{gathered}}{\Gamma \vdash \mathsf{merge}(d, a, b) : R}\ (\textsf{merge})
```

Declared by `Verification.ProgramTyping.HasTyWith.merge`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.merge` (fields: `subs: optParam (List (ProgramTyping.Ty ι × ProgramTyping.Ty ι × PositiveCertificates.SubtypeChoices ι)) []`).

### `makeKey`

**An allocation at a computed key.** The key, then the initializer; the result is the one-key object `KeyedOk` states each clause of the key's type gives: the one field a literal key names, or the dictionary over the class of a family's keys, writable at the initializer's type (`ComputedKey.keyed_values_safe`).

```math
\frac{\Gamma \vdash k : K \quad \Gamma \vdash a : A \quad \mathsf{KeyedOk}_G(K, A, R) = \mathsf{true} \quad \mathsf{Payload}_G(\mathsf{stored}\, \mathsf{field}, A)}{\Gamma \vdash k.\mathsf{makeKey}\, a : R}\ (\textsf{makeKey})
```

Declared by `Verification.ProgramTyping.HasTyWith.makeKey`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.makeKey` (fields: none).

### `sub`

```math
\frac{\Gamma \vdash t : A \quad A \mathrel{<:} B\, (\mathsf{by}\, \mathsf{cert})}{\Gamma \vdash t : B}\ (\textsf{sub})
```

Declared by `Verification.ProgramTyping.HasTyWith.sub`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.sub` (fields: `proof: PositiveCertificates.SubtypeChoices ι`).
<!-- end generated: typing-rules -->

## Derivation certificate rules

All constructors of `Verification.ProgramCertificates.Rule` accepted in derivation trees (`checkTreeUsing_sound`).

<!-- generated: evidence-rules -->
| Certificate (`Rule`) | Fields | Typing rule / justification |
| --- | --- | --- |
| `var` | — | [`var`](#var) |
| `nul` | — | [`nul`](#nul) |
| `undef` | — | [`undef`](#undef) |
| `tru` | — | [`tru`](#tru) |
| `fls` | — | [`fls`](#fls) |
| `truLit` | — | [`truLit`](#trulit) |
| `flsLit` | — | [`flsLit`](#flslit) |
| `numLit` | — | [`numLit`](#numlit) |
| `num` | — | [`num`](#num) |
| `strLit` | — | [`strLit`](#strlit) |
| `str` | — | [`str`](#str) |
| `bigintLit` | — | [`bigintLit`](#bigintlit) |
| `bigint` | — | [`bigint`](#bigint) |
| `funGraph` | `arrays: List (ProgramTyping.Ty ι)` | [`funGraph`](#fungraph) |
| `funGraphSelf` | — | [`funGraphSelf`](#fungraphself) |
| `ctorScheme` | `undef: ProgramTyping.Ty ι` | [`ctorScheme`](#ctorscheme) |
| `ctorGraph` | `undef: ProgramTyping.Ty ι` | [`ctorGraph`](#ctorgraph) |
| `callableGraph` | `arrays: List (ProgramTyping.Ty ι)` | [`callableGraph`](#callablegraph) |
| `app` | `effect: CallEffects.Effect` | [`app`](#app) |
| `letE` | — | [`letE`](#lete) |
| `alloc` | — | [`alloc`](#alloc) |
| `read` | — | [`read`](#read) |
| `readView` | — | [`readView`](#readview) |
| `write` | — | [`write`](#write) |
| `arith` | — | [`arith`](#arith) |
| `test` | — | [`test`](#test) |
| `readDict` | `keys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι` | [`readDict`](#readdict) |
| `indexDict` | `keys: IndexKeys`, `keyKeys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι` | [`indexDict`](#indexdict) |
| `readOptional` | `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι` | [`readOptional`](#readoptional) |
| `readProto` | `proto: ProgramTyping.Ty ι` | [`readProto`](#readproto) |
| `arrLit` | — | [`arrLit`](#arrlit) |
| `elem` | — | [`elem`](#elem) |
| `setElem` | — | [`setElem`](#setelem) |
| `len` | — | [`len`](#len) |
| `lenStr` | — | [`lenStr`](#lenstr) |
| `elemStr` | `str: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι` | [`elemStr`](#elemstr) |
| `elemOpt` | `undef: ProgramTyping.Ty ι` | [`elemOpt`](#elemopt) |
| `elemAny` | `undef: ProgramTyping.Ty ι` | [`elemAny`](#elemany) |
| `ifBool` | — | [`ifBool`](#ifbool) |
| `ifTrue` | — | [`ifTag`](#iftag) (recorded answer) |
| `ifFalse` | — | [`ifTag`](#iftag) (recorded answer) |
| `ifKnown` | `answer: Bool` | [`ifKnown`](#ifknown) |
| `ifBoolVar` | `trueType: ProgramTyping.Ty ι`, `falseType: ProgramTyping.Ty ι` | [`ifBoolVar`](#ifboolvar) |
| `unionVar` | `slot: Nat` | [`unionVar`](#unionvar) |
| `callCallable` | `effect: CallEffects.Effect` | [`callCallable`](#callcallable) |
| `readCallable` | — | [`readCallable`](#readcallable) |
| `readBagView` | — | [`readBagView`](#readbagview) |
| `writeCallable` | — | [`writeCallable`](#writecallable) |
| `arrParts` | `elem: ProgramTyping.Ty ι`, `spreads: List Bool` | [`arrParts`](#arrparts) |
| `callRest` | `effect: CallEffects.Effect`, `fixed: Nat`, `omitted: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι` | [`callRest`](#callrest) |
| `callPacked` | `effect: CallEffects.Effect`, `fixed: Nat`, `packed: ι`, `rest: ProgramTyping.Ty ι` | [`callPacked`](#callpacked) |
| `bindE` | — | [`bindE`](#binde) |
| `bindRestE` | — | [`bindRestE`](#bindreste) |
| `bindMember` | `proofs: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι)`, `rests: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι)`, `receivers: List (PositiveCertificates.SubtypeChoices ι)` | [`bindMember`](#bindmember) |
| `construct` | `effect: CallEffects.Effect` | [`construct`](#construct) |
| `constructRest` | `fixed: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι` | [`constructRest`](#constructrest) |
| `sub` | `proof: PositiveCertificates.SubtypeChoices ι` | [`sub`](#sub) |
| `throw` | — | [`throw`](#throw) |
| `merge` | `subs: optParam (List (ProgramTyping.Ty ι × ProgramTyping.Ty ι × PositiveCertificates.SubtypeChoices ι)) []` | [`merge`](#merge) |
| `makeKey` | — | [`makeKey`](#makekey) |
| `lenView` | `slot: Nat` | [`lenView`](#lenview) |
| `readSummary` | `index: Nat` | derived (`readSummary_sound` via [`unionVar`](#unionvar) + [`readView`](#readview) + [`sub`](#sub)) |
<!-- end generated: evidence-rules -->

## Arrow subtyping rules

All constructors of `Verification.PositiveRules.CallArrow`, paired with their executable certificates in `Verification.PositiveCertificates.ArrowCert`. Write $`L; S \vdash_R q`$ for `CallArrow compat elem R L S q`.

<!-- generated: arrow-rules -->
### `emptyRecv`

```math
\frac{q.\mathsf{receiver} = []}{L; S \vdash_R q}\ (\textsf{emptyRecv})
```

Declared by `Verification.PositiveRules.CallArrow.emptyRecv`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.emptyRecv` (fields: none).

### `empty`

```math
\frac{[] \in q.\mathsf{arguments}}{L; S \vdash_R q}\ (\textsf{empty})
```

Declared by `Verification.PositiveRules.CallArrow.empty`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.empty` (fields: none).

### `source`

```math
\frac{\begin{gathered} p \in L \qquad R\, q.\mathsf{receiver}\, p.\mathsf{receiver} \qquad \mathsf{Domains}_R(q.\mathsf{arguments}, p.\mathsf{arguments}) \\ p.\mathsf{result} = [] \lor R\, p.\mathsf{result}\, q.\mathsf{result} \qquad p.\mathsf{effect}.\mathsf{covers}\, q.\mathsf{effect} = \mathsf{true} \\ \forall (\mathsf{pe} : \mathsf{PolyEffect}), p.\mathsf{effect}.\mathsf{poly} = \mathsf{some}\, \mathsf{pe} \to \forall c \in \mathsf{pe}.\mathsf{callbacks}.\, q.\mathsf{arguments}[c.\mathsf{param}]? = p.\mathsf{arguments}[c.\mathsf{param}]? \end{gathered}}{L; S \vdash_R q}\ (\textsf{source})
```

Declared by `Verification.PositiveRules.CallArrow.source`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.source` (fields: `p: CallEffects.Arrow (List ι)`).

### `rest`

```math
\frac{s \in S \quad \mathsf{RestFixed}_R(s, q) \quad q.\mathsf{effect}.\mathsf{poly} = \mathsf{none}}{L; S \vdash_R q}\ (\textsf{rest})
```

Declared by `Verification.PositiveRules.CallArrow.rest`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.rest` (fields: `s: CallEffects.RestArrow (List ι)`).

### `union`

```math
\frac{\begin{gathered} q.\mathsf{arguments} = \mathsf{pre} \mathbin{+\!+} (a \mathbin{+\!+} b) \mathbin{::} \mathsf{suffix} \qquad q.\mathsf{effect}.\mathsf{poly} = \mathsf{none} \\ L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} q.\mathsf{receiver}, \mathsf{arguments} \mathrel{:=} \mathsf{pre} \mathbin{+\!+} a \mathbin{::} \mathsf{suffix}, \mathsf{result} \mathrel{:=} q.\mathsf{result}, \mathsf{effect} \mathrel{:=} q.\mathsf{effect}\, \} \\ L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} q.\mathsf{receiver}, \mathsf{arguments} \mathrel{:=} \mathsf{pre} \mathbin{+\!+} b \mathbin{::} \mathsf{suffix}, \mathsf{result} \mathrel{:=} q.\mathsf{result}, \mathsf{effect} \mathrel{:=} q.\mathsf{effect}\, \} \end{gathered}}{L; S \vdash_R q}\ (\textsf{union})
```

Declared by `Verification.PositiveRules.CallArrow.union`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.union` (fields: `pre: List (List ι)`, `a: List ι`, `b: List ι`, `suffix: List (List ι)`, `left: PositiveCertificates.ArrowCert ι`, `right: PositiveCertificates.ArrowCert ι`).

### `recvUnion`

```math
\frac{\begin{gathered} q.\mathsf{receiver} = a \mathbin{+\!+} b \\ L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} a, \mathsf{arguments} \mathrel{:=} q.\mathsf{arguments}, \mathsf{result} \mathrel{:=} q.\mathsf{result}, \mathsf{effect} \mathrel{:=} q.\mathsf{effect}\, \} \\ L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} b, \mathsf{arguments} \mathrel{:=} q.\mathsf{arguments}, \mathsf{result} \mathrel{:=} q.\mathsf{result}, \mathsf{effect} \mathrel{:=} q.\mathsf{effect}\, \} \end{gathered}}{L; S \vdash_R q}\ (\textsf{recvUnion})
```

Declared by `Verification.PositiveRules.CallArrow.recvUnion`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.recvUnion` (fields: `a: List ι`, `b: List ι`, `left: PositiveCertificates.ArrowCert ι`, `right: PositiveCertificates.ArrowCert ι`).

### `combine`

```math
\frac{\begin{gathered} L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} q.\mathsf{receiver}, \mathsf{arguments} \mathrel{:=} q.\mathsf{arguments}, \mathsf{result} \mathrel{:=} b, \mathsf{effect} \mathrel{:=} e\, \} \\ L; S \vdash_R \{\, \mathsf{receiver} \mathrel{:=} q.\mathsf{receiver}, \mathsf{arguments} \mathrel{:=} q.\mathsf{arguments}, \mathsf{result} \mathrel{:=} b', \mathsf{effect} \mathrel{:=} e'\, \} \\ \forall i \in b. \forall k \in b'.\, \mathsf{compat}\, i\, k = \mathsf{true} \to R\, [i]\, q.\mathsf{result} \qquad e.\mathsf{sameResult}\, e' = \mathsf{true} \\ e.\mathsf{meetCovers}\, e'\, q.\mathsf{effect} = \mathsf{true} \end{gathered}}{L; S \vdash_R q}\ (\textsf{combine})
```

Declared by `Verification.PositiveRules.CallArrow.combine`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.combine` (fields: `b: List ι`, `b': List ι`, `effect: CallEffects.Effect`, `other: CallEffects.Effect`, `left: PositiveCertificates.ArrowCert ι`, `right: PositiveCertificates.ArrowCert ι`).
<!-- end generated: arrow-rules -->

## Heap step evidence rules

All constructors of `Verification.HeapExpressionRules.StepEvidence`, checked by `HeapExpressionRules.Checker` (`Checker.sound`).

<!-- generated: step-evidence-rules -->
### `ordinary`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.ordinary`
- **Fields:** `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `pure`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.pure`
- **Fields:** `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `reading`

Inspections (`Purity.inspectTerm`: reads, tests, arithmetic and allocations of evaluated operands): the ordinary derivation, and every fact of the heap kept, since an inspection only extends the heap.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.reading`
- **Fields:** `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `created`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.created`
- **Fields:** `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `typedRead`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.typedRead`
- **Fields:** `slot: Nat`, `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `observedRead`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.observedRead`
- **Fields:** `slot: Nat`, `contents: ValueSets.ValueSet`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `slicedRead`

A read of a location whose contents answer `tag` with `answer`: the ordinary read at the location's contract (`proof`), whose slice by that answer is below the claim (`sub`, or a slice no subtype proof is needed for, `Array.isArray`'s).

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.slicedRead`
- **Fields:** `tag: Tag`, `answer: Bool`, `slot: Nat`, `proof: ProgramCertificates.Evidence ι`, `sub: PositiveCertificates.SubtypeChoices ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `knownValue`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.knownValue`
- **Fields:** `slot: Nat`, `contents: ValueSets.ValueSet`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `linkedRead`

A read of `slot`'s field where a read link says the field holds the value of `value` (HOST-FAMILIES.md, "Linked reads"): the read gives that value, at its type, below the claim by `sub`.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.linkedRead`
- **Fields:** `slot: Nat`, `value: Nat`, `sub: PositiveCertificates.SubtypeChoices ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `allocated`

The fields, their slots and their contents are read off the term and the state, so this carries only the ordinary derivation it stands beside.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.allocated`
- **Fields:** `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `written`

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.written`
- **Fields:** `receiver: Nat`, `value: Nat`, `contents: Option ValueSets.ValueSet`, `proof: ProgramCertificates.Evidence ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `boundedWrite`

A write `x.[] := x.[]⟦k ↦ v⟧` of the value in `value` into the spine of the array in `receiver` at the index in `index`, where the knowledge bounds that index by the spine's length (`IndexWrites`, `setElem-bounded`); `sub` takes the value's type to the spine's element type. The base checker accepts none: a layer of `Checker.ordinary` checks it.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.boundedWrite`
- **Fields:** `receiver: Nat`, `index: Nat`, `value: Nat`, `sub: PositiveCertificates.SubtypeChoices ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `boundedRead`

A read `x.[][k]` of the spine of the non-sparse array in `receiver` at an index bounded strictly below the spine's length (`IndexWrites.boundedReadCheck`); `sub` takes the position's element type to the claimed type. The base checker accepts none: `Checker.boundedWrites` checks it.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.boundedRead`
- **Fields:** `receiver: Nat`, `index: Nat`, `sub: PositiveCertificates.SubtypeChoices ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`
<!-- end generated: step-evidence-rules -->

## Step rules (arithmetic, strings, views, library)

All rules of `Verification.ArithmeticRules.rules`, rendered identically to [ARITHMETIC.md](ARITHMETIC.md) and [SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md).

<!-- generated: arithmetic-rules-all -->
### Arithmetic

<!-- Verification.ArithmeticRules.add, proved by Verification.ArithmeticRules.add_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash -M\le a+b\le M}
     {K\vdash r\leftarrow a+b\dashv \mathrm{int}(r),\ r=a+b}
     \ \textsf{Add}\quad a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.sub, proved by Verification.ArithmeticRules.sub_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash -M\le a-b\le M}
     {K\vdash r\leftarrow a-b\dashv \mathrm{int}(r),\ r=a-b}
     \ \textsf{Sub}\quad a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.scale, proved by Verification.ArithmeticRules.scale_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=c\quad K\vdash -M\le c\,a\le M}
     {K\vdash r\leftarrow a\cdot b\dashv \mathrm{int}(r),\ r=c\,a}
     \ \textsf{Scale}\quad a,c:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.shr, proved by Verification.ArithmeticRules.shr_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=d\quad d'=d\bmod 32\quad K\vdash -2^{31}\le a<2^{31}}
     {K\vdash r\leftarrow a\mathbin{\texttt{>>}}b\dashv \mathrm{int}(r),\ 2^{d'}r\le a\le 2^{d'}r+2^{d'}-1}
     \ \textsf{Shr}\quad a,d:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.maskRange, proved by Verification.ArithmeticRules.maskRange_sound -->

```math
\frac{\mathrm{int}(b)\quad K\vdash 0\le b<2^{31}}
     {K\vdash r\leftarrow x\mathbin{\&}b\dashv \mathrm{int}(r),\ 0\le r\le b}
     \ \textsf{Mask}\quad x:\mathit{Num},\ b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.maskBound, proved by Verification.ArithmeticRules.maskBound_sound -->

```math
\frac{\mathrm{int}(b)\quad K\vdash 0\le b}
     {K\vdash r\leftarrow x\mathbin{\&}b\dashv \mathrm{int}(r),\ r\le b}
     \ \textsf{Mask}\quad x:\mathit{Num},\ b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.shl, proved by Verification.ArithmeticRules.shl_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=d\quad d'=d\bmod 32\quad K\vdash -2^{31}\le 2^{d'}a<2^{31}}
     {K\vdash r\leftarrow a\mathbin{\texttt{<<}}b\dashv \mathrm{int}(r),\ r=2^{d'}a}
     \ \textsf{Shl}\quad a,d:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.bitOr, proved by Verification.ArithmeticRules.bitOr_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash 0\le a<2^{31}\quad K\vdash 0\le b<2^{31}}
     {K\vdash r\leftarrow a\mathbin{|}b\dashv \mathrm{int}(r),\ a\le r,\ b\le r,\ r\le a+b}
     \ \textsf{Or}\quad a,b:\mathit{SafeInt}
```


### Strings

<!-- Verification.ArithmeticRules.strLength, proved by Verification.ArithmeticRules.strLength_sound -->

```math
\frac{}
     {K\vdash r\leftarrow s.\mathtt{length}\dashv \mathrm{int}(r),\ r=\mathrm{strLength}(s)}
     \ \textsf{Str-Length}\quad s:\mathit{String}
```

<!-- Verification.ArithmeticRules.strRead, proved by Verification.ArithmeticRules.strRead_sound -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)\quad K\vdash i<2^{32}-1}
     {K\vdash r\leftarrow s[i]\dashv \mathrm{strLength}(r)=1}
     \ \textsf{Str-Read}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.concat, proved by Verification.ArithmeticRules.concat_sound -->

```math
\frac{}
     {K\vdash r\leftarrow s+s'\dashv \mathrm{strLength}(r)=\mathrm{strLength}(s)+\mathrm{strLength}(s')}
     \ \textsf{Concat}\quad s,s':\mathit{String}
```


### Typed-array views

<!-- Verification.ArithmeticRules.viewLength, assumed of %ByteLength% -->

```math
\frac{}
     {K\vdash r\leftarrow b.\mathtt{length}\dashv \mathrm{int}(r),\ r=\mathrm{view}(b)}
     \ \textsf{View-Length}\quad b:\mathit{TypedArray}\quad :\emptyset
```

<!-- Verification.ArithmeticRules.viewRead, assumed of %ByteAt% -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{view}(b)}
     {K\vdash r\leftarrow b[i]\dashv b[i]\doteq r}
     \ \textsf{View-Read}\quad b:\mathit{TypedArray},\ i:\mathit{SafeInt}\quad :\emptyset
```

<!-- Verification.ArithmeticRules.viewWrite, assumed of %ByteSet%, ViewWrite, WriteAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{view}(b)}
     {K\vdash b[i]\leftarrow v\dashv b[i]\doteq\mathrm{conv}_t(v),\ Q_{\ne i}}
     \ \textsf{View-Write}\quad b:\mathit{TypedArray},\ i:\mathit{SafeInt},\ v:\mathit{Num}\quad :\{\mathsf{views}:\mathsf{grow}\}
```

<!-- Verification.ArithmeticRules.viewWriteAny, assumed of %ByteSet%, ViewWrite -->

```math
\frac{}
     {K\vdash b[i]\leftarrow v}
     \ \textsf{View-Write-Any}\quad b:\mathit{TypedArray},\ i,v:\mathit{Num}\quad :\{\mathsf{views}:\mathsf{grow}\}
```


### Library functions

<!-- Verification.ArithmeticRules.charCodeAt, assumed of String.prototype.charCodeAt; the Lean model proves Verification.StringPostconditions.unit_bound, Verification.StringPostconditions.code_unit_safe -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{charCodeAt}(i)\dashv \mathrm{int}(r),\ 0\le r\le 2^{16}-1}
     \ \textsf{Char-Code-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.codePointAt, assumed of String.prototype.codePointAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{codePointAt}(i)\dashv \mathrm{int}(r),\ 0\le r\le \mathtt{0x10FFFF}}
     \ \textsf{Code-Point-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.codePointPair, assumed of String.prototype.codePointAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{codePointAt}(i)\dashv \mathrm{int}(r),\ 2^{16}\le r\Rightarrow i+2\le \mathrm{strLength}(s)}
     \ \textsf{Code-Point-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.indexOf, assumed of String.prototype.indexOf, String.prototype.lastIndexOf; the Lean model proves Verification.StringPostconditions.search_bounds -->

```math
\frac{}
     {K\vdash r\leftarrow s.\mathtt{indexOf}(u),\ s.\mathtt{lastIndexOf}(u)\dashv \mathrm{int}(r),\ -1\le r\le \mathrm{strLength}(s)}
     \ \textsf{Index-Of}\quad s,u:\mathit{String}
```

<!-- Verification.ArithmeticRules.indexOfNonempty, assumed of String.prototype.indexOf, String.prototype.lastIndexOf; the Lean model proves Verification.StringPostconditions.search_bounds -->

```math
\frac{K\vdash 1\le \mathrm{strLength}(u)}
     {K\vdash r\leftarrow s.\mathtt{indexOf}(u),\ s.\mathtt{lastIndexOf}(u)\dashv \mathrm{int}(r),\ r<\mathrm{strLength}(s)}
     \ \textsf{Index-Of}\quad s,u:\mathit{String}
```

<!-- Verification.ArithmeticRules.slice, assumed of String.prototype.slice; the Lean model proves Verification.StringPostconditions.slice_length -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash 0\le a\le b\le \mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{slice}(a, b)\dashv \mathrm{strLength}(r)=b-a}
     \ \textsf{Slice}\quad s:\mathit{String},\ a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.arrayIndexOf, assumed of Array.prototype.indexOf -->

```math
\frac{}
     {K\vdash r\leftarrow \mathit{xs}.\mathtt{indexOf}(v)\dashv \mathrm{int}(r),\ -1\le r<|\mathit{xs}|}
     \ \textsf{Array-Index-Of}\quad \mathit{xs}:\mathit{Array},\ v:\mathit{Value}
```

<!-- Verification.ArithmeticRules.newView, assumed of viewOfLength -->

```math
\frac{K\vdash 0\le n}
     {K\vdash r\leftarrow \mathtt{new}\ C(n)\dashv \mathrm{view}(r)=n}
     \ \textsf{New-View}\quad n:\mathit{Num}
```
<!-- end generated: arithmetic-rules-all -->
