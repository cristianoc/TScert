# Verifier rules reference

Complete, programmatically exported catalog of every rule in TScert. Every section below is generated directly from the Lean kernel declarations (`verifier --export rules catalog`) by [`dev/generated-sections.mts`](../dev/generated-sections.mts) and checked on every test run (`make generate-sections` rewrites it; see [GENERATED-SECTIONS.md](GENERATED-SECTIONS.md)).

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
| Family | Count | Lean declaration | Soundness / trust | CLI filter |
| --- | ---: | --- | --- | --- |
| [Expression typing](#expression-typing-rules) | 63 | `Verification.ProgramTyping.HasTyWith` | `HasTyUsing.sound` | `--rules typing` |
| [Derivation certificates](#derivation-certificate-rules) | 62 | `Verification.ProgramCertificates.Rule` | `checkTreeUsing_sound` | `--rules evidence` |
| [Arrow subtyping](#arrow-subtyping-rules) | 7 | `Verification.PositiveRules.CallArrow` | `checkArrowWith_sound` | `--rules arrow` |
| [Arrow certificates](#arrow-subtyping-rules) | 7 | `Verification.PositiveCertificates.ArrowCert` | `checkArrowWith_sound` | `--rules arrowcert` |
| [Heap step evidence](#heap-step-evidence-rules) | 15 | `Verification.HeapExpressionRules.StepEvidence` | `Checker.sound` | `--rules step` |
| [Arithmetic, string, view & library steps](#step-rules-arithmetic-strings-views-library) | 24 | `Verification.ArithmeticRules.rules` | `rules_sound` / audited native contracts | `--rules arithmetic` |
| [Overload selection & binder inference](#overload-selection-and-binder-inference) | 34 | `Synthesis.*` / `SourceElaboration.{ArityBucket,SignaturePreference}` | Untrusted proposal / lowering selection (checked by `SinglePass`) | `--rules overload` |
| **Total** | **212** | | | `--rules` / `--rule <name>` |
<!-- end generated: rules-overview -->

## Expression typing rules

All constructors of `Verification.ProgramTyping.HasTyWith`, in declaration order. Write $`\Gamma \vdash_G t : A`$ for `HasTyWith G images subtyping Γ t A`, $`T \equiv_G c`$ for `Represents G T c`, and $`A \mathrel{<:_G} B`$ for subtyping in $`G`$.

<!-- generated: typing-rules -->
### `var`

```math
\frac{\Gamma[i] = A}{\Gamma \vdash_G \mathrm{var}(i) \mathrel{:} A}\ (\textsf{var})
```

Declared by `Verification.ProgramTyping.HasTyWith.var`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.var` (fields: none).

### `nul`

```math
\frac{A \equiv_G \mathrm{null}}{\Gamma \vdash_G \mathrm{null} \mathrel{:} A}\ (\textsf{nul})
```

Declared by `Verification.ProgramTyping.HasTyWith.nul`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.nul` (fields: none).

### `undef`

```math
\frac{A \equiv_G \mathrm{undefined}}{\Gamma \vdash_G \mathrm{undefined} \mathrel{:} A}\ (\textsf{undef})
```

Declared by `Verification.ProgramTyping.HasTyWith.undef`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.undef` (fields: none).

### `tru`

```math
\frac{A \equiv_G \mathrm{boolean}}{\Gamma \vdash_G \mathrm{true} \mathrel{:} A}\ (\textsf{tru})
```

Declared by `Verification.ProgramTyping.HasTyWith.tru`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.tru` (fields: none).

### `fls`

```math
\frac{A \equiv_G \mathrm{boolean}}{\Gamma \vdash_G \mathrm{false} \mathrel{:} A}\ (\textsf{fls})
```

Declared by `Verification.ProgramTyping.HasTyWith.fls`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.fls` (fields: none).

### `truLit`

```math
\frac{A \equiv_G \mathrm{boolLit}(\mathrm{true})}{\Gamma \vdash_G \mathrm{true} \mathrel{:} A}\ (\textsf{truLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.truLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.truLit` (fields: none).

### `flsLit`

```math
\frac{A \equiv_G \mathrm{boolLit}(\mathrm{false})}{\Gamma \vdash_G \mathrm{false} \mathrel{:} A}\ (\textsf{flsLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.flsLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.flsLit` (fields: none).

### `numLit`

```math
\frac{A \equiv_G \mathrm{numLit}(b)}{\Gamma \vdash_G \mathrm{num}(b) \mathrel{:} A}\ (\textsf{numLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.numLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.numLit` (fields: none).

### `num`

Every number is a number, as every Boolean is a Boolean. Without this a literal claimed at the family rather than at its own singleton has no rule.

```math
\frac{A \equiv_G \mathrm{number}}{\Gamma \vdash_G \mathrm{num}(b) \mathrel{:} A}\ (\textsf{num})
```

Declared by `Verification.ProgramTyping.HasTyWith.num`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.num` (fields: none).

### `bigintLit`

A bigint, at its own singleton or at the family, as a number is.

```math
\frac{A \equiv_G \mathrm{bigintLit}(i)}{\Gamma \vdash_G \mathrm{bigint}(i) \mathrel{:} A}\ (\textsf{bigintLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.bigintLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bigintLit` (fields: none).

### `bigint`

```math
\frac{A \equiv_G \mathrm{bigint}}{\Gamma \vdash_G \mathrm{bigint}(i) \mathrel{:} A}\ (\textsf{bigint})
```

Declared by `Verification.ProgramTyping.HasTyWith.bigint`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bigint` (fields: none).

### `strLit`

```math
\frac{A \equiv_G \mathrm{strLit}(s)}{\Gamma \vdash_G \mathrm{str}(s) \mathrel{:} A}\ (\textsf{strLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.strLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.strLit` (fields: none).

### `str`

```math
\frac{A \equiv_G \mathrm{string}}{\Gamma \vdash_G \mathrm{str}(s) \mathrel{:} A}\ (\textsf{str})
```

Declared by `Verification.ProgramTyping.HasTyWith.str`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.str` (fields: none).

### `funGraph`

**Graph code.** A function whose body is a control-flow graph, as a function body is: the code meets each signature it offers (`CodeOffers`: each checked by the graph checker, `GraphCodeSpec`; with a rest, from the frame holding the spine of the further actuals), with its captures, slots of this context, at the types the code was checked with. Its kind binds the receivers of every signature it offers (`KindOffers`): sloppy code offers signatures whose receivers are objects.

```math
\frac{\begin{gathered} F \equiv_G \mathrm{arrs}(L,\ S) \qquad \mathrm{KindOffers}_G(\mathrm{kind},\ L,\ S) \\ \mathrm{CodeOffers}_G(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \mathrm{rest},\ L,\ S,\ \mathrm{As}) \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \end{gathered}}{\Gamma \vdash_G \mathrm{fn}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2)))) \mathrel{:} F}\ (\textsf{funGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.funGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.funGraph` (fields: `arrays: List (ProgramTyping.Ty ι)`).

### `funGraphSelf`

**A recursive closure.** Graph code of fixed arity checked from the frame whose slot after its captures is its self entry, the invoked object, at the closure's own type `F` (`graphEntry`): the closure meets `F`, by induction on the level (`offers_self`).

```math
\frac{\begin{gathered} F \equiv_G \mathrm{arrs}(L,\ S) \qquad \mathrm{KindOffers}_G(\mathrm{kind},\ L,\ S) \\ \mathrm{CodeOffers}_G(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}) \mathbin{+\!+} [F],\ \mathrm{false},\ L,\ S,\ []) \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \end{gathered}}{\Gamma \vdash_G \mathrm{fn}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2)))) \mathrel{:} F}\ (\textsf{funGraphSelf})
```

Declared by `Verification.ProgramTyping.HasTyWith.funGraphSelf`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.funGraphSelf` (fields: none).

### `funScheme`

**A generic closure.** The code meets each signature at every permitted assignment of the scheme's binders. Its captures are slots whose types read none of those binders (`FreeOk`), so they mean the same at every instantiation. Arity and rest-spine formation are checked independently of the assignment.

```math
\frac{\begin{gathered} \mathrm{params}_G(j) = \mathrm{false} \qquad G.\mathrm{schemes}(j) = \mathrm{some}(s) \\ s.\mathrm{construct} = \mathrm{false} \qquad \mathrm{KindOffers}_G(\mathrm{kind},\ s.\mathrm{signatures},\ s.\mathrm{variadic}) \\ \forall \eta\ \mathrm{Bs},\ \mathrm{Bs}.\mathrm{length} = s.\mathrm{binders}.\mathrm{length} \to G.\mathrm{domain}.\mathrm{allowed}(s,\ \mathrm{Bs}) \to \mathrm{CodeOffers}_{\mathrm{reassign}_G(\mathrm{assign}(\eta,\ s.\mathrm{binders},\ \mathrm{Bs}))}(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \mathrm{rest},\ s.\mathrm{signatures},\ s.\mathrm{variadic},\ \mathrm{As}) \\ \mathrm{CodeOffersShape}_G(\mathrm{arity},\ \mathrm{rest},\ s.\mathrm{signatures},\ s.\mathrm{variadic},\ \mathrm{As}) \\ \mathrm{capturesFree}_G(s,\ \mathrm{caps}.\mathrm{map}(\mathrm{fst})) = \mathrm{true} \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \end{gathered}}{\Gamma \vdash_G \mathrm{fn}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2)))) \mathrel{:} [j]}\ (\textsf{funScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.funScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.funGraph` (fields: `arrays: List (ProgramTyping.Ty ι)`, generic closure).

### `ctorScheme`

A constructor scheme with its graph checked under every allowed assignment.

```math
\frac{\begin{gathered} \mathrm{params}_G(j) = \mathrm{false} \qquad G.\mathrm{schemes}(j) = \mathrm{some}(s) \\ s.\mathrm{construct} = \mathrm{true} \qquad s.\mathrm{variadic} = [] \qquad U \equiv_G \mathrm{undefined} \\ \forall \eta\ \mathrm{Bs},\ \mathrm{Bs}.\mathrm{length} = s.\mathrm{binders}.\mathrm{length} \to G.\mathrm{domain}.\mathrm{allowed}(s,\ \mathrm{Bs}) \to \forall p \in s.\mathrm{signatures},\ \mathrm{GraphCodeSpec}_{\mathrm{reassign}_G(\mathrm{assign}(\eta,\ s.\mathrm{binders},\ \mathrm{Bs}))}(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \langle U,\ p.\mathrm{arguments},\ p.\mathrm{result},\ p.\mathrm{effect}\rangle,\ \mathrm{none},\ [],\ []) \\ \mathrm{capturesFree}_G(s,\ \mathrm{caps}.\mathrm{map}(\mathrm{fst})) = \mathrm{true} \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \end{gathered}}{\Gamma \vdash_G \mathrm{fn}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2)))) \mathrel{:} [j]}\ (\textsf{ctorScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.ctorScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ctorScheme` (fields: `undef: ProgramTyping.Ty ι`).

### `ctorGraph`

**A class value.** Construct-only graph code, checked at each construct signature, with its effect, from the frame with `undefined` for the receiver `new` passes, and at each variadic one, whose effect is plain, with an element rest `El` at the row `ctorRestParams` gives: the further positions it binds at `El` or `undefined`; allocated with its code field and its static fields, named by the program, as a callable object's bag is. Each static field's key fits an ordinary property (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} F \equiv_G \mathrm{ctors}(L,\ S,\ \mathrm{withRole}(\mathrm{field},\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))),\ [],\ []) \\ U \equiv_G \mathrm{undefined} \qquad (\mathrm{codeField} \mathbin{::} \mathrm{parts}.\mathrm{map}(\mathrm{fst})).\mathrm{Nodup} \\ \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \\ \forall p \in L,\ \mathrm{GraphCodeSpec}_G(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \langle U,\ p.\mathrm{arguments},\ p.\mathrm{result},\ p.\mathrm{effect}\rangle,\ \mathrm{none},\ [],\ []) \\ \forall s \in S,\ s.\mathrm{effect}.\mathrm{plain} = \mathrm{true} \land (\exists \mathrm{El},\ \mathrm{restElem}_G(s.\mathrm{arguments}.2) = \mathrm{some}(\mathrm{El}) \land \mathrm{GraphCodeSpec}_G(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \langle U,\ \mathrm{ctorRestParams}(\mathrm{arity},\ s.\mathrm{arguments}.1,\ \mathrm{El},\ U),\ s.\mathrm{result},\ s.\mathrm{effect}\rangle,\ \mathrm{none},\ [],\ [])) \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \\ \forall p \in \mathrm{parts},\ \mathrm{Payload}_G(\mathrm{stored}(\mathrm{field}),\ p.2.1) \qquad \forall p \in \mathrm{parts},\ \mathrm{field}.\mathrm{fitsKey}(p.1) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{alloc}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2))),\ \mathrm{codeField} \mathbin{::} \mathrm{parts}.\mathrm{map}(\mathrm{fst}),\ \mathrm{null} \mathbin{::} \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow p.2.2)) \mathrel{:} F}\ (\textsf{ctorGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.ctorGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ctorGraph` (fields: `undef: ProgramTyping.Ty ι`).

### `callableGraph`

**A callable object.** The bag is allocated as a record's is, its fields named by the program, with graph code that meets the signatures it offers, as a function's does. Each field's key fits an ordinary property (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} F \equiv_G \mathrm{callable}(\mathrm{withRole}(\mathrm{field},\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))),\ [],\ L,\ S,\ []) \\ \mathrm{parts}.\mathrm{map}(\mathrm{fst}).\mathrm{Nodup} \qquad \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \qquad \mathrm{KindOffers}_G(\mathrm{kind},\ L,\ S) \\ \mathrm{CodeOffers}_G(\mathrm{arity},\ E,\ K,\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fst}),\ \mathrm{rest},\ L,\ S,\ \mathrm{As}) \\ \forall c \in \mathrm{caps},\ c.2 < \Gamma.\mathrm{length} \qquad \forall c \in \mathrm{caps},\ \Gamma \vdash_G \mathrm{var}(c.2) \mathrel{:} c.1 \\ \forall p \in \mathrm{parts},\ \mathrm{Payload}_G(\mathrm{stored}(\mathrm{field}),\ p.2.1) \qquad \forall p \in \mathrm{parts},\ \mathrm{field}.\mathrm{fitsKey}(p.1) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{alloc}(\mathrm{graph}(\mathrm{arity},\ \mathrm{start},\ \mathrm{caps}.\mathrm{map}(\mathrm{fun}\ c \Rightarrow \mathrm{var}(c.2))),\ \mathrm{parts}.\mathrm{map}(\mathrm{fst}),\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow p.2.2)) \mathrel{:} F}\ (\textsf{callableGraph})
```

Declared by `Verification.ProgramTyping.HasTyWith.callableGraph`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callableGraph` (fields: `arrays: List (ProgramTyping.Ty ι)`).

### `construct`

`new f(args)`: `f` at a construct signature with a plain effect, each actual at its parameter, whatever static fields its class states. As a call may, `new` may omit trailing positions whose contracts admit `undefined`, the value the machine binds there.

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \quad F \equiv_G \mathrm{ctors}(L,\ S,\ a,\ \mathrm{bs},\ \mathrm{vs}) \qquad \langle(),\ \mathrm{xs}.\mathrm{map}(\mathrm{fst}) \mathbin{+\!+} \mathrm{Us},\ B,\ e\rangle \in L \\ e.\mathrm{plain} = \mathrm{true} \qquad \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \qquad \forall A \in \mathrm{Us},\ \Gamma \vdash_G \mathrm{undefined} \mathrel{:} A \end{gathered}}{\Gamma \vdash_G \mathrm{new}\ f(\mathrm{xs}.\mathrm{map}(\mathrm{snd})) \mathrel{:} B}\ (\textsf{construct})
```

Declared by `Verification.ProgramTyping.HasTyWith.construct`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.construct` (fields: `effect: CallEffects.Effect`).

### `constructRest`

**A variadic construction.** `new f(args)` at a variadic construct signature with a plain effect: the fixed actuals at its parameters, then parts that fit its rest (`RestParts`), as a variadic call's do.

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \quad F \equiv_G \mathrm{ctors}(L,\ S,\ a,\ \mathrm{bs},\ \mathrm{vs}) \qquad \langle(),\ (\mathrm{xs}.\mathrm{map}(\mathrm{fst}),\ P),\ B,\ e\rangle \in S \\ e.\mathrm{plain} = \mathrm{true} \qquad \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \qquad \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \\ \mathrm{RestParts}_G(P,\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))) \end{gathered}}{\Gamma \vdash_G \mathrm{new}\ f(\mathrm{xs}.\mathrm{map}(\mathrm{snd}) \mathbin{+\!+} \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow \mathrm{spreadTerm}((p.1,\ p.2.2)))) \mathrel{:} B}\ (\textsf{constructRest})
```

Declared by `Verification.ProgramTyping.HasTyWith.constructRest`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.constructRest` (fields: `fixed: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι`).

### `callCallable`

A call writes the actuals it writes, and passes the receiver `r`, typed at the selected signature's receiver. `Us` are the trailing positions the signature declares and this call omits; each admits `undefined`, which is the value the machine binds there. `Us = []` is the exact-arity call.

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \quad F \equiv_G \mathrm{callable}(P,\ \mathrm{Ps},\ L,\ S,\ \mathrm{ms}) \\ \langle\mathrm{Rt},\ \mathrm{xs}.\mathrm{map}(\mathrm{fst}) \mathbin{+\!+} \mathrm{Us},\ B,\ \mathrm{effect}\rangle \in L \qquad \Gamma \vdash_G r \mathrel{:} \mathrm{Rt} \\ \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \qquad \forall A \in \mathrm{Us},\ \Gamma \vdash_G \mathrm{undefined} \mathrel{:} A \qquad \mathrm{effect}.\mathrm{plain} = \mathrm{true} \end{gathered}}{\Gamma \vdash_G f.\mathrm{call}(r,\ \mathrm{xs}.\mathrm{map}(\mathrm{snd})) \mathrel{:} B}\ (\textsf{callCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.callCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callCallable` (fields: `effect: CallEffects.Effect`).

### `readCallable`

A field of a value with code: a callable object's bag field, or a class value's static field.

```math
\frac{\Gamma \vdash_G a \mathrel{:} F \quad F \equiv_G c \qquad c.\mathrm{bag} = \mathrm{some}((P,\ \mathrm{Ps})) \qquad (f,\ (s,\ A)) \in P}{\Gamma \vdash_G a.f \mathrel{:} A}\ (\textsf{readCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.readCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readCallable` (fields: none).

### `readBagView`

A readonly static field of a class value: a view of its own field.

```math
\frac{\Gamma \vdash_G a \mathrel{:} F \quad F \equiv_G c \qquad (f,\ A) \in c.\mathrm{bagViews}}{\Gamma \vdash_G a.f \mathrel{:} A}\ (\textsf{readBagView})
```

Declared by `Verification.ProgramTyping.HasTyWith.readBagView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readBagView` (fields: none).

### `writeCallable`

A write of a bag field, at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} F \quad F \equiv_G c \qquad c.\mathrm{bag} = \mathrm{some}((P,\ \mathrm{Ps})) \qquad (f,\ (s,\ A)) \in P \\ \Gamma \vdash_G b \mathrel{:} A \quad N \equiv_G \mathrm{null} \qquad \mathrm{Payload}_G(\mathrm{stored}(s),\ A) \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:=} b \mathrel{:} N}\ (\textsf{writeCallable})
```

Declared by `Verification.ProgramTyping.HasTyWith.writeCallable`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.writeCallable` (fields: none).

### `app`

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \quad F \equiv_G \mathrm{arrs}(L,\ S) \qquad \langle\mathrm{Rt},\ \mathrm{xs}.\mathrm{map}(\mathrm{fst}) \mathbin{+\!+} \mathrm{Us},\ B,\ \mathrm{effect}\rangle \in L \\ \Gamma \vdash_G r \mathrel{:} \mathrm{Rt} \qquad \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \\ \forall A \in \mathrm{Us},\ \Gamma \vdash_G \mathrm{undefined} \mathrel{:} A \qquad \mathrm{effect}.\mathrm{plain} = \mathrm{true} \end{gathered}}{\Gamma \vdash_G f.\mathrm{call}(r,\ \mathrm{xs}.\mathrm{map}(\mathrm{snd})) \mathrel{:} B}\ (\textsf{app})
```

Declared by `Verification.ProgramTyping.HasTyWith.app`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.app` (fields: `effect: CallEffects.Effect`).

### `letE`

```math
\frac{\Gamma \vdash_G a \mathrel{:} A \qquad A \mathbin{::} \Gamma \vdash_G b \mathrel{:} B}{\Gamma \vdash_G \mathrm{let}\ a\ \mathrm{in}\ b \mathrel{:} B}\ (\textsf{letE})
```

Declared by `Verification.ProgramTyping.HasTyWith.letE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.letE` (fields: none).

### `alloc`

**Allocation.** One object, one fresh location per named field. The field names are distinct, which is what makes the object a map from them. Its own keys are exactly those names, so any bound admitting them holds of it. A field among the stable keys `st` is allocated with a contract admitting only its initial value: the clause states it a view and a stable key (POSITIVE-TYPES.md, "Records"). Such an object holds no array spine. Every allocation of named locations is this one rule: an object literal, a binding's cell and its uninitialized marker, an array object with its spine slot. The clause states each field's storage position (`fs`), the key and contract of a part with the role the claim gives its location, which fits the part's key (`StorageRole.fitsKey`: the array spine's role under `[]`, a field's or a cell's under any other key).

```math
\frac{\begin{gathered} \mathrm{parts}.\mathrm{map}(\mathrm{fst}).\mathrm{Nodup} \qquad \mathrm{hostKey} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \qquad \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \\ \mathrm{views}(\mathrm{fs}) = \mathrm{stablePart}(\mathrm{st},\ \mathrm{false},\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))) \\ \mathrm{RefT} \equiv_G \mathrm{refs}(\mathrm{fs},\ [],\ \mathrm{stablePart}(\mathrm{st},\ \mathrm{true},\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))),\ [],\ [],\ \mathrm{ks},\ \mathrm{st}) \\ \forall K \in \mathrm{ks}, \forall p \in \mathrm{parts},\ K.\mathrm{admits}(p.1) = \mathrm{true} \\ \mathrm{allocBuiltins}_G(\mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))) = \mathrm{true} \\ \mathrm{st} = [] \lor \mathrm{arraySpineField} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \qquad \forall k \in \mathrm{st},\ k \in \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \\ \forall p \in \mathrm{parts},\ \mathrm{Payload}_G(\mathrm{stored}(\mathrm{allocRole}(\mathrm{fs},\ p.1)),\ p.2.1) \\ \forall p \in \mathrm{parts},\ \mathrm{allocRole}(\mathrm{fs},\ p.1).\mathrm{fitsKey}(p.1) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{obj}(\mathrm{parts}.\mathrm{map}(\mathrm{fst}),\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow p.2.2)) \mathrel{:} \mathrm{RefT}}\ (\textsf{alloc})
```

Declared by `Verification.ProgramTyping.HasTyWith.alloc`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.alloc` (fields: none).

### `allocDict`

**Allocation at a dictionary.** A literal allocated directly at a dictionary type: its fields are the clause's first operand, with no key the model keeps for its prototype, and each field whose key an index's class may admit is at exactly that index's type. The object owns no other key, so each index holds of it, writable ones included, and it lacks each optional field the clause states, which a key added at a writable index's contract keeps (the field at that contract, or none meets it). No own-key bound is stated, since code holding the dictionary may add keys. The clause states each field's and each writable index's role: a named field and a writable optional field state the role of every writable index whose class may admit their key, since one location is granted by both. Each field's stated role fits its key (`StorageRole.fitsKey`).

```math
\frac{\begin{gathered} \mathrm{parts}.\mathrm{map}(\mathrm{fst}).\mathrm{Nodup} \qquad \mathrm{protoField} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \\ \mathrm{arraySpineField} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \qquad \mathrm{hostKey} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \\ \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \qquad \mathrm{views}(\mathrm{fs}) = \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1)) \\ \mathrm{RefT} \equiv_G \mathrm{dict}(\mathrm{fs},\ [],\ [],\ \mathrm{ix},\ \mathrm{os},\ [],\ [],\ \mathrm{cs},\ []) \\ \forall p \in \mathrm{parts}, \forall y \in \mathrm{ix} \mathbin{+\!+} \mathrm{cellViews}(\mathrm{cs}),\ y.1.\mathrm{may}(p.1) = \mathrm{true} \to p.2.1 = y.2 \\ \forall o \in \mathrm{os},\ o.\mathrm{key} \notin \mathrm{parts}.\mathrm{map}(\mathrm{fst}) \\ \forall o \in \mathrm{os}, \forall y \in \mathrm{cs},\ y.1.\mathrm{may}(o.\mathrm{key}) = \mathrm{true} \to o.\mathrm{type} = y.2.2 \lor \mathrm{Uninhabited}_G(y.2.2) \\ \forall f \in \mathrm{fs}, \forall y \in \mathrm{cs},\ y.1.\mathrm{may}(f.1) = \mathrm{true} \to f.2.1 = y.2.1 \\ \forall o \in \mathrm{os},\ o.\mathrm{readonly} = \mathrm{false} \to \forall y \in \mathrm{cs},\ y.1.\mathrm{may}(o.\mathrm{key}) = \mathrm{true} \to o.\mathrm{role} = y.2.1 \\ \forall p \in \mathrm{parts},\ \mathrm{Payload}_G(\mathrm{stored}(\mathrm{allocRole}(\mathrm{fs},\ p.1)),\ p.2.1) \\ \forall f \in \mathrm{fs},\ f.2.1.\mathrm{fitsKey}(f.1) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{obj}(\mathrm{parts}.\mathrm{map}(\mathrm{fst}),\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow p.2.2)) \mathrel{:} \mathrm{RefT}}\ (\textsf{allocDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.allocDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.alloc` (fields: none, dictionary allocation).

### `read`

A named field, of a record or of a dictionary, reads at its contract.

```math
\frac{\Gamma \vdash_G a \mathrel{:} \mathrm{RefT} \quad \mathrm{RefT} \equiv_G c \qquad \mathrm{namedMembers}(c) = \mathrm{some}((\mathrm{fs},\ \mathrm{vs})) \qquad (f,\ (s,\ A)) \in \mathrm{fs}}{\Gamma \vdash_G a.f \mathrel{:} A}\ (\textsf{read})
```

Declared by `Verification.ProgramTyping.HasTyWith.read`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.read` (fields: none).

### `readView`

A view field reads at its bound: a capability, never a write permission. A view of `length` is read so where its type excludes a number, so that no array meets it (`lengthExcluded`).

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{RefT} \quad \mathrm{RefT} \equiv_G c \qquad \mathrm{namedMembers}(c) = \mathrm{some}((\mathrm{fs},\ \mathrm{vs})) \\ (f,\ A) \in \mathrm{vs} \qquad f \ne \mathrm{lengthKey} \lor \mathrm{lengthExcluded}_G(A) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:} A}\ (\textsf{readView})
```

Declared by `Verification.ProgramTyping.HasTyWith.readView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readView` (fields: none).

### `lenView`

**`length` through a view.** A view of `length` admits an array, whose `length` is its spine's: the read tests the slot's value, and reads an array's spine length, a number the view's type holds, or any other object's own `length` location.

```math
\frac{\begin{gathered} \Gamma[i] = \mathrm{Ref} \qquad \mathrm{Ref} \equiv_G c \qquad \mathrm{namedMembers}(c) = \mathrm{some}((\mathrm{fs},\ \mathrm{vs})) \\ (\mathrm{lengthKey},\ A) \in \mathrm{vs} \qquad \mathrm{numIn}_G(A) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{lengthRead}(i) \mathrel{:} A}\ (\textsf{lenView})
```

Declared by `Verification.ProgramTyping.HasTyWith.lenView`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.lenView` (fields: `slot: Nat`).

### `readProto`

**A read through the prototype.** A key one of the object's key bounds does not admit is not its own, so the read continues at the prototype, which the object holds under the reserved key at `P`; the prototype's field or view for the key gives the type.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{Ref} \quad \mathrm{Ref} \equiv_G \mathrm{refs}(\mathrm{fs},\ [],\ \mathrm{vs},\ \mathrm{os},\ \mathrm{ms},\ \mathrm{ks},\ \mathrm{st}) \qquad K \in \mathrm{ks} \\ K.\mathrm{admits}(f) = \mathrm{false} \qquad (\mathrm{protoField},\ P) \in \mathrm{views}(\mathrm{fs}) \mathbin{+\!+} \mathrm{vs} \qquad \mathrm{viewOf}_G(P,\ f) = \mathrm{some}(A) \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:} A}\ (\textsf{readProto})
```

Declared by `Verification.ProgramTyping.HasTyWith.readProto`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readProto` (fields: `proto: ProgramTyping.Ty ι`).

### `readOptional`

An optional field, writable or readonly, reads at its type or, where the object lacks the key, as `undefined`.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{Ref} \quad \mathrm{Ref} \equiv_G \mathrm{refs}(\mathrm{fs},\ [],\ \mathrm{vs},\ \mathrm{os},\ \mathrm{ms},\ \mathrm{ks},\ \mathrm{st}) \\ \langle f,\ r,\ s,\ A\rangle \in \mathrm{os} \qquad U \equiv_G \mathrm{undefined} \qquad \mathrm{inheritedKey}(f) = \mathrm{false} \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:} A \mid U}\ (\textsf{readOptional})
```

Declared by `Verification.ProgramTyping.HasTyWith.readOptional`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readOptional` (fields: `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `readDict`

A dictionary read may miss even when every present value has type `A`. An index says nothing of a key its class does not admit, so a key is read through one only where its class surely admits it: any string key through a string index, a canonical numeric one ("0", "1.5") through a number index, a symbol key through a symbol index.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{RefT} \quad \mathrm{RefT} \equiv_G \mathrm{dict}(\mathrm{fs},\ [],\ \mathrm{vs},\ \mathrm{ix},\ \mathrm{os},\ \mathrm{ms},\ \mathrm{ks},\ \mathrm{cs},\ \mathrm{st}) \\ (K,\ A) \in \mathrm{ix} \qquad K.\mathrm{surely}(f) = \mathrm{true} \qquad U \equiv_G \mathrm{undefined} \qquad \mathrm{inheritedKey}(f) = \mathrm{false} \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:} A \mid U}\ (\textsf{readDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.readDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.readDict` (fields: `keys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `indexDict`

A computed key of the key clause of a class within the index's reads through it: a string through a string index, a number through a number index or a string one, a symbol through a symbol index.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{RefT} \quad \mathrm{RefT} \equiv_G \mathrm{dict}(\mathrm{fs},\ [],\ \mathrm{vs},\ \mathrm{ix},\ \mathrm{os},\ \mathrm{ms},\ \mathrm{ks},\ \mathrm{cs},\ \mathrm{st}) \\ \Gamma \vdash_G \mathrm{key} \mathrel{:} \mathrm{Kt} \quad \mathrm{Kt} \equiv_G \mathrm{keyClause}(\mathrm{KK}) \qquad \mathrm{KK}.\mathrm{within}(K) = \mathrm{true} \\ (K,\ A) \in \mathrm{ix} \qquad U \equiv_G \mathrm{undefined} \qquad \mathrm{KK} \ne \mathrm{strings} \end{gathered}}{\Gamma \vdash_G a[\mathrm{key}] \mathrel{:} A \mid U}\ (\textsf{indexDict})
```

Declared by `Verification.ProgramTyping.HasTyWith.indexDict`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.indexDict` (fields: `keys: IndexKeys`, `keyKeys: IndexKeys`, `element: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `write`

A write of a named field, at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} \mathrm{RefT} \quad \mathrm{RefT} \equiv_G \mathrm{refs}(\mathrm{fs},\ [],\ \mathrm{vs},\ \mathrm{os},\ \mathrm{ms},\ \mathrm{ks},\ \mathrm{st}) \\ (f,\ (s,\ A)) \in \mathrm{fs} \qquad \Gamma \vdash_G b \mathrel{:} A \quad N \equiv_G \mathrm{null} \qquad \mathrm{Payload}_G(\mathrm{stored}(s),\ A) \end{gathered}}{\Gamma \vdash_G a.f \mathrel{:=} b \mathrel{:} N}\ (\textsf{write})
```

Declared by `Verification.ProgramTyping.HasTyWith.write`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.write` (fields: none).

### `arith`

A binary operator needs operand types it answers for, pair by pair (`Operands`), and yields the family of its result kind: no singleton, since the result's value is not typed.

```math
\frac{\Gamma \vdash_G a \mathrel{:} A \qquad \Gamma \vdash_G b \mathrel{:} B \qquad \mathrm{OperatorTypes}_G(\mathrm{op},\ A,\ B,\ N)}{\Gamma \vdash_G \mathrm{arith}(\mathrm{op},\ a,\ b) \mathrel{:} N}\ (\textsf{arith})
```

Declared by `Verification.ProgramTyping.HasTyWith.arith`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arith` (fields: none).

### `arrLit`

A literal allocates a spine: one fresh location per element, each under the position's contract of the tuple the spine is claimed at, whose bounds the typed-array length respects.

```math
\frac{\begin{gathered} L \equiv_G \mathrm{list}(T) \qquad T.\mathrm{required}.\mathrm{length} \le \mathrm{xs}.\mathrm{length} \\ T.\mathrm{rest} = \mathrm{none} \to \mathrm{xs}.\mathrm{length} \le T.\mathrm{required}.\mathrm{length} + T.\mathrm{optional}.\mathrm{length} \\ \forall p \in \mathrm{xs}.\mathrm{zipIdx},\ \mathrm{positionTy}(T,\ p.2) = \mathrm{some}(p.1.1) \\ \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \qquad \forall p \in \mathrm{xs},\ \mathrm{Payload}_G(\mathrm{element},\ p.1) \end{gathered}}{\Gamma \vdash_G [\mathrm{xs}.\mathrm{map}(\mathrm{snd})] \mathrel{:} L}\ (\textsf{arrLit})
```

Declared by `Verification.ProgramTyping.HasTyWith.arrLit`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arrLit` (fields: none).

### `elem`

A required position, named by a literal index, reads at its contract.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} L \quad L \equiv_G \mathrm{list}(T) \qquad \Gamma \vdash_G i \mathrel{:} I \quad I \equiv_G \mathrm{numLit}(b) \\ \mathrm{indexOfBits}(b) = \mathrm{some}(k) \qquad T.\mathrm{required}[k] = A \end{gathered}}{\Gamma \vdash_G a[i] \mathrel{:} A}\ (\textsf{elem})
```

Declared by `Verification.ProgramTyping.HasTyWith.elem`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elem` (fields: none).

### `elemOpt`

An optional or rest position, named by a literal index, reads at its contract or `undefined`: it may be a hole or past the end.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} L \quad L \equiv_G \mathrm{list}(T) \qquad \Gamma \vdash_G i \mathrel{:} I \quad I \equiv_G \mathrm{numLit}(b) \\ \mathrm{indexOfBits}(b) = \mathrm{some}(k) \qquad T.\mathrm{required}[k]? = \mathrm{none} \\ \mathrm{positionTy}(T,\ k) = \mathrm{some}(A) \qquad U \equiv_G \mathrm{undefined} \end{gathered}}{\Gamma \vdash_G a[i] \mathrel{:} A \mid U}\ (\textsf{elemOpt})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemOpt`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemOpt` (fields: `undef: ProgramTyping.Ty ι`).

### `elemAny`

Any numeric index into a homogeneous array reads an element or `undefined`; no index is in bounds by type alone.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} L \quad L \equiv_G \mathrm{list}(\langle[],\ [],\ \mathrm{some}(E),\ \mathrm{ro},\ \mathrm{presence}\rangle) \\ \Gamma \vdash_G i \mathrel{:} I \quad \mathrm{Answers}_G(I,\ \mathrm{isNum},\ \mathrm{true}) \qquad U \equiv_G \mathrm{undefined} \end{gathered}}{\Gamma \vdash_G a[i] \mathrel{:} E \mid U}\ (\textsf{elemAny})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemAny`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemAny` (fields: `undef: ProgramTyping.Ty ι`).

### `setElem`

A write at a literal index into a position the contract names keeps the contract: into the element's location, or a fresh one the spine records. The index is at most the required length, so the write is in bounds or appends at the end: it never leaves a hole, and the spine stays dense.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} L \quad L \equiv_G \mathrm{list}(T) \qquad \Gamma \vdash_G i \mathrel{:} I \quad I \equiv_G \mathrm{numLit}(b) \\ \mathrm{indexOfBits}(b) = \mathrm{some}(k) \qquad \mathrm{positionTy}(T,\ k) = \mathrm{some}(A) \qquad k \le T.\mathrm{required}.\mathrm{length} \\ T.\mathrm{readonly} = \mathrm{false} \qquad \Gamma \vdash_G v \mathrel{:} A \qquad \mathrm{Payload}_G(\mathrm{element},\ A) \end{gathered}}{\Gamma \vdash_G a[i] \mathrel{:=} v \mathrel{:} L}\ (\textsf{setElem})
```

Declared by `Verification.ProgramTyping.HasTyWith.setElem`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.setElem` (fields: none).

### `len`

```math
\frac{\Gamma \vdash_G a \mathrel{:} L \quad L \equiv_G \mathrm{list}(T) \qquad N \equiv_G \mathrm{number}}{\Gamma \vdash_G \mathrm{len}(a) \mathrel{:} N}\ (\textsf{len})
```

Declared by `Verification.ProgramTyping.HasTyWith.len`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.len` (fields: none).

### `lenStr`

A string's own `length` is a number.

```math
\frac{\Gamma \vdash_G a \mathrel{:} S \quad \mathrm{Answers}_G(S,\ \mathrm{isStr},\ \mathrm{true}) \qquad N \equiv_G \mathrm{number}}{\Gamma \vdash_G \mathrm{len}(a) \mathrel{:} N}\ (\textsf{lenStr})
```

Declared by `Verification.ProgramTyping.HasTyWith.lenStr`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.lenStr` (fields: none).

### `elemStr`

A string read at any numeric index is a string, or `undefined` past its end or at a key that is not an index.

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} S \quad \mathrm{Answers}_G(S,\ \mathrm{isStr},\ \mathrm{true}) \\ \Gamma \vdash_G i \mathrel{:} I \quad \mathrm{Answers}_G(I,\ \mathrm{isNum},\ \mathrm{true}) \qquad T \equiv_G \mathrm{string} \qquad U \equiv_G \mathrm{undefined} \end{gathered}}{\Gamma \vdash_G a[i] \mathrel{:} T \mid U}\ (\textsf{elemStr})
```

Declared by `Verification.ProgramTyping.HasTyWith.elemStr`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.elemStr` (fields: `str: ProgramTyping.Ty ι`, `undef: ProgramTyping.Ty ι`).

### `test`

A tag test whose answer the operand's type does not settle is still a Boolean: its type holds both literals.

```math
\frac{\Gamma \vdash_G a \mathrel{:} A \qquad \mathrm{boolLit}(\mathrm{true}) \in \mathrm{expand}_G(B) \qquad \mathrm{boolLit}(\mathrm{false}) \in \mathrm{expand}_G(B)}{\Gamma \vdash_G \mathrm{test}(k,\ a) \mathrel{:} B}\ (\textsf{test})
```

Declared by `Verification.ProgramTyping.HasTyWith.test`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.test` (fields: none).

### `ifBool`

```math
\frac{\Gamma \vdash_G c \mathrel{:} C \quad \mathrm{Answers}_G(C,\ \mathrm{isBool},\ \mathrm{true}) \qquad \Gamma \vdash_G t \mathrel{:} A \qquad \Gamma \vdash_G e \mathrel{:} A}{\Gamma \vdash_G \mathrm{if}\ c\ \mathrm{then}\ t\ \mathrm{else}\ e \mathrel{:} A}\ (\textsf{ifBool})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifBool`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifBool` (fields: none).

### `ifKnown`

The condition still evaluates; its singleton type selects the reachable arm.

```math
\frac{\Gamma \vdash_G c \mathrel{:} C \quad C \equiv_G \mathrm{boolLit}(q) \qquad \Gamma \vdash_G \mathrm{if}\ q = \mathrm{true}\ \mathrm{then}\ t\ \mathrm{else}\ e \mathrel{:} A}{\Gamma \vdash_G \mathrm{if}\ c\ \mathrm{then}\ t\ \mathrm{else}\ e \mathrel{:} A}\ (\textsf{ifKnown})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifKnown`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifKnown` (fields: `answer: Bool`).

### `ifBoolVar`

```math
\frac{\begin{gathered} \Gamma[i] = C \qquad \mathrm{Answers}_G(C,\ \mathrm{isBool},\ \mathrm{true}) \qquad T \equiv_G \mathrm{boolLit}(\mathrm{true}) \\ F \equiv_G \mathrm{boolLit}(\mathrm{false}) \qquad \Gamma.\mathrm{set}(i,\ T) \vdash_G t \mathrel{:} A \qquad \Gamma.\mathrm{set}(i,\ F) \vdash_G e \mathrel{:} A \end{gathered}}{\Gamma \vdash_G \mathrm{if}\ \mathrm{var}(i)\ \mathrm{then}\ t\ \mathrm{else}\ e \mathrel{:} A}\ (\textsf{ifBoolVar})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifBoolVar`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifBoolVar` (fields: `trueType: ProgramTyping.Ty ι`, `falseType: ProgramTyping.Ty ι`).

### `ifTag`

```math
\frac{\Gamma[i] = A \qquad \mathrm{Answers}_G(A,\ \mathrm{tag},\ q) \qquad q = \mathrm{true} \to \Gamma \vdash_G u \mathrel{:} B \qquad q = \mathrm{false} \to \Gamma \vdash_G e \mathrel{:} B}{\Gamma \vdash_G \mathrm{if}\ \mathrm{test}(\mathrm{tag},\ \mathrm{var}(i))\ \mathrm{then}\ u\ \mathrm{else}\ e \mathrel{:} B}\ (\textsf{ifTag})
```

Declared by `Verification.ProgramTyping.HasTyWith.ifTag`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.ifTrue` (fields: none, recorded true answer); `Verification.ProgramCertificates.Rule.ifFalse` (fields: none, recorded false answer).

### `unionVar`

Eliminate a finite union in one immutable environment slot. Every member must establish the same term and result, without changing other bindings. A tag set's members are its elements' labels (`members`).

```math
\frac{\Gamma[i] = C \qquad \forall a \in \mathrm{members}_G(C),\ \Gamma.\mathrm{set}(i,\ [a]) \vdash_G t \mathrel{:} A}{\Gamma \vdash_G t \mathrel{:} A}\ (\textsf{unionVar})
```

Declared by `Verification.ProgramTyping.HasTyWith.unionVar`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.unionVar` (fields: `slot: Nat`).

### `arrParts`

**A literal with spreads.** `[a, ...s, b]` allocates a fresh spine of its parts' values in order: each plain part at the element type `E`, each spread the elements of the spine it evaluates to, read where it is written, which spread into `E`. The spine's length is not known, so its contract is `E` at every position.

```math
\frac{\begin{gathered} \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \\ \forall p \in \mathrm{parts},\ \mathrm{if}\ p.1 = \mathrm{true}\ \mathrm{then}\ \mathrm{SpreadsInto}_G(p.2.1,\ E)\ \mathrm{else}\ p.2.1 = E \\ T \equiv_G \mathrm{list}(\langle[],\ [],\ \mathrm{some}(E),\ \mathrm{ro},\ \mathrm{presence}\rangle) \qquad \mathrm{Payload}_G(\mathrm{element},\ E) \end{gathered}}{\Gamma \vdash_G [\mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow \mathrm{spreadTerm}((p.1,\ p.2.2)))] \mathrel{:} T}\ (\textsf{arrParts})
```

Declared by `Verification.ProgramTyping.HasTyWith.arrParts`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.arrParts` (fields: `elem: ProgramTyping.Ty ι`, `spreads: List Bool`).

### `callRest`

**A variadic call.** The fixed actuals meet the selected signature's parameters, less trailing ones `Us` the call omits, each admitting `undefined`, and a call that omits a fixed position writes nothing further. The further parts fit the rest (`RestParts`): with a spread, each part is at the element rest's element or spreads into it; without one, the parts are at the positions of the rest's tuple contract. The signature may be a function's or a callable object's.

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \qquad \langle\mathrm{Rt},\ (\mathrm{xs}.\mathrm{map}(\mathrm{fst}) \mathbin{+\!+} \mathrm{Us},\ P),\ B,\ \mathrm{effect}\rangle \in \mathrm{restSigs}_G(F) \\ \Gamma \vdash_G r \mathrel{:} \mathrm{Rt} \qquad \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \qquad \forall A \in \mathrm{Us},\ \Gamma \vdash_G \mathrm{undefined} \mathrel{:} A \\ \mathrm{Us} = [] \lor \mathrm{parts} = [] \qquad \forall p \in \mathrm{parts},\ \Gamma \vdash_G p.2.2 \mathrel{:} p.2.1 \\ \mathrm{RestParts}_G(P,\ \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow (p.1,\ p.2.1))) \qquad \mathrm{effect}.\mathrm{plain} = \mathrm{true} \end{gathered}}{\Gamma \vdash_G f.\mathrm{call}(r,\ \mathrm{xs}.\mathrm{map}(\mathrm{snd}) \mathbin{+\!+} \mathrm{parts}.\mathrm{map}(\mathrm{fun}\ p \Rightarrow \mathrm{spreadTerm}((p.1,\ p.2.2)))) \mathrel{:} B}\ (\textsf{callRest})
```

Declared by `Verification.ProgramTyping.HasTyWith.callRest`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callRest` (fields: `effect: CallEffects.Effect`, `fixed: Nat`, `omitted: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι`).

### `callPacked`

**A spread of a packed value.** A call at a variadic signature whose rest admits a packed binder `t`'s argument lists, after its fixed actuals, spreads the spine of a value of `t`, or of a meet row of it: its elements are one of `t`'s lists.

```math
\frac{\begin{gathered} \Gamma \vdash_G f \mathrel{:} F \qquad \langle\mathrm{Rt},\ (\mathrm{xs}.\mathrm{map}(\mathrm{fst}),\ P),\ B,\ \mathrm{effect}\rangle \in \mathrm{restSigs}_G(F) \\ t \in P \qquad \Gamma \vdash_G r \mathrel{:} \mathrm{Rt} \qquad \forall p \in \mathrm{xs},\ \Gamma \vdash_G p.2 \mathrel{:} p.1 \\ \Gamma \vdash_G a \mathrel{:} A \qquad \mathrm{PackedBy}_G(A,\ t) \qquad \mathrm{effect}.\mathrm{plain} = \mathrm{true} \end{gathered}}{\Gamma \vdash_G f.\mathrm{call}(r,\ \mathrm{xs}.\mathrm{map}(\mathrm{snd}) \mathbin{+\!+} [\ldots a.\mathrm{arraySpineField}]) \mathrel{:} B}\ (\textsf{callPacked})
```

Declared by `Verification.ProgramTyping.HasTyWith.callPacked`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.callPacked` (fields: `effect: CallEffects.Effect`, `fixed: Nat`, `packed: ι`, `rest: ProgramTyping.Ty ι`).

### `bindE`

**A bound function.** `.bind` saved its target, receiver and prefix in slots; allocation stores those values, as they are, in a forwarding descriptor with no fields. The result takes the positions the target's selected signatures have after the prefix, with any receiver: the one it is later called with is dropped for the saved one. Each keeps its effect, a promise about a parameter past the prefix shifted onto the positions left.

```math
\frac{\begin{gathered} \Gamma[t] = T \qquad \Gamma[r] = \mathrm{Rt} \qquad \mathrm{slots}.\mathrm{map}(\mathrm{fun}\ x \Rightarrow \Gamma[x]?) = \mathrm{Ps}.\mathrm{map}(\mathrm{some}) \qquad L \ne [] \\ \forall a \in L, \exists s \in \mathrm{callSigs}_G(T),\ s.\mathrm{receiver} = \mathrm{Rt} \land s.\mathrm{arguments} = \mathrm{Ps} \mathbin{+\!+} a.\mathrm{arguments} \land s.\mathrm{result} = a.\mathrm{result} \land \mathrm{keeps}(\mathrm{slots}.\mathrm{length},\ s.\mathrm{effect}) = \mathrm{true} \land \mathrm{drop}(\mathrm{slots}.\mathrm{length},\ s.\mathrm{effect}) = a.\mathrm{effect} \\ F \equiv_G \mathrm{arrs}(L,\ []) \end{gathered}}{\Gamma \vdash_G \mathrm{bind}(\mathrm{var}(t),\ \mathrm{var}(r),\ \mathrm{slots}.\mathrm{map}(\mathrm{var})) \mathrel{:} F}\ (\textsf{bindE})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindE` (fields: none).

### `bindRestE`

**A bound variadic function.** As `bindE`, for a variadic signature of the target whose rest is an element rest: the prefix takes its first fixed positions, and past them the element; the result is the positions left, then the rest, at any receiver.

```math
\frac{\begin{gathered} \Gamma[t] = T \qquad \langle\mathrm{Rt},\ (\mathrm{Ps},\ E),\ R,\ \mathrm{effect}\rangle \in \mathrm{restSigs}_G(T) \qquad \mathrm{restElem}_G(E) = \mathrm{some}(\mathrm{El}) \\ \Gamma[r] = \mathrm{Rt} \qquad \mathrm{slots}.\mathrm{map}(\mathrm{fun}\ x \Rightarrow \Gamma[x]?) = \mathrm{Qs}.\mathrm{map}(\mathrm{some}) \\ \mathrm{Qs} = \mathrm{Ps}.\mathrm{take}(\mathrm{slots}.\mathrm{length}) \mathbin{+\!+} \mathrm{replicate}(\mathrm{slots}.\mathrm{length} - \mathrm{Ps}.\mathrm{length},\ \mathrm{El}) \\ \mathrm{keeps}(\mathrm{slots}.\mathrm{length},\ \mathrm{effect}) = \mathrm{true} \\ F \equiv_G \mathrm{arrs}([],\ [\langle\mathrm{Rc},\ (\mathrm{Ps}.\mathrm{drop}(\mathrm{slots}.\mathrm{length}),\ E),\ R,\ \mathrm{drop}(\mathrm{slots}.\mathrm{length},\ \mathrm{effect})\rangle]) \end{gathered}}{\Gamma \vdash_G \mathrm{bind}(\mathrm{var}(t),\ \mathrm{var}(r),\ \mathrm{slots}.\mathrm{map}(\mathrm{var})) \mathrel{:} F}\ (\textsf{bindRestE})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindRestE`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindRestE` (fields: none).

### `bindMember`

**A member bound to its host.** The member is read from the object in a slot, before anything else runs, and bound to that same object: the bound function meets the member's signatures whatever receiver it is later given, and each fixed or variadic signature one of them covers. The host's type is within each type the member's host must meet, by checked proofs. This is how a method call `o.m(args)` keeps JavaScript's order, reading the member before the actuals, while the member's contract stays host-relative.

```math
\frac{\begin{gathered} \Gamma[i] = O \qquad \mathrm{memberOf}_G(O,\ k) = \mathrm{some}(m) \qquad F \equiv_G \mathrm{arrs}(L,\ S) \\ \forall q \in L, \exists c \in m.\mathrm{calls},\ \mathrm{CoveredCallUsing}_G(q,\ c) \\ \forall s \in S, \exists c \in m.\mathrm{rests},\ \mathrm{CoveredRestUsing}_G(s,\ c) \qquad \forall T \in m.\mathrm{receivers}, \exists p,\ O \mathrel{<:_G} T \end{gathered}}{\Gamma \vdash_G \mathrm{let}\ \mathrm{var}(i).k\ \mathrm{in}\ \mathrm{bind}(\mathrm{var}(0),\ \mathrm{var}(i + 1),\ []) \mathrel{:} F}\ (\textsf{bindMember})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindMember`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindMember` (fields: `proofs: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι)`, `rests: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι)`, `receivers: List (PositiveCertificates.SubtypeChoices ι)`).

### `bindScheme`

**A member bound to its host, at its quantified signatures.** As `bindMember`, the member is read from the object in a slot and bound to that same object; a generic method's signatures are a scheme the bound function meets, whatever receiver it is later given. A call names its instance below the scheme.

```math
\frac{\Gamma[i] = O \qquad \mathrm{memberOf}_G(O,\ k) = \mathrm{some}(m) \qquad F \in m.\mathrm{schemes} \qquad \mathrm{expand}_G(F) = []}{\Gamma \vdash_G \mathrm{let}\ \mathrm{var}(i).k\ \mathrm{in}\ \mathrm{bind}(\mathrm{var}(0),\ \mathrm{var}(i + 1),\ []) \mathrel{:} F}\ (\textsf{bindScheme})
```

Declared by `Verification.ProgramTyping.HasTyWith.bindScheme`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.bindMember` (fields: `proofs: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι)`, `rests: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι)`, `receivers: List (PositiveCertificates.SubtypeChoices ι)`, quantified member (empty proofs)).

### `throw`

`throw a` has every type: it never produces a value, and a throw is an outcome safety admits. Its operand runs first and must produce a JavaScript value.

```math
\frac{\mathrm{SourceValues}_G(A) \qquad \Gamma \vdash_G a \mathrel{:} A}{\Gamma \vdash_G \mathrm{throw}\ a \mathrel{:} B}\ (\textsf{throw})
```

Declared by `Verification.ProgramTyping.HasTyWith.throw`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.throw` (fields: none).

### `merge`

**An allocation from parts.** The accumulator, then the source; the result is what `MergeOkWith` states each pair of their clauses gives under certified covariant field subtyping: a fresh plain object holding the accumulator's own fields and, over them, the own enumerable data properties the source has when it is copied, less the dropped keys (`ObjectMerge.merge_values_safe_with`).

```math
\frac{\begin{gathered} \Gamma \vdash_G a \mathrel{:} A \qquad \Gamma \vdash_G b \mathrel{:} B \qquad \forall e \in \mathrm{subs},\ e.1 \mathrel{<:_G} e.2.1 \\ \mathrm{MergeOkWith}_G(\mathrm{subIn}(\mathrm{subs}.\mathrm{map}(\mathrm{fun}\ e \Rightarrow (e.1,\ e.2.1))),\ d,\ A,\ B,\ R) = \mathrm{true} \end{gathered}}{\Gamma \vdash_G \mathrm{merge}(d,\ a,\ b) \mathrel{:} R}\ (\textsf{merge})
```

Declared by `Verification.ProgramTyping.HasTyWith.merge`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.merge` (fields: `subs: optParam (List (ProgramTyping.Ty ι × ProgramTyping.Ty ι × PositiveCertificates.SubtypeChoices ι)) []`).

### `makeKey`

**An allocation at a computed key.** The key, then the initializer; the result is the one-key object `KeyedOk` states each clause of the key's type gives: the one field a literal key names, or the dictionary over the class of a family's keys, writable at the initializer's type (`ComputedKey.keyed_values_safe`).

```math
\frac{\Gamma \vdash_G k \mathrel{:} K \qquad \Gamma \vdash_G a \mathrel{:} A \qquad \mathrm{KeyedOk}_G(K,\ A,\ R) = \mathrm{true} \qquad \mathrm{Payload}_G(\mathrm{stored}(\mathrm{field}),\ A)}{\Gamma \vdash_G \mathrm{makeKey}(k,\ a) \mathrel{:} R}\ (\textsf{makeKey})
```

Declared by `Verification.ProgramTyping.HasTyWith.makeKey`; proved by `Verification.ProgramTyping.HasTyUsing.sound`. Certificate: `Verification.ProgramCertificates.Rule.makeKey` (fields: none).

### `sub`

```math
\frac{\Gamma \vdash_G t \mathrel{:} A \qquad A \mathrel{<:_G} B}{\Gamma \vdash_G t \mathrel{:} B}\ (\textsf{sub})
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
| `funGraph` | `arrays: List (ProgramTyping.Ty ι)` | [`funGraph`](#fungraph); [`funScheme`](#funscheme) (generic closure) |
| `funGraphSelf` | — | [`funGraphSelf`](#fungraphself) |
| `ctorScheme` | `undef: ProgramTyping.Ty ι` | [`ctorScheme`](#ctorscheme) |
| `ctorGraph` | `undef: ProgramTyping.Ty ι` | [`ctorGraph`](#ctorgraph) |
| `callableGraph` | `arrays: List (ProgramTyping.Ty ι)` | [`callableGraph`](#callablegraph) |
| `app` | `effect: CallEffects.Effect` | [`app`](#app) |
| `letE` | — | [`letE`](#lete) |
| `alloc` | — | [`alloc`](#alloc); [`allocDict`](#allocdict) (dictionary allocation) |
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
| `ifTrue` | — | [`ifTag`](#iftag) (recorded true answer) |
| `ifFalse` | — | [`ifTag`](#iftag) (recorded false answer) |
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
| `bindMember` | `proofs: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι)`, `rests: List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι)`, `receivers: List (PositiveCertificates.SubtypeChoices ι)` | [`bindMember`](#bindmember); [`bindScheme`](#bindscheme) (quantified member (empty proofs)) |
| `construct` | `effect: CallEffects.Effect` | [`construct`](#construct) |
| `constructRest` | `fixed: Nat`, `spreads: List Bool`, `rest: ProgramTyping.Ty ι` | [`constructRest`](#constructrest) |
| `sub` | `proof: PositiveCertificates.SubtypeChoices ι` | [`sub`](#sub) |
| `throw` | — | [`throw`](#throw) |
| `merge` | `subs: optParam (List (ProgramTyping.Ty ι × ProgramTyping.Ty ι × PositiveCertificates.SubtypeChoices ι)) []` | [`merge`](#merge) |
| `makeKey` | — | [`makeKey`](#makekey) |
| `lenView` | `slot: Nat` | [`lenView`](#lenview) |
| `readSummary` | `index: Nat` | `Verification.ProgramCertificates.readSummary_sound` (derived via unionVar + readView + sub) |
<!-- end generated: evidence-rules -->

## Arrow subtyping rules

All constructors of `Verification.PositiveRules.CallArrow`, paired with their executable certificates in `Verification.PositiveCertificates.ArrowCert`. Write $`L; S \vdash_R q`$ for `CallArrow compat elem R L S q`.

<!-- generated: arrow-rules -->
### `emptyRecv`

```math
\frac{q.\mathrm{receiver} = []}{L;\ S \vdash_R q}\ (\textsf{emptyRecv})
```

Declared by `Verification.PositiveRules.CallArrow.emptyRecv`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.emptyRecv` (fields: none).

### `empty`

```math
\frac{[] \in q.\mathrm{arguments}}{L;\ S \vdash_R q}\ (\textsf{empty})
```

Declared by `Verification.PositiveRules.CallArrow.empty`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.empty` (fields: none).

### `source`

```math
\frac{\begin{gathered} p \in L \qquad q.\mathrm{receiver} \mathrel{<:} p.\mathrm{receiver} \qquad \mathrm{Domains}_R(q.\mathrm{arguments},\ p.\mathrm{arguments}) \\ p.\mathrm{result} = [] \lor p.\mathrm{result} \mathrel{<:} q.\mathrm{result} \qquad p.\mathrm{effect}.\mathrm{covers}(q.\mathrm{effect}) = \mathrm{true} \\ \forall \mathrm{pe},\ p.\mathrm{effect}.\mathrm{poly} = \mathrm{some}(\mathrm{pe}) \to \forall c \in \mathrm{pe}.\mathrm{callbacks},\ q.\mathrm{arguments}[c.\mathrm{param}]? = p.\mathrm{arguments}[c.\mathrm{param}]? \end{gathered}}{L;\ S \vdash_R q}\ (\textsf{source})
```

Declared by `Verification.PositiveRules.CallArrow.source`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.source` (fields: `p: CallEffects.Arrow (List ι)`).

### `rest`

```math
\frac{s \in S \qquad \mathrm{RestFixed}_R(s,\ q) \qquad q.\mathrm{effect}.\mathrm{poly} = \mathrm{none}}{L;\ S \vdash_R q}\ (\textsf{rest})
```

Declared by `Verification.PositiveRules.CallArrow.rest`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.rest` (fields: `s: CallEffects.RestArrow (List ι)`).

### `union`

```math
\frac{\begin{gathered} q.\mathrm{arguments} = \mathrm{pre} \mathbin{+\!+} (a \mid b) \mathbin{::} \mathrm{suffix} \\ q.\mathrm{effect}.\mathrm{poly} = \mathrm{none} \qquad q.\mathrm{effect}.\mathrm{resultElementsFrom} = \mathrm{none} \\ L;\ S \vdash_R \langle q.\mathrm{receiver},\ \mathrm{pre} \mathbin{+\!+} a \mathbin{::} \mathrm{suffix},\ q.\mathrm{result},\ q.\mathrm{effect}\rangle \\ L;\ S \vdash_R \langle q.\mathrm{receiver},\ \mathrm{pre} \mathbin{+\!+} b \mathbin{::} \mathrm{suffix},\ q.\mathrm{result},\ q.\mathrm{effect}\rangle \end{gathered}}{L;\ S \vdash_R q}\ (\textsf{union})
```

Declared by `Verification.PositiveRules.CallArrow.union`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.union` (fields: `pre: List (List ι)`, `a: List ι`, `b: List ι`, `suffix: List (List ι)`, `left: PositiveCertificates.ArrowCert ι`, `right: PositiveCertificates.ArrowCert ι`).

### `recvUnion`

```math
\frac{\begin{gathered} q.\mathrm{receiver} = a \mid b \qquad L;\ S \vdash_R \langle a,\ q.\mathrm{arguments},\ q.\mathrm{result},\ q.\mathrm{effect}\rangle \\ L;\ S \vdash_R \langle b,\ q.\mathrm{arguments},\ q.\mathrm{result},\ q.\mathrm{effect}\rangle \end{gathered}}{L;\ S \vdash_R q}\ (\textsf{recvUnion})
```

Declared by `Verification.PositiveRules.CallArrow.recvUnion`; proved by `Verification.PositiveCertificates.checkArrowWith_sound`. Certificate: `Verification.PositiveCertificates.ArrowCert.recvUnion` (fields: `a: List ι`, `b: List ι`, `left: PositiveCertificates.ArrowCert ι`, `right: PositiveCertificates.ArrowCert ι`).

### `combine`

```math
\frac{\begin{gathered} L;\ S \vdash_R \langle q.\mathrm{receiver},\ q.\mathrm{arguments},\ b,\ e\rangle \qquad L;\ S \vdash_R \langle q.\mathrm{receiver},\ q.\mathrm{arguments},\ b',\ e'\rangle \\ \forall i \in b, \forall k \in b',\ \mathrm{compat}(i,\ k) = \mathrm{true} \to [i] \mathrel{<:} q.\mathrm{result} \qquad e.\mathrm{sameResult}(e') = \mathrm{true} \\ e.\mathrm{meetCovers}(e',\ q.\mathrm{effect}) = \mathrm{true} \end{gathered}}{L;\ S \vdash_R q}\ (\textsf{combine})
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

### `boundedLengthWrite`

A write `x.[] := take(x.[], k)` that shortens the spine of the mutable array (or union of mutable arrays) in `receiver` to the length in `index`, where the knowledge proves both the old length's upper bound and every arm's required-prefix lower bound (`IndexWrites`, `lengthWrite-bounded`). The base checker accepts none: `Checker.boundedWrites` checks it.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.boundedLengthWrite`
- **Fields:** `receiver: Nat`, `index: Nat`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `boundedRead`

A read `x.[][k]` of the spine of the non-sparse array in `receiver` at an index bounded strictly below the spine's length (`IndexWrites.boundedReadCheck`); `sub` takes the position's element type to the claimed type. The base checker accepts none: `Checker.boundedWrites` checks it.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.boundedRead`
- **Fields:** `receiver: Nat`, `index: Nat`, `sub: PositiveCertificates.SubtypeChoices ι`
- **Soundness:** `Verification.HeapExpressionRules.Checker.sound`

### `ownIndexRead`

A dynamic key read `o[k]` of a dictionary in `receiver` at a key in `key` that `IndexFact.ownKey receiver key` certifies to be an own property of `o` (`IndexWrites.ownIndexReadCheck`), so `Step.indexField` fires without consulting `Object.prototype`; `sub` takes the index value type to the claimed type. The base checker accepts none: `Checker.boundedWrites` checks it.

- **Declaration:** `Verification.HeapExpressionRules.StepEvidence.ownIndexRead`
- **Fields:** `receiver: Nat`, `key: Nat`, `sub: PositiveCertificates.SubtypeChoices ι`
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

<!-- Verification.ArithmeticRules.ushr, proved by Verification.ArithmeticRules.ushr_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=d\quad d'=d\bmod 32\quad K\vdash 0\le a<2^{32}}
     {K\vdash r\leftarrow a\mathbin{\texttt{>>>}}b\dashv \mathrm{int}(r),\ 2^{d'}r\le a\le 2^{d'}r+2^{d'}-1}
     \ \textsf{Ushr}\quad a,d:\mathit{SafeInt}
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
     {K\vdash r\leftarrow x\mathbin{\&}b\dashv \mathrm{int}(r),\ -b\le r\le b}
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

## Overload selection and binder inference

All executable policy rules governing call overload selection, general-array context triggers, structural binder matching, result refinement, misfit retries, and lowering signature preference. **None of these rules is trusted:** every proposed signature and instantiation is independently verified by `SinglePass` (`SourceClaimJson.PassUnit.unitAccepted_sound`). Each table is extracted at compile time from the Lean inductive and its `@[expose]` `.order` list (`RuleExportMeta.extractOrderedPolicyJson`), which `Synthesis` and `SourceElaboration.selectSignature` (`Lowering/Plans.lean`) execute directly.

<!-- generated: overload-rules -->
### General-array context triggers

Executed in `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.order` order over `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `expectedMutableArray` | The effective expected type (`exp <\|> hints.lookup at_`) contains a mutable general array arm (no required positions) and no required-position tuple arm (`expectsMutableGeneralArray`). | `Synthesis.isGeneralArrayCall`, `Synthesis.expectsMutableGeneralArray` |
| 2 | `coalesceOrConditional` | The call flows directly out of the left operand of `??` (recursing through nested `??` and `?:`, `generalTargetSpans`) into a mutable general array context. | `Synthesis.isGeneralArrayCall`, `Synthesis.exprAt` |
| 3 | `nonReadOnlyBinding` | An unannotated `const` binding initialized directly from the call has a subsequent aliasing, escaping, storing, or mutating use (`readsOnlyStmts`). | `Synthesis.isGeneralArrayCall`, `Synthesis.readsOnlyStmts`, `Synthesis.stmt` |

### Overload candidate preparation stages

Executed in `Verification.SourceElaboration.Synthesis.OverloadCandidateStage.order` order over `Verification.SourceElaboration.Synthesis.OverloadCandidateStage` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `generalArrayFilter` | When a `GeneralArrayTrigger` is active, filters non-generic matching overloads to drop required-position tuple results when a matching general overload exists (`generalArrayCallee`). | `Synthesis.applyCall`, `Synthesis.generalArrayCallee` |
| 2 | `callableUnionMerge` | Merges a union of single-signature callables into one signature when every arm admits the actual argument count (`armsCall`). | `Synthesis.applyCall`, `Synthesis.armsCall`, `Synthesis.armsCallee` |
| 3 | `arityAndVariadic` | Retains fixed signatures admitting `n` actuals (allowing omissible trailing parameters) and expands variadic and pack-rest signatures to `n`. | `Synthesis.applyCall`, `Synthesis.omissible` |
| 4 | `singleCandidateContextualFit` | Fits literal-bounded arrays, generic tuple actuals (`tupleActual`), and bounded dictionary or tuple literals for a single generic candidate, plus holed actuals (`holedActuals`, also for multi-overload constructors) before binder inference. | `Synthesis.applyCall`, `Synthesis.tupleActual`, `Synthesis.holedActuals`, `Synthesis.fit` |
| 5 | `receiverFilter` | When candidates declare multiple distinct receiver types, retains those whose receiver (at receiver-inferred binders) admits the call's receiver, if any do. | `Synthesis.applyCall` |
| 6 | `guardPromiseOrder` | Orders candidates whose callback parameters match the guard promises of passed actuals ahead of other candidates (`promisesOfActuals`). | `Synthesis.applyCall`, `Synthesis.promisesOfActuals` |
| 7 | `multiOverloadCallbackProbe` | When more than one candidate remains, walks callback literals once against the first candidate's widest parameter signature (using `methodBinders` for unbound callback binders) to probe their types for overload ranking. | `Synthesis.applyCall`, `Synthesis.methodBinders`, `Synthesis.walkLambda` |
| 8 | `multiOverloadLiteralFit` | When more than one non-generic candidate remains (and not retrying), fits object and array literals against the first distinct candidate parameter type they satisfy. | `Synthesis.applyCall`, `Synthesis.fit` |

### Overload ranking tiers

Executed in `Verification.SourceElaboration.Synthesis.OverloadTier.order` order over `Verification.SourceElaboration.Synthesis.OverloadTier` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `fullMatch` | Satisfies binder bounds, admits every walked actual, binds every mentioned non-hidden binder, and admits every probed callback literal. | `Synthesis.applyCall` |
| 2 | `actualsAndPromises` | Satisfies binder bounds, admits every walked actual, and matches every probed callback literal's guard-promise shape. | `Synthesis.applyCall` |
| 3 | `actualsOnly` | Satisfies binder bounds and admits every walked actual (before or after callback binder inference). | `Synthesis.applyCall` |
| 4 | `firstArity` | First arity-compatible candidate in declaration order. | `Synthesis.applyCall` |

### Structural binder matching rules

Executed in `Verification.SourceElaboration.Synthesis.BinderMatchRule.order` order over `Verification.SourceElaboration.Synthesis.BinderMatchRule` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `bareBinder` | Parameter `P` is directly the binder `b` (or a meet naming `b`): yields the actual `A`. | `Synthesis.matchBinder`, `Synthesis.isBinder` |
| 2 | `unionElimination` | Parameter `P` is a union: drops labels of `A` admitted by members not mentioning `b` or matched by sibling binders, then matches the remaining member(s) (trying structured members before bare `b`, falling back per-label). | `Synthesis.matchBinder` |
| 3 | `headApplication` | Parameter `P` applies a type head `H<P₁,…>` and every label of `A` applies the same head `H`: matches argument-wise. | `Synthesis.matchBinder` |
| 4 | `arraySpine` | Parameter `P` has an array or tuple spine: matches required and optional positions by index, or the rest element type against `A`'s elements. | `Synthesis.matchBinder`, `Synthesis.elementAt` |
| 5 | `constructorTarget` | Parameter `P` is a constructor type: matches its first construct signature's result, then its parameters. | `Synthesis.matchBinder` |
| 6 | `dictionaryIndex` | Parameter `P` is a dictionary: matches its index value types against `A`'s elements. | `Synthesis.matchBinder`, `Synthesis.elementAt` |
| 7 | `recordAndMethod` | Parameter `P` is a record (not an array spine): matches stored and view fields, optional fields (without `undefined`), then method results; when `generalArray` is active and the actual's method has a required-position tuple overload, prefers a matching-arity mutable general-array overload over the first overload. | `Synthesis.matchBinder`, `Synthesis.readField`, `Synthesis.memberFor`, `Synthesis.expectsMutableGeneralArray` |
| 8 | `callableTarget` | Parameter `P` is a callable: picks the first signature mentioning `b`, matches its result by matching guard promise, then its parameters when the result yields no candidate. | `Synthesis.matchBinder` |
| 9 | `perLabelFallback` | When `A` is a union of two or more labels and no structured rule matched `A` as a whole, matches each label of `A` individually and joins the results. | `Synthesis.matchBinder` |

### Post-selection call result refinements

Executed in `Verification.SourceElaboration.Synthesis.CallResultRefinement.order` order over `Verification.SourceElaboration.Synthesis.CallResultRefinement` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `freshArrayContext` | When the selected signature states a fresh result and an expected type is present, adopts the first array arm of the expected type whose element type admits the result's elements (`freshAt`). | `Synthesis.applyCall`, `Synthesis.freshAt` |
| 2 | `definedOverloadResult` | When the surrounding construct requires a defined value with no explicit expected type (`requireDefined && hint.isNone`) and an arity-fitting overload returns a subtype of `result \ {undefined}`, proposes the defined slice for `SinglePass` to discharge from bounds facts. | `Synthesis.applyCall` |

### Misfit and alternate-overload retry stages

Executed in `Verification.SourceElaboration.Synthesis.OverloadRetryStage.order` order over `Verification.SourceElaboration.Synthesis.OverloadRetryStage` — **untrusted proposal (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `primaryMisfit` | Re-walks the call with each unadmitted actual (or hint-derived generic argument) contextually typed at its selected parameter; kept when every misfit is admitted. | `Synthesis.exprCall` |
| 2 | `alternateOverload` | For non-generic multi-overload calls whose primary retry fails, tries each remaining arity-compatible overload's parameter list in order until one succeeds with no misfits (`altMisfits`). | `Synthesis.exprCall` |

### Lowering signature arity buckets

Executed in `Verification.SourceElaboration.ArityBucket.order` order over `Verification.SourceElaboration.ArityBucket` — **lowering selection (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `exactArity` | Fixed signatures whose parameter count equals the actual argument count. | `SourceElaboration.selectSignature` |
| 2 | `omittedTrailing` | Longer fixed signatures whose omitted trailing parameters each admit `undefined` (`admitsUndefined`). | `SourceElaboration.selectSignature`, `SourceElaboration.admitsUndefined` |

### Lowering signature preference tiers

Executed in `Verification.SourceElaboration.SignaturePreference.order` order over `Verification.SourceElaboration.SignaturePreference` — **lowering selection (checked by SinglePass)**.

| # | Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `coversAndReceives` | Covers every actual label (`A ⊆ D`) and matches the passed receiver labels (`Rr ⊆ receiver`). | `SourceElaboration.selectSignature` |
| 2 | `coversActuals` | Covers every actual label (`A ⊆ D`), regardless of receiver labels. | `SourceElaboration.selectSignature` |
| 3 | `matchesReceiver` | Matches the passed receiver labels (`Rr ⊆ receiver`), regardless of actual labels. | `SourceElaboration.selectSignature` |
| 4 | `firstCompatible` | First arity-compatible signature in declaration order. | `SourceElaboration.selectSignature` |
<!-- end generated: overload-rules -->
