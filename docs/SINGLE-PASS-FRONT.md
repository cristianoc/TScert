# The single pass's walk rules

The rules by which the [single pass](SINGLE-PASS.md)'s front computes what
it proposes: the store and signatures it lowers, each expression's and
statement entry's type, each function's footprint, and how imports, cells,
classes and narrowing read. The walk is `Synthesis.retypeUnit` over a
unit's flow graphs; its declarations' footprints are the pass's own steps'
(`PassProposals.proposals`).
Every result is a proposal: the pass checks each at its node
([steps and obligations](SINGLE-PASS.md#5-steps-and-obligations)), so no
rule here is trusted, and a rule that proposes too little costs coverage
only. A force named beside a rule (`--force-proposals …`) states the rule's
proposal falsely, and the [controls](SINGLE-PASS-CONTROLS.md#forced-proposals)
require its unit refused. The proposals at loop heads are
[loop heads' proposals](SINGLE-PASS.md#loop-heads-proposals).

## Store and signatures

The store is the fragment's declarations and
annotations, lowered with a type table of the primitives alone
(`fragmentClaims`). Each function's parameters and result are its
annotations' types; its footprint is the one its declaration writes
(`Effects<…>`, with its `@requires` and `@ensures`), else the ordinary
effect. Another function, and an import, is read at that signature; an
import at its declared type, at the footprint its module establishes
where one does ("Imports" below). A function literal whose body the walk sees
change nothing states the footprint keeping values and spines.

## Types

Every expression's and statement entry's type and every
`let`'s storage contract is the walk's (`Synthesis.retypeUnit`), at each
execution point of the unit's flow graphs (`SourceFlow.pointId`), each
point holding its node's sites' expressions and its statement's bindings.
A module constant is read at its initializer's type in the
initialization's walk with its annotation, a module cell at that walk's
storage contract (`Front.withInitTypes`). A call of a generic module value,
a generic class's construction and a `for...of`'s iteration intrinsic are
instantiated at the binders' types the walk gives them
(`instancesFromWalk`); a loop's element is its intrinsic's one binder,
else (a union's iteration) the `value` its stepper yields. An async
literal with an expression body is at the promise its `%AsyncReturn%`
call gives. A binder a resolution qualifies (`%Await%`,
`%AsyncReturn%`, `%PromiseResolve%`, an `Awaited<T>`-resolved one) is
instantiated at its input's type with the certificate that type's form
gives (`Scheme.resolutionCertificate`: a binder of the unit's own scheme
or its observation that binder's, a native promise its payload's where
the binder is resolvable, else observed whatever its payload, a union each
label's, any other label stable), its observation and result the ones the
checked certificate establishes (`Scheme.resolutionInstance`); written
type arguments name its binders but the observations and results.
Structural binder matching (`Synthesis.matchBinder`), candidate filtering,
overload ranking, general-array triggers, result refinements, misfit retries,
and lowering signature preference are generated directly from the executed
Lean policy inductives in
[Overload selection and binder inference](#overload-selection-and-binder-inference)
below; a binder's candidates are combined receiver-first, else by the join of
actual lower bounds (with `U extends T` saturating transitively until finite
sets settle, and callback-parameter-only binders taking their upper-bound
meet). A binder no actual gives is at what
the type expected of the call's value gives it, whether or not that
instance admits the actuals (the call's step decides), else at a
scheme's declared default read at the binders so far (`then`'s `TResult2
= never`), a proposal the
call's instance check decides, else at its bound
read at the binders so far, else at `unknown`. Fresh array literals at generic
tuple positions keep those positions recursively, each value widened.
An actual that is a call, at a parameter placing the call's unbounded
binders at tuple positions (through at most four arrays; of a
construction's signatures, the first placing them so), is walked at that
parameter with those binders as holes: a type naming a hole guides an
array literal (a tuple of the positions it states, a position holding a
hole at its element's own type) and a call, whose instance is read off its
actuals and whose callback is walked at its parameter read at the binders
the call's result gives there, where that names holes in its result alone
(`new
Map(xs.map((x) => [x.k, x]))` is a `Map` of the pairs' types).
A source function's unbounded binder inferred directly from its actuals
widens primitive literal candidates when its result does not return that
binder bare, within the other actuals' and expected result's constraints. Written bounds, explicit seeds and callback-only
candidates retain their types. The instance precedes result allocation;
each existing argument keeps its spine contract.
An ordinary generic constructor supplies its construct signatures at fresh
binders; its actuals supply their instance as for a function call.
A packed generic class's construction reads written callback parameters
before choosing its tuple instance; the tuple parameter's actual supplies
that instance, whose argument lists the existing lowering derives.
A generic method's binder its annotations read as packed (a class
binder at its declaration's packed parameter) is packed in the method's
scheme, its argument lists its own row. A callee of one signature whose rest is a packed
binder's argument lists takes one last spread of a value of that binder
at its own type; the lowering's
`callPacked` checks the operand.
A finite record gives a dictionary parameter no index candidate; an
otherwise unconstrained, unbounded binder there defaults to `unknown`.
Its named fields do not constrain other
own values. Explicit method type arguments seed the instance. An expected union's
unique application of the result's declaration supplies its contextual
type arguments. A rest that is a binder's
argument lists (`...args: T`) binds it at the actuals past the fixed ones,
widened: an argument pack where only the rest uses the binder, else the
tuple of them, whose argument lists the rest's are; an occurrence solely
as a constructor or callback's argument pack supplies no value type. A spread actual of a tuple of required positions
stands for those positions; a spread of any other array for one actual of
its elements, which only a variadic signature taking no more fixed
parameters than the actuals before it admits; into an ordinary call of no
variadic signature, no actual after the first spread runs code. Constructors
admit later actuals that run code, with tuple spreads saved by their
control-flow graph. A slice rest of an array pattern is the call of its
`%RestFrom:k%` at the value, its binder the union of the value's elements
from position `k` on, an optional one's with `undefined`, any other rest the
tuple of the positions after it. An object pattern's rest is a fresh
object of the value's one record's fields but the named keys, at their
types; of any other value, the copies it gives as a spread's operand but
the named keys. An assignment pattern's rest is a pattern's. A nested pattern's value is stated at its span (a parameter's
pattern is a destructuring of the parameter), and a defaulted part that
is a name is read at the field's type at its span. A declaration of a statement declaring several holds the
bindings before it.

## Overload selection and binder inference

Generated directly from the executable Lean policy inductives in
`Synthesis.lean` and `Lowering/Plans.lean` (`verifier --export rules catalog`;
see [GENERATED-SECTIONS.md](GENERATED-SECTIONS.md)). Each rule is an untrusted
proposal or lowering preference whose result `SinglePass` independently checks.

<!-- generated: front-overload-selection -->
### General-array context triggers

Executed in `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.order` order over `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger` via `Verification.SourceElaboration.Synthesis.matchesGeneralArrayTrigger` — **untrusted proposal (checked by SinglePass)**.

#### #1 `expectedMutableArray`

The effective expected type (`exp <|> hints.lookup at_`) contains a mutable general array arm (no required positions) and no required-position tuple arm (`expectsMutableGeneralArray`).

```math
\frac{\mathrm{expectsMutableGeneralArray}_G(\mathrm{expEff})}{\mathrm{matchesGeneralArrayTrigger}_G(\mathrm{generalCalls},\ \mathrm{at\_},\ \mathrm{expEff},\ \mathrm{expectedMutableArray})}\ (\textsf{expectedMutableArray},\ \#1)
```

Declared by `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.expectedMutableArray`; implemented by `Synthesis.matchesGeneralArrayTrigger`, `Synthesis.isGeneralArrayCall`, `Synthesis.expectsMutableGeneralArray`, `Synthesis.hasRequiredTupleArm`.

#### #2 `coalesceOrConditional`

The call flows directly out of the left operand of `??` (recursing through nested `??` and `?:`, `generalTargetSpans`) into a mutable general array context.

```math
\frac{\exists (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{generalCalls},\ \mathrm{fst} = \mathrm{at\_} \land \mathrm{snd} = \mathrm{coalesceOrConditional}}{\mathrm{matchesGeneralArrayTrigger}_G(\mathrm{generalCalls},\ \mathrm{at\_},\ \mathrm{expEff},\ \mathrm{coalesceOrConditional})}\ (\textsf{coalesceOrConditional},\ \#2)
```

Declared by `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.coalesceOrConditional`; implemented by `Synthesis.matchesGeneralArrayTrigger`, `Synthesis.isGeneralArrayCall`, `Synthesis.generalTargetSpans`, `Synthesis.exprAt`.

#### #3 `nonReadOnlyBinding`

An unannotated `const` binding initialized directly from the call has a subsequent aliasing, escaping, storing, or mutating use (`readsOnlyStmts`).

```math
\frac{\exists (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{generalCalls},\ \mathrm{fst} = \mathrm{at\_} \land \mathrm{snd} = \mathrm{nonReadOnlyBinding}}{\mathrm{matchesGeneralArrayTrigger}_G(\mathrm{generalCalls},\ \mathrm{at\_},\ \mathrm{expEff},\ \mathrm{nonReadOnlyBinding})}\ (\textsf{nonReadOnlyBinding},\ \#3)
```

Declared by `Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.nonReadOnlyBinding`; implemented by `Synthesis.matchesGeneralArrayTrigger`, `Synthesis.isGeneralArrayCall`, `Synthesis.readsOnlyStmts`, `Synthesis.arrayReadingMembers`, `Synthesis.stmt`.

**Defining equations & constants** (extracted from Lean):

- `hasRequiredTupleArm` (`Synthesis.hasRequiredTupleArm`): Whether `R` contains any array or tuple arm with required positions (whose required-position invariant forbids shrinking to a mutable general `T[]`).

```math
\begin{aligned}
\mathrm{hasRequiredTupleArm}_G(R) &\triangleq \exists c \in \mathrm{expand}_G(R),\ \mathrm{match}\ c\ \mathrm{with} \\
&\quad \mid \mathrm{refs}(\mathrm{first},\ [],\ \mathrm{views'},\ \_,\ \_,\ \_,\ \_) \Rightarrow \exists \mathrm{val} \in (\mathrm{views}(\mathrm{first}).\mathrm{lookup}(\mathrm{spineField}) \\
&\quad \mathbin{<\!\mid\!>} \mathrm{views'}.\mathrm{lookup}(\mathrm{spineField})).\mathrm{map}(\mathrm{expand}_G),\ (\mathrm{match}\ \mathrm{val}\ \mathrm{with} \\
&\quad \mid [\mathrm{list}(\mathrm{first'},\ [])] \Rightarrow \mathrm{first'}.\mathrm{required} \ne [] \mid \_ \Rightarrow \mathrm{false}) \\
&\quad \mid \_ \Rightarrow \mathrm{false}
\end{aligned}
```

- `expectsMutableGeneralArray` (`Synthesis.expectsMutableGeneralArray`): Whether `expected` contains a mutable general array arm (no required positions) and no tuple arm with required positions: returning a required-position tuple there fails because a mutable general array permits shrinking.

```math
\begin{aligned}
\mathrm{expectsMutableGeneralArray}_G(\mathrm{expected}) &\triangleq \exists \mathrm{val} \in \mathrm{expected},\ \mathrm{let}\ \mathrm{cs} \mathrel{:=} \mathrm{expand}_G(\mathrm{val}) \\
&\quad \mathrm{in}\ \mathrm{let}\ \mathrm{hasMutableGeneral} \mathrel{:=} \exists c \in \mathrm{cs},\ \mathrm{match}\ c\ \mathrm{with} \\
&\quad \mid \mathrm{refs}(\mathrm{first},\ [],\ \_,\ \_,\ \_,\ \_,\ \_) \Rightarrow \exists \mathrm{val'} \in \mathrm{views}(\mathrm{first}).\mathrm{lookup}(\mathrm{spineField}).\mathrm{map}(\mathrm{expand}_G),\ (\mathrm{match}\ \mathrm{val'}\ \mathrm{with} \\
&\quad \mid [\mathrm{list}(\mathrm{first'},\ [])] \Rightarrow \mathrm{first'}.\mathrm{required} = [] \mid \_ \Rightarrow \mathrm{false}) \\
&\quad \mid \_ \Rightarrow \mathrm{false}\ \mathrm{in}\ \mathrm{hasMutableGeneral} \land \neg\mathrm{hasRequiredTupleArm}_G(\mathrm{val})
\end{aligned}
```

- `generalTargetSpans` (`Synthesis.generalTargetSpans`): Call spans whose values flow directly out of an expression (through nullish coalescing and conditional branches) into a mutable general array context.

```math
\begin{aligned}
\mathrm{generalTargetSpans}(x) &\triangleq \mathrm{match}\ x\ \mathrm{with}\ \mid \mathrm{call}(\mathrm{pos},\ \mathrm{callee},\ \mathrm{args},\ \mathrm{spreads},\ \mathrm{typeArgs},\ \mathrm{effectArgs}) \Rightarrow [\mathrm{call}(\mathrm{pos},\ \mathrm{callee},\ \mathrm{args},\ \mathrm{spreads},\ \mathrm{typeArgs},\ \mathrm{effectArgs}).\mathrm{span}] \\
&\quad \mid \mathrm{invoke}(\mathrm{pos},\ \mathrm{callee},\ \mathrm{args},\ \mathrm{spreads},\ \mathrm{typeArgs}) \Rightarrow [\mathrm{invoke}(\mathrm{pos},\ \mathrm{callee},\ \mathrm{args},\ \mathrm{spreads},\ \mathrm{typeArgs}).\mathrm{span}] \\
&\quad \mid \mathrm{coalesce}(\_,\ l,\ r) \Rightarrow \mathrm{generalTargetSpans}(l) \mathbin{+\!+} \mathrm{generalTargetSpans}(r) \\
&\quad \mid \mathrm{ifBody}(\_,\ \_,\ t,\ f) \Rightarrow \mathrm{generalTargetSpans}(t) \mathbin{+\!+} \mathrm{generalTargetSpans}(f) \\
&\quad \mid \_ \Rightarrow []
\end{aligned}
```

- `arrayReadingMembers` (`Synthesis.arrayReadingMembers`): Array member names treated as read-only (non-mutating, non-aliasing) by `readsOnlyExpr`.

```math
\begin{aligned}
\mathrm{arrayReadingMembers} &= [\mathtt{"map"},\ \mathtt{"filter"},\ \mathtt{"every"},\ \mathtt{"some"},\ \mathtt{"forEach"},\ \mathtt{"join"},\ \mathtt{"slice"},\ \mathtt{"at"}, \\
&\quad \mathtt{"indexOf"},\ \mathtt{"lastIndexOf"},\ \mathtt{"includes"},\ \mathtt{"find"},\ \mathtt{"findIndex"},\ \mathtt{"flatMap"}, \\
&\quad \mathtt{"reduce"},\ \mathtt{"reduceRight"},\ \mathtt{"entries"},\ \mathtt{"keys"},\ \mathtt{"values"},\ \mathtt{"concat"},\ \mathtt{"flat"}, \\
&\quad \mathtt{"toString"}]
\end{aligned}
```

### Overload candidate preparation stages

Executed in `Verification.SourceElaboration.Synthesis.OverloadCandidateStage.order` order over `Verification.SourceElaboration.Synthesis.OverloadCandidateStage` — **untrusted proposal (checked by SinglePass)**.

| # | Stage / Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `generalArrayFilter` | When a `GeneralArrayTrigger` is active, filters non-generic matching overloads to drop required-position tuple results when a matching general overload exists (`generalArrayCallee`). | `Synthesis.applyCall`, `Synthesis.generalArrayCallee`, `Synthesis.generalArrayOverloads`, `Synthesis.hasRequiredResult` |
| 2 | `callableUnionMerge` | Merges a union of single-signature callables into one signature when every arm admits the actual argument count (`armsCall`). | `Synthesis.applyCall`, `Synthesis.armsCall`, `Synthesis.armsCallee` |
| 3 | `arityAndVariadic` | Retains fixed signatures admitting `n` actuals (allowing omissible trailing parameters) and expands variadic and pack-rest signatures to `n`. | `Synthesis.applyCall`, `Synthesis.fitsArity`, `Synthesis.expandVariadicCandidate`, `Synthesis.omissible` |
| 4 | `singleCandidateContextualFit` | Fits literal-bounded arrays, generic tuple actuals (`tupleActual`), and bounded dictionary or tuple literals for a single generic candidate, plus holed actuals (`holedActuals`, also for multi-overload constructors) before binder inference. | `Synthesis.applyCall`, `Synthesis.isLiteralLabel`, `Synthesis.tupleActual`, `Synthesis.holedActuals`, `Synthesis.holedActualsDepth`, `Synthesis.fit` |
| 5 | `receiverFilter` | When candidates declare multiple distinct receiver types, retains those whose receiver (at receiver-inferred binders) admits the call's receiver, if any do. | `Synthesis.applyCall` |
| 6 | `guardPromiseOrder` | Orders candidates whose callback parameters match the guard promises of passed actuals ahead of other candidates (`promisesOfActuals`). | `Synthesis.applyCall`, `Synthesis.promisesOfActuals` |
| 7 | `multiOverloadCallbackProbe` | When more than one candidate remains, walks callback literals once against the first candidate's widest parameter signature (using `methodBinders` for unbound callback binders) to probe their types for overload ranking. | `Synthesis.applyCall`, `Synthesis.callableSigsOf`, `Synthesis.widestOf`, `Synthesis.methodBinders`, `Synthesis.walkLambda` |
| 8 | `multiOverloadLiteralFit` | When more than one non-generic candidate remains (and not retrying), fits object and array literals against the first distinct candidate parameter type they satisfy. | `Synthesis.applyCall`, `Synthesis.isLiteralDisambiguationArg`, `Synthesis.fit` |

**Defining equations & constants** (extracted from Lean):

- `hasRequiredResult` (`Synthesis.hasRequiredResult`): Whether a signature's result spine has at least one required tuple position.

```math
\begin{aligned}
\mathrm{hasRequiredResult}_G(a) &\triangleq \exists \mathrm{val} \in \mathrm{spineOf}_G(a.\mathrm{result}).\mathrm{map}(\mathrm{expand}_G),\ \mathrm{match}\ \mathrm{val}\ \mathrm{with} \\
&\quad \mid [\mathrm{list}(\mathrm{first},\ [])] \Rightarrow \mathrm{first}.\mathrm{required} \ne [] \mid \_ \Rightarrow \mathrm{false}
\end{aligned}
```

- `generalArrayOverloads` (`Synthesis.generalArrayOverloads`): Matching non-generic overloads whose result has no required tuple positions, returned only when `c` is non-generic and has at least one required-result overload.

```math
\begin{aligned}
\mathrm{generalArrayOverloads}_G(c,\ \mathrm{As}) &\triangleq \mathrm{if}\ c.\mathrm{binders} \ne [] \lor \neg(\exists a \in c.\mathrm{fixed},\ \mathrm{hasRequiredResult}_G(a))\ \mathrm{then}\ [] \\
&\quad \mathrm{else}\ (\mathrm{let}\ \mathrm{matching} \mathrel{:=} c.\mathrm{fixed}.\mathrm{filter}(\mathrm{fun}\ a \Rightarrow \mathrm{As}.\mathrm{length} \le a.\mathrm{arguments}.\mathrm{length} \\
&\quad \land (\forall D \in a.\mathrm{arguments}.\mathrm{drop}(\mathrm{As}.\mathrm{length}),\ [\mathrm{undefined}] \mathrel{<:} D) \\
&\quad \land (\forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{As}.\mathrm{zip}(a.\mathrm{arguments}),\ \exists A \in \mathrm{fst},\ A \mathrel{<:} \mathrm{snd})) \\
&\quad \mathrm{in}\ \mathrm{matching}.\mathrm{filter}(\mathrm{fun}\ x \Rightarrow \neg\mathrm{hasRequiredResult}_G(x)))
\end{aligned}
```

- `omissible` (`Synthesis.omissible`): A position a call may omit: one whose contract admits `undefined`, also beside a binder (`T | undefined`, which no clause expansion opens).

```math
\mathrm{omissible}_G(A) \triangleq \mathrm{undefined} \in A \lor \mathrm{admitsUndefined}_G(A)
```

- `fitsArity` (`Synthesis.fitsArity`): Whether fixed signature `a` admits `n` actuals (allowing omissible or `undefined`-admitting trailing parameters).

```math
\begin{aligned}
\mathrm{fitsArity}_G(n,\ a) &\triangleq n \le a.\mathrm{arguments}.\mathrm{length} \\
&\quad \land (\forall D \in a.\mathrm{arguments}.\mathrm{drop}(n),\ \mathrm{omissible}_G(D) \lor [\mathrm{undefined}] \mathrel{<:} D)
\end{aligned}
```

- `expandVariadicCandidate` (`Synthesis.expandVariadicCandidate`): Expand a variadic signature `r` to a fixed candidate for `n` actuals (when its pack has a rest element, exact required length with no optionals, or omissible trailing fixed parameters).

```math
\begin{aligned}
\mathrm{expandVariadicCandidate}_G(n,\ r) &\triangleq \mathrm{if}\ r.\mathrm{arguments}.1.\mathrm{length} \le n\ \mathrm{then}\ \mathrm{match}\ \mathrm{expand}_G(r.\mathrm{arguments}.2)\ \mathrm{with} \\
&\quad \mid [\mathrm{pack}(\mathrm{first},\ [])] \Rightarrow (\mathrm{match}\ \mathrm{first}.\mathrm{rest}\ \mathrm{with} \\
&\quad \mid \mathrm{some}(\mathrm{val}) \Rightarrow \mathrm{some}(\langle r.\mathrm{receiver},\ r.\mathrm{arguments}.1 \mathbin{+\!+} \mathrm{replicate}(n - r.\mathrm{arguments}.1.\mathrm{length},\ \mathrm{val}),\ r.\mathrm{result},\ r.\mathrm{effect}\rangle) \\
&\quad \mid \mathrm{none} \Rightarrow \mathrm{if}\ \mathrm{first}.\mathrm{optional} = [] \\
&\quad \land n = r.\mathrm{arguments}.1.\mathrm{length} + \mathrm{first}.\mathrm{required}.\mathrm{length} \\
&\quad \mathrm{then}\ \mathrm{some}(\langle r.\mathrm{receiver},\ r.\mathrm{arguments}.1 \mathbin{+\!+} \mathrm{first}.\mathrm{required},\ r.\mathrm{result},\ r.\mathrm{effect}\rangle) \\
&\quad \mathrm{else}\ \mathrm{none}) \\
&\quad \mid \_ \Rightarrow \mathrm{none}\ \mathrm{else}\ \mathrm{if}\ \forall D \in r.\mathrm{arguments}.1.\mathrm{drop}(n),\ \mathrm{omissible}_G(D) \\
&\quad \lor [\mathrm{undefined}] \mathrel{<:} D\ \mathrm{then}\ \mathrm{some}(\langle r.\mathrm{receiver},\ r.\mathrm{arguments}.1,\ r.\mathrm{result},\ r.\mathrm{effect}\rangle) \\
&\quad \mathrm{else}\ \mathrm{none}
\end{aligned}
```

- `isLiteralLabel` (`Synthesis.isLiteralLabel`): Whether label `l` is a singleton/literal label (`null`, `undefined`, or a literal/finite-set clause), used for literal-bounded array fitting.

```math
\begin{aligned}
\mathrm{isLiteralLabel}_G(l) &\triangleq l = \mathrm{null} \lor l = \mathrm{undefined} \\
&\quad \lor (\mathrm{match}\ \mathrm{expand}_G([l])\ \mathrm{with}\ \mid [\mathrm{boolLit}(\ldots)] \mid [\mathrm{numLit}(\ldots)] \\
&\quad \mid [\mathrm{strLit}(\ldots)] \mid [\mathrm{bigintLit}(\ldots)] \mid [\mathrm{numIn}(\ldots)] \mid [\mathrm{strIn}(\ldots)] \Rightarrow \mathrm{true} \\
&\quad \mid \_ \Rightarrow \mathrm{false})
\end{aligned}
```

- `holedActualsDepth` (`Synthesis.holedActualsDepth`): Recursion depth limit for `placesHoles` in `holedActuals`.

```math
\mathrm{holedActualsDepth} = 4
```

- `promisesOfActuals` (`Synthesis.promisesOfActuals`): Guard values prefer parameters stating their promise among otherwise matching overloads.

```math
\begin{aligned}
\mathrm{promisesOfActuals}_G(\mathrm{As},\ a) &\triangleq \forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{As}.\mathrm{zip}(a.\mathrm{arguments}), \\
&\quad \mathrm{let}\ \mathrm{rows} \mathrel{:=} \mathrm{fst}.\mathrm{toList}.\mathrm{flatMap}(\mathrm{fun}\ A \Rightarrow \mathrm{callSigs}_G(A).\mathrm{map}(\mathrm{fun}\ x \Rightarrow x.\mathrm{effect}.\mathrm{promise}) \mathbin{+\!+} \mathrm{restSigs}_G(A).\mathrm{map}(\mathrm{fun}\ x \Rightarrow x.\mathrm{effect}.\mathrm{promise})) \\
&\quad \mathrm{in}\ \forall \mathrm{val} \in \mathrm{rows}.\mathrm{find}?(\mathrm{fun}\ x \Rightarrow x \ne \mathrm{none}),\ \mathrm{let}\ \mathrm{wanted} \mathrel{:=} \mathrm{callSigs}_G(\mathrm{snd}) \\
&\quad \mathrm{in}\ \mathrm{wanted} \ne [] \land (\forall x \in \mathrm{wanted},\ x.\mathrm{effect}.\mathrm{promise} = \mathrm{val})
\end{aligned}
```

- `callableSigsOf` (`Synthesis.callableSigsOf`): The fixed call signatures of a callable type, stripping `null`/`undefined` union arms so optional callback parameters (`cb?: Visitor`) supply contextual parameter types and preconditions to closure arguments.

```math
\begin{aligned}
\mathrm{callableSigsOf}_G(P) &\triangleq \mathrm{match}\ \mathrm{expand}_G(P).\mathrm{filter}(\mathrm{fun}\ x \Rightarrow x \notin \{\mathrm{null},\ \mathrm{undefined}\})\ \mathrm{with} \\
&\quad \mid [\mathrm{arrs}(\mathrm{arrows},\ \_)] \Rightarrow \mathrm{arrows} \mid [\mathrm{callable}(\_,\ \_,\ \mathrm{arrows},\ \_,\ \_)] \Rightarrow \mathrm{arrows} \\
&\quad \mid \_ \Rightarrow []
\end{aligned}
```

- `widestOf` (`Synthesis.widestOf`): The signature of a callable type taking the most parameters.

```math
\begin{aligned}
\mathrm{widestOf}_G(P) &\triangleq \mathrm{callableSigsOf}_G(P).\mathrm{foldl}(\mathrm{fun}\ \mathrm{best}\ a \Rightarrow \mathrm{match}\ \mathrm{best}\ \mathrm{with} \\
&\quad \mid \mathrm{some}(\mathrm{val}) \Rightarrow \mathrm{if}\ \mathrm{val}.\mathrm{arguments}.\mathrm{length} < a.\mathrm{arguments}.\mathrm{length} \\
&\quad \mathrm{then}\ \mathrm{some}(a)\ \mathrm{else}\ \mathrm{some}(\mathrm{val}) \mid \mathrm{none} \Rightarrow \mathrm{some}(a),\ \mathrm{none})
\end{aligned}
```

- `isLiteralDisambiguationArg` (`Synthesis.isLiteralDisambiguationArg`): Whether argument expression `x` is eligible for multi-overload literal disambiguation (an object allocation or non-spread array literal).

```math
\mathrm{isLiteralDisambiguationArg}(x) \triangleq \mathrm{match}\ x\ \mathrm{with}\ \mid \mathrm{alloc}(\ldots) \Rightarrow \mathrm{true} \mid \mathrm{arrayLit}(\_,\ \_,\ []) \Rightarrow \mathrm{true} \mid \_ \Rightarrow \mathrm{false}
```

### Overload ranking tiers

Executed in `Verification.SourceElaboration.Synthesis.OverloadTier.order` order over `Verification.SourceElaboration.Synthesis.OverloadTier` via `Verification.SourceElaboration.Synthesis.matchesOverloadTier` — **untrusted proposal (checked by SinglePass)**.

#### #1 `fullMatch`

Satisfies binder bounds and admits every walked actual after callback binder inference (`actualsAfter` = `boundsAndActualsSatisfied` at `σa'`), binds every mentioned non-hidden binder (`allMentionedBound` = `allMentionedBindersBound`), and admits every probed callback literal (`callbacksAdmitted` = `callbacksAdmitted` at `σa'`).

```math
\frac{t.\mathrm{actualsAfter} \qquad t.\mathrm{allMentionedBound} \qquad t.\mathrm{callbacksAdmitted}}{\mathrm{matchesOverloadTier}(t,\ \mathrm{fullMatch})}\ (\textsf{fullMatch},\ \#1)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadTier.fullMatch`; implemented by `Synthesis.matchesOverloadTier`, `Synthesis.hiddenBinders`, `Synthesis.mentionsBinder`, `Synthesis.upperOnlyBinders`, `Synthesis.boundsAndActualsSatisfied`, `Synthesis.allMentionedBindersBound`, `Synthesis.callbacksAdmitted`.

#### #2 `actualsAndPromises`

Satisfies binder bounds and admits every walked actual before callback binder inference (`actualsBefore` = `boundsAndActualsSatisfied` at `σa`), and matches every probed callback literal's guard-promise shape (`promisesMatch` = `callbacksPromiseMatch`).

```math
\frac{t.\mathrm{actualsBefore} \qquad t.\mathrm{promisesMatch}}{\mathrm{matchesOverloadTier}(t,\ \mathrm{actualsAndPromises})}\ (\textsf{actualsAndPromises},\ \#2)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadTier.actualsAndPromises`; implemented by `Synthesis.matchesOverloadTier`, `Synthesis.boundsAndActualsSatisfied`, `Synthesis.callbacksPromiseMatch`.

#### #3 `actualsOnly`

Satisfies binder bounds and admits every walked actual before or after callback binder inference (`actualsBefore` or `actualsAfter`).

```math
\frac{t.\mathrm{actualsBefore} \lor t.\mathrm{actualsAfter}}{\mathrm{matchesOverloadTier}(t,\ \mathrm{actualsOnly})}\ (\textsf{actualsOnly},\ \#3)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadTier.actualsOnly`; implemented by `Synthesis.matchesOverloadTier`, `Synthesis.boundsAndActualsSatisfied`.

#### #4 `firstArity`

First arity-compatible candidate in declaration order.

```math
\frac{}{\mathrm{matchesOverloadTier}(t,\ \mathrm{firstArity})}\ (\textsf{firstArity},\ \#4)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadTier.firstArity`; implemented by `Synthesis.matchesOverloadTier`, `Synthesis.applyCall`.

**Defining equations & constants** (extracted from Lean):

- `hiddenBinders` (`Synthesis.hiddenBinders`): Binders hidden from direct inference because a resolution group derives them from an input binder (`c.resolution`).

```math
\mathrm{hiddenBinders}(c) \triangleq c.\mathrm{resolution}.\mathrm{flatMap}(\mathrm{fun}\ x \Rightarrow x.\mathrm{associated}).\mathrm{filterMap}(\mathrm{fun}\ x \Rightarrow c.\mathrm{binders}[x]?)
```

- `mentionsBinder` (`Synthesis.mentionsBinder`): Whether signature `a` mentions binder `b` in its receiver, result, or parameters.

```math
\mathrm{mentionsBinder}(a,\ b) \triangleq \exists x \in a.\mathrm{receiver} \mathbin{::} a.\mathrm{result} \mathbin{::} a.\mathrm{arguments},\ \exists t \in x,\ \mathrm{occurs}(b,\ t)
```

- `upperOnlyBinders` (`Synthesis.upperOnlyBinders`): Binders of `c` occurring in `a`'s receiver or parameters only inside contravariant (non-result) callback parameter positions, so multiple candidates tighten (`B <: A`) rather than widen (`A | B`).

```math
\begin{aligned}
\mathrm{upperOnlyBinders}_G(c,\ a) &\triangleq c.\mathrm{binders}.\mathrm{filter}(\mathrm{fun}\ b \Rightarrow (\exists x \in a.\mathrm{receiver} \mathbin{::} a.\mathrm{arguments},\ \exists t \in x,\ \mathrm{occurs}(b,\ t)) \\
&\quad \land (\forall P \in a.\mathrm{receiver} \mathbin{::} a.\mathrm{arguments}, \neg(\exists t \in P,\ \mathrm{occurs}(b,\ t)) \\
&\quad \lor (\mathrm{let}\ \mathrm{sigs} \mathrel{:=} \mathrm{callSigs}_G(P) \\
&\quad \mathrm{in}\ \mathrm{sigs} \ne [] \land (\forall s \in \mathrm{sigs}, \neg(\exists t \in s.\mathrm{result},\ \mathrm{occurs}(b,\ t))))))
\end{aligned}
```

- `boundsAndActualsSatisfied` (`Synthesis.boundsAndActualsSatisfied`): Whether substitution `σ` satisfies every declared binder bound and admits every walked actual against signature `a` under subtyping check `sub`.

```math
\begin{aligned}
\mathrm{boundsAndActualsSatisfied}(\mathrm{bounds},\ \mathrm{As},\ a,\ \sigma) &\triangleq (\forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{bounds},\ \forall \mathrm{val} \in \sigma.\mathrm{lookup}(\mathrm{fst}),\ \mathrm{val} \mathrel{<:} \mathrm{substitute}(\sigma,\ \mathrm{snd})) \\
&\quad \land (\forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{As}.\mathrm{zip}(a.\mathrm{arguments}),\ \forall \mathrm{val} \in \mathrm{fst},\ \mathrm{val} \mathrel{<:} \mathrm{substitute}(\sigma,\ \mathrm{snd}))
\end{aligned}
```

- `callbacksPromiseMatch` (`Synthesis.callbacksPromiseMatch`): Whether every probed callback literal `L` matches the guard-promise shape required by candidate `a`'s parameter `D`.

```math
\begin{aligned}
\mathrm{callbacksPromiseMatch}_G(a,\ \mathrm{walked}) &\triangleq \forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{walked},\ \exists \mathrm{val} \in a.\mathrm{arguments}[\mathrm{fst}]?, \\
&\quad \mathrm{let}\ \mathrm{ps} \mathrel{:=} \mathrm{fun}\ X \Rightarrow \mathrm{callSigs}_G(X).\mathrm{map}(\mathrm{fun}\ x \Rightarrow x.\mathrm{effect}.\mathrm{promise}) \\
&\quad \mathrm{in}\ (\exists x \in \mathrm{ps}(\mathrm{snd}),\ x \ne \mathrm{none}) = (\exists x \in \mathrm{ps}(\mathrm{val}),\ x \ne \mathrm{none}) \\
&\quad \land (\forall x \in \mathrm{ps}(\mathrm{val}),\ x \in \mathrm{ps}(\mathrm{snd}))
\end{aligned}
```

- `allMentionedBindersBound` (`Synthesis.allMentionedBindersBound`): When callbacks were probed, every non-hidden binder mentioned by `a` must be bound in `σ`.

```math
\mathrm{allMentionedBindersBound}(\mathrm{binders},\ \mathrm{hidden},\ a,\ \mathrm{walked},\ \sigma) \triangleq \mathrm{walked} = [] \lor (\forall b \in \mathrm{binders},\ b \in \mathrm{hidden} \lor \neg\mathrm{mentionsBinder}(a,\ b) \lor \sigma.\mathrm{lookup}(b) \ne \mathrm{none})
```

- `callbacksAdmitted` (`Synthesis.callbacksAdmitted`): Whether every probed callback literal `L` is admitted by candidate `a`'s instantiated parameter `substitute σ D` under subtyping check `sub`.

```math
\mathrm{callbacksAdmitted}(a,\ \sigma,\ \mathrm{walked}) \triangleq \forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{walked},\ \exists \mathrm{val} \in a.\mathrm{arguments}[\mathrm{fst}]?,\ \mathrm{snd} \mathrel{<:} \mathrm{substitute}(\sigma,\ \mathrm{val})
```

### Structural binder matching rules

Executed in `Verification.SourceElaboration.Synthesis.BinderMatchRule.order` order over `Verification.SourceElaboration.Synthesis.BinderMatchRule` — **untrusted proposal (checked by SinglePass)**.

| # | Stage / Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `bareBinder` | Parameter `P` is directly the binder `b` (or a meet naming `b`): yields the actual `A`. | `Synthesis.matchBinder`, `Synthesis.matchBinderFuel`, `Synthesis.isBinder` |
| 2 | `unionElimination` | Parameter `P` is a union: drops labels of `A` admitted by members not mentioning `b` or matched by sibling binders, then matches the remaining member(s) (trying structured members before bare `b`, falling back per-label). | `Synthesis.matchBinder`, `Synthesis.orderUnionArms` |
| 3 | `headApplication` | Parameter `P` applies a type head `H<P₁,…>` and every label of `A` applies the same head `H`: matches argument-wise. | `Synthesis.matchBinder`, `Synthesis.sameHeadArgPairs` |
| 4 | `arraySpine` | Parameter `P` has an array or tuple spine: matches required and optional positions by index, or the rest element type against `A`'s elements. | `Synthesis.matchBinder`, `Synthesis.spineTargetPositions`, `Synthesis.elementAt` |
| 5 | `constructorTarget` | Parameter `P` is a constructor type: matches its first construct signature's result, then its parameters. | `Synthesis.matchBinder`, `Synthesis.ctorMatchPairs` |
| 6 | `dictionaryIndex` | Parameter `P` is a dictionary: matches its index value types against `A`'s elements. | `Synthesis.matchBinder`, `Synthesis.dictValueTarget`, `Synthesis.elementAt` |
| 7 | `recordAndMethod` | Parameter `P` is a record (not an array spine): matches stored and view fields, optional fields (without `undefined`), then method results; when `generalArray` is active and the actual's method has a required-position tuple overload, prefers a matching-arity mutable general-array overload over the first overload. | `Synthesis.matchBinder`, `Synthesis.pickMethodOverload`, `Synthesis.readField`, `Synthesis.memberFor` |
| 8 | `callableTarget` | Parameter `P` is a callable: picks the first signature mentioning `b`, matches its result by matching guard promise, then its parameters when the result yields no candidate. | `Synthesis.matchBinder`, `Synthesis.pickCallableTargetSig`, `Synthesis.pickCallableActualSig` |
| 9 | `perLabelFallback` | When `A` is a union of two or more labels and no structured rule matched `A` as a whole, matches each label of `A` individually and joins the results. | `Synthesis.matchBinder` |

**Defining equations & constants** (extracted from Lean):

- `matchBinderFuel` (`Synthesis.matchBinderFuel`): Structural recursion depth limit for `matchBinder`.

```math
\mathrm{matchBinderFuel} = 6
```

- `isBinder` (`Synthesis.isBinder`): Whether parameter type `P` is directly the bare binder `b` or a singleton meet (`T ⊓ U`) containing `b`.

```math
\mathrm{isBinder}(b,\ P) \triangleq P = [b] \lor (\mathrm{match}\ P\ \mathrm{with}\ \mid [\mathrm{meet}(\mathrm{parts})] \Rightarrow b \in \mathrm{parts}.\mathrm{toList} \mid \_ \Rightarrow \mathrm{false})
```

- `orderUnionArms` (`Synthesis.orderUnionArms`): Union-arm ordering for `matchBinder`: tries structured arms mentioning `b` before bare `b` arms.

```math
\mathrm{orderUnionArms}(b,\ \mathrm{withB}) \triangleq \mathrm{withB}.\mathrm{filter}(\mathrm{fun}\ x \Rightarrow \neg\mathrm{isBinder}(b,\ [x])) \mathbin{+\!+} \mathrm{withB}.\mathrm{filter}(\mathrm{fun}\ x \Rightarrow \mathrm{isBinder}(b,\ [x]))
```

- `sameHeadArgPairs` (`Synthesis.sameHeadArgPairs`): Argument pairs extracted when every label of `A` applies the same type head `h` as parameter `h<ps>`.

```math
\begin{aligned}
\mathrm{sameHeadArgPairs}(h,\ \mathrm{ps},\ A) &\triangleq \mathrm{let}\ \mathrm{same} \mathrel{:=} A.\mathrm{filterMap}(\mathrm{fun}\ a \Rightarrow \mathrm{match}\ a\ \mathrm{with} \\
&\quad \mid \mathrm{app}(\mathrm{head},\ \mathrm{args}) \Rightarrow \mathrm{if}\ \mathrm{head} = h\ \mathrm{then}\ \mathrm{some}(\mathrm{args})\ \mathrm{else}\ \mathrm{none} \mid \_ \Rightarrow \mathrm{none}) \\
&\quad \mathrm{in}\ \mathrm{if}\ \mathrm{same}.\mathrm{length} = A.\mathrm{length} \\
&\quad \mathrm{then}\ \mathrm{ps}.\mathrm{toList}.\mathrm{zipIdx}.\mathrm{map}(\mathrm{fun}\ (\mathrm{fst},\ \mathrm{snd}) \Rightarrow (\mathrm{fst}.\mathrm{toList},\ \mathrm{norm}(\mathrm{same}.\mathrm{flatMap}(\mathrm{fun}\ \mathrm{as} \Rightarrow \mathrm{as}.\mathrm{toList}[\mathrm{snd}]?.\mathrm{map}(\mathrm{fun}\ x \Rightarrow x.\mathrm{toList}).\mathrm{getD}([]))))) \\
&\quad \mathrm{else}\ []
\end{aligned}
```

- `spineTargetPositions` (`Synthesis.spineTargetPositions`): Indexed element targets for an array/tuple spine: required and optional positions by index when any exist, otherwise the rest element type at `none`.

```math
\begin{aligned}
\mathrm{spineTargetPositions}(t) &\triangleq \mathrm{if}\ t.\mathrm{required} \ne [] \lor t.\mathrm{optional} \ne [] \\
&\quad \mathrm{then}\ (t.\mathrm{required} \mathbin{+\!+} t.\mathrm{optional}).\mathrm{zipIdx}.\mathrm{map}(\mathrm{fun}\ (\mathrm{fst},\ \mathrm{snd}) \Rightarrow (\mathrm{fst},\ \mathrm{some}(\mathrm{snd}))) \\
&\quad \mathrm{else}\ [(\mathrm{norm}(t.\mathrm{rest}.\mathrm{getD}([])),\ \mathrm{none})]
\end{aligned}
```

- `ctorMatchPairs` (`Synthesis.ctorMatchPairs`): Result and parameter matching pairs when both parameter label `l` and actual `A` expand to a constructor clause (result first, then zipped parameters).

```math
\begin{aligned}
\mathrm{ctorMatchPairs}_G(l,\ A) &\triangleq \mathrm{let}\ \mathrm{pick} \mathrel{:=} \mathrm{fun}\ x \Rightarrow \mathrm{match}\ x\ \mathrm{with} \\
&\quad \mid [\mathrm{ctors}(\mathrm{signatures},\ \mathrm{variadic},\ \_,\ \_,\ \_)] \Rightarrow \mathrm{signatures}.\mathrm{head}?.\mathrm{map}(\mathrm{fun}\ a \Rightarrow (a.\mathrm{arguments},\ a.\mathrm{result})) \\
&\quad \mathbin{<\!\mid\!>} \mathrm{variadic}.\mathrm{head}?.\mathrm{map}(\mathrm{fun}\ a \Rightarrow (a.\mathrm{arguments}.1,\ a.\mathrm{result})) \\
&\quad \mid \_ \Rightarrow \mathrm{none}\ \mathrm{in}\ \mathrm{match}\ \mathrm{pick}(\mathrm{expand}_G([l]))\ \mathrm{with} \\
&\quad \mid \mathrm{some}(\mathrm{val}) \Rightarrow \mathrm{let}\ (\mathrm{fst},\ \mathrm{snd}) \mathrel{:=} \mathrm{val} \\
&\quad \mathrm{in}\ (\mathrm{match}\ \mathrm{pick}(\mathrm{expand}_G(A))\ \mathrm{with}\ \mid \mathrm{some}(\mathrm{val'}) \Rightarrow \mathrm{let}\ (\mathrm{fst'},\ \mathrm{snd'}) \mathrel{:=} \mathrm{val'} \\
&\quad \mathrm{in}\ (\mathrm{snd},\ \mathrm{snd'}) \mathbin{::} \mathrm{fst}.\mathrm{zip}(\mathrm{fst'}) \mid \mathrm{none} \Rightarrow []) \\
&\quad \mid \mathrm{none} \Rightarrow []
\end{aligned}
```

- `dictValueTarget` (`Synthesis.dictValueTarget`): Target value type for a dictionary index parameter.

```math
\mathrm{dictValueTarget}(\mathrm{ix}) \triangleq \mathrm{norm}(\mathrm{ix}.\mathrm{flatMap}(\mathrm{fun}\ x \Rightarrow x.2))
```

- `pickMethodOverload` (`Synthesis.pickMethodOverload`): Select the actual method overload matched against a record-method parameter in `matchBinder`: when `generalArray` is active and the actual method has a required-position tuple overload, prefer the first matching-arity mutable general-array overload, else fall back to the first overload.

```math
\begin{aligned}
\mathrm{pickMethodOverload}_G(\mathrm{generalArray},\ \mathrm{paramCalls},\ \mathrm{actualCalls}) &\triangleq \mathrm{if}\ \mathrm{generalArray} \land (\exists a \in \mathrm{actualCalls},\ \mathrm{hasRequiredTupleArm}_G(a.\mathrm{result})) \\
&\quad \mathrm{then}\ \mathrm{actualCalls}.\mathrm{find}?(\mathrm{fun}\ a \Rightarrow \mathrm{expectsMutableGeneralArray}_G(\mathrm{some}(a.\mathrm{result})) \\
&\quad \land (\mathrm{paramCalls} = [] \lor (\exists \mathrm{mc} \in \mathrm{paramCalls},\ \mathrm{mc}.\mathrm{arguments}.\mathrm{length} = a.\mathrm{arguments}.\mathrm{length}))) \\
&\quad \mathbin{<\!\mid\!>} \mathrm{actualCalls}.\mathrm{head}?\ \mathrm{else}\ \mathrm{actualCalls}.\mathrm{head}?
\end{aligned}
```

- `pickCallableTargetSig` (`Synthesis.pickCallableTargetSig`): Select the parameter callable signature in `matchBinder`: the first signature mentioning `b` in its result or arguments, else the first signature.

```math
\begin{aligned}
\mathrm{pickCallableTargetSig}(b,\ \mathrm{sigs}) &\triangleq \mathrm{sigs}.\mathrm{find}?(\mathrm{fun}\ s \Rightarrow \exists x \in s.\mathrm{result} \mathbin{::} s.\mathrm{arguments},\ \exists t \in x,\ \mathrm{occurs}(b,\ t)) \\
&\quad \mathbin{<\!\mid\!>} \mathrm{sigs}.\mathrm{head}?
\end{aligned}
```

- `pickCallableActualSig` (`Synthesis.pickCallableActualSig`): Select the actual callable signature in `matchBinder` matching target `s`'s guard promise with at most `s.arguments.length` parameters.

```math
\begin{aligned}
\mathrm{pickCallableActualSig}(s,\ \mathrm{rows}) &\triangleq \mathrm{rows}.\mathrm{find}?(\mathrm{fun}\ a \Rightarrow a.\mathrm{effect}.\mathrm{promise} = s.\mathrm{effect}.\mathrm{promise} \\
&\quad \land a.\mathrm{arguments}.\mathrm{length} \le s.\mathrm{arguments}.\mathrm{length})
\end{aligned}
```

### Post-selection binder-solving phases

Executed in `Verification.SourceElaboration.Synthesis.BinderSolvePhase.order` order over `Verification.SourceElaboration.Synthesis.BinderSolvePhase` — **untrusted proposal (checked by SinglePass)**.

| # | Stage / Rule | Behavior | Implementation |
| ---: | --- | --- | --- |
| 1 | `receiverAndActuals` | Infers binders from `(a.receiver, c.receiver)` (receiver first) and the walked non-callback actuals `(P, A)`. | `Synthesis.applyCall`, `Synthesis.skipsBindFrom` |
| 2 | `contextualHint` | Infers remaining binders from `(a.result, narrowHintToHead a.result H)` when `hint = some H`; adopts the hinted substitution when it admits all walked actuals, or overrides `σ` with receiver+hint when `σ` binds all non-hidden binders and its result is not within `H`. | `Synthesis.applyCall`, `Synthesis.narrowHintToHead` |
| 3 | `callbacksAndActuals` | Walks callback literals against their contextual signatures (using `methodBinders`, `holedCallback`, and `widestOf`), refines binders with `upperOnlyBinders`, offers uses/classes to variable actuals, collects unadmitted actuals into `misfits`, and fits actuals to instantiated parameters. | `Synthesis.applyCall`, `Synthesis.methodBinders`, `Synthesis.upperOnlyBinders`, `Synthesis.walkLambda` |
| 4 | `missingDictIndex` | Binds an unbound, unbounded, non-hidden binder appearing as a dictionary index value type against a plain-record actual (`hasMissingDictIndex`) to `unknown`. | `Synthesis.applyCall`, `Synthesis.hasMissingDictIndex` |
| 5 | `primitiveWidening` | Widens direct-actual primitive binders satisfying `canWidenBinder` when resolution and actual/hint subtyping remain satisfied (`widenActualBinders`). | `Synthesis.widenActualBinders`, `Synthesis.canWidenBinder` |
| 6 | `resolutionCertificates` | Computes checked resolution certificates (`resolutionCertificate`, `resolutionInstance`) for each `c.resolution` group and binds its observation and result binders. | `Synthesis.applyCall` |
| 7 | `unmentionedAndFallback` | Binds unmentioned binders to `[]` (`never`), then resolves each remaining unbound binder in `BinderFallback.order`. | `Synthesis.applyCall`, `Synthesis.mentionsBinder`, `Synthesis.matchesBinderFallback` |

**Defining equations & constants** (extracted from Lean):

- `skipsBindFrom` (`Synthesis.skipsBindFrom`): Whether `bindFrom` skips updating binder `b` (hidden, explicitly seeded, or already bound when receiver-first or mentioned by any fixed receiver).

```math
\begin{aligned}
\mathrm{skipsBindFrom}(c,\ \mathrm{hidden},\ \sigma,\ \mathrm{receiverFirst},\ b) &\triangleq b \in \mathrm{hidden} \lor c.\mathrm{seed}.\mathrm{lookup}(b) \ne \mathrm{none} \lor \sigma.\mathrm{lookup}(b) \ne \mathrm{none} \\
&\quad \land (\mathrm{receiverFirst} \lor (\exists a \in c.\mathrm{fixed},\ \exists t \in a.\mathrm{receiver},\ \mathrm{occurs}(b,\ t)))
\end{aligned}
```

- `narrowHintToHead` (`Synthesis.narrowHintToHead`): When return type `res` is a single head application `h<…>` and hint `H` has a unique arm with head `h`, narrow `H` to that arm before hint binder matching.

```math
\begin{aligned}
\mathrm{narrowHintToHead}(\mathrm{res},\ H) &\triangleq \mathrm{match}\ \mathrm{res}\ \mathrm{with}\ \mid [\mathrm{app}(\mathrm{head},\ \_)] \Rightarrow \mathrm{let}\ \mathrm{same} \mathrel{:=} H.\mathrm{filter}(\mathrm{fun}\ x \Rightarrow (\mathrm{match}\ x\ \mathrm{with} \\
&\quad \mid \mathrm{app}(\mathrm{head'},\ \_) \Rightarrow \mathrm{head'} = \mathrm{head} \mid \_ \Rightarrow \mathrm{false})) \\
&\quad \mathrm{in}\ \mathrm{if}\ \mathrm{same}.\mathrm{length} = 1\ \mathrm{then}\ \mathrm{same}\ \mathrm{else}\ H \mid \_ \Rightarrow H
\end{aligned}
```

- `hasMissingDictIndex` (`Synthesis.hasMissingDictIndex`): Whether binder `b` appears as a dictionary index value type in some parameter paired with a non-empty plain-record actual (no spine).

```math
\begin{aligned}
\mathrm{hasMissingDictIndex}_G(a,\ \mathrm{As},\ b) &\triangleq \exists (\mathrm{fst},\ \mathrm{snd}) \in a.\mathrm{arguments}.\mathrm{zip}(\mathrm{As}),\ \mathrm{match}\ \mathrm{expand}_G(\mathrm{fst})\ \mathrm{with} \\
&\quad \mid [\mathrm{dict}([],\ [],\ [],\ \mathrm{indexes},\ [],\ [],\ \_,\ \_,\ \_)] \Rightarrow \exists \mathrm{val} \in \mathrm{snd},\ (\exists p \in \mathrm{indexes},\ \mathrm{isBinder}(b,\ p.2)) \\
&\quad \land \mathrm{val} \ne [] \land (\forall l \in \mathrm{val},\ \mathrm{spineOf}_G([l]) = \mathrm{none} \\
&\quad \land (\mathrm{match}\ \mathrm{expand}_G([l])\ \mathrm{with}\ \mid [\mathrm{refs}(\_,\ [],\ \_,\ \_,\ \_,\ \_,\ \_)] \Rightarrow \mathrm{true} \mid \_ \Rightarrow \mathrm{false})) \\
&\quad \mid \_ \Rightarrow \mathrm{false}
\end{aligned}
```

- `canWidenBinder` (`Synthesis.canWidenBinder`): Whether binder `b` is eligible for direct-actual primitive widening: unbounded, unseeded, non-hidden, not referenced by any other binder's bound, and not returned bare.

```math
\begin{aligned}
\mathrm{canWidenBinder}_G(c,\ a,\ \mathrm{hidden},\ b) &\triangleq b \in c.\mathrm{widenBinders} \land c.\mathrm{seed}.\mathrm{lookup}(b) = \mathrm{none} \\
&\quad \land (\forall B \in c.\mathrm{bounds}.\mathrm{lookup}(b),\ \mathrm{expand}_G(B) = [\mathrm{source}]) \\
&\quad \land b \notin \mathrm{hidden} \land \neg(\exists p \in c.\mathrm{bounds},\ \exists t \in p.2,\ \mathrm{occurs}(b,\ t)) \land b \notin a.\mathrm{result}
\end{aligned}
```

### Unbound binder fallback rules

Executed in `Verification.SourceElaboration.Synthesis.BinderFallback.order` order over `Verification.SourceElaboration.Synthesis.BinderFallback` via `Verification.SourceElaboration.Synthesis.matchesBinderFallback` — **untrusted proposal (checked by SinglePass)**.

#### #1 `fromHint`

Takes the type inferred from the call's contextual return hint (`hinted`).

```math
\frac{\mathrm{hinted}.\mathrm{lookup}(b) \ne \mathrm{none}}{\mathrm{matchesBinderFallback}(\mathrm{binders},\ \sigma,\ \mathrm{hinted},\ \mathrm{defaults},\ \mathrm{bounds},\ b,\ \mathrm{fromHint})}\ (\textsf{fromHint},\ \#1)
```

Declared by `Verification.SourceElaboration.Synthesis.BinderFallback.fromHint`; implemented by `Synthesis.matchesBinderFallback`, `Synthesis.applyCall`.

#### #2 `fromDefault`

Takes the binder's declared default type substituted under `σ`, when it mentions no remaining binder (`isClosedUnder`). If open, resolution stops without falling through to bounds or `unknown`.

```math
\frac{\begin{gathered} \mathrm{hinted}.\mathrm{lookup}(b) = \mathrm{none} \\ \exists D \in \mathrm{defaults}.\mathrm{lookup}(b),\ \mathrm{isClosedUnder}(\mathrm{binders},\ \mathrm{substitute}(\sigma,\ D)) \end{gathered}}{\mathrm{matchesBinderFallback}(\mathrm{binders},\ \sigma,\ \mathrm{hinted},\ \mathrm{defaults},\ \mathrm{bounds},\ b,\ \mathrm{fromDefault})}\ (\textsf{fromDefault},\ \#2)
```

Declared by `Verification.SourceElaboration.Synthesis.BinderFallback.fromDefault`; implemented by `Synthesis.matchesBinderFallback`, `Synthesis.isClosedUnder`.

#### #3 `fromBound`

Takes the binder's declared upper bound substituted under `σ`, when no default is declared and the bound mentions no remaining binder (`isClosedUnder`). If open, resolution stops without falling through to `unknown`.

```math
\frac{\begin{gathered} \mathrm{hinted}.\mathrm{lookup}(b) = \mathrm{none} \qquad \mathrm{defaults}.\mathrm{lookup}(b) = \mathrm{none} \\ \exists B \in \mathrm{bounds}.\mathrm{lookup}(b),\ \mathrm{isClosedUnder}(\mathrm{binders},\ \mathrm{substitute}(\sigma,\ B)) \end{gathered}}{\mathrm{matchesBinderFallback}(\mathrm{binders},\ \sigma,\ \mathrm{hinted},\ \mathrm{defaults},\ \mathrm{bounds},\ b,\ \mathrm{fromBound})}\ (\textsf{fromBound},\ \#3)
```

Declared by `Verification.SourceElaboration.Synthesis.BinderFallback.fromBound`; implemented by `Synthesis.matchesBinderFallback`, `Synthesis.isClosedUnder`.

#### #4 `defaultUnknown`

Defaults an unconstrained binder with no hint, default, or bound to `unknown` (`source`).

```math
\frac{\mathrm{hinted}.\mathrm{lookup}(b) = \mathrm{none} \qquad \mathrm{defaults}.\mathrm{lookup}(b) = \mathrm{none} \qquad \mathrm{bounds}.\mathrm{lookup}(b) = \mathrm{none}}{\mathrm{matchesBinderFallback}(\mathrm{binders},\ \sigma,\ \mathrm{hinted},\ \mathrm{defaults},\ \mathrm{bounds},\ b,\ \mathrm{defaultUnknown})}\ (\textsf{defaultUnknown},\ \#4)
```

Declared by `Verification.SourceElaboration.Synthesis.BinderFallback.defaultUnknown`; implemented by `Synthesis.matchesBinderFallback`, `Synthesis.applyCall`.

**Defining equations & constants** (extracted from Lean):

- `isClosedUnder` (`Synthesis.isClosedUnder`): Whether type `A` mentions none of the call's binders.

```math
\mathrm{isClosedUnder}(\mathrm{binders},\ A) \triangleq \neg(\exists b \in \mathrm{binders},\ \exists t \in A,\ \mathrm{occurs}(b,\ t))
```

### Post-selection call result refinements

Executed in `Verification.SourceElaboration.Synthesis.CallResultRefinement.order` order over `Verification.SourceElaboration.Synthesis.CallResultRefinement` — **untrusted proposal (checked by SinglePass)**.

#### #1 `freshArrayContext`

When the selected signature states a fresh result and an expected type is present, adopts the first array arm of the expected type whose element type admits the result's elements (`freshAt`).

```math
\frac{\mathrm{hint} \ne \mathrm{none} \qquad \mathrm{inst}.\mathrm{effect}.\mathrm{schema}.\mathrm{normal}.\mathrm{freshResult}}{\mathrm{canRefineFreshArray}(\mathrm{hint},\ \mathrm{inst})}\ (\textsf{freshArrayContext},\ \#1)
```

Declared by `Verification.SourceElaboration.Synthesis.CallResultRefinement.freshArrayContext`; implemented by `Synthesis.canRefineFreshArray`, `Synthesis.freshAt`, `Synthesis.applyCall`.

#### #2 `definedOverloadResult`

When the surrounding construct requires a defined value with no explicit expected type (`requireDefined && hint.isNone`) and an arity-fitting overload returns a subtype of `result \ {undefined}`, proposes the defined slice for `SinglePass` to discharge from bounds facts.

```math
\frac{\begin{gathered} \mathrm{requireDefined} \qquad \mathrm{hint} = \mathrm{none} \qquad \mathrm{defined} \ne [] \\ \mathrm{defined} \ne \mathrm{result} \qquad \exists p \in \mathrm{fitSigs},\ p.\mathrm{result} \mathrel{<:} \mathrm{defined} \end{gathered}}{\mathrm{canRefineDefinedResult}(\mathrm{requireDefined},\ \mathrm{hint},\ \mathrm{result},\ \mathrm{defined},\ \mathrm{fitSigs})}\ (\textsf{definedOverloadResult},\ \#2)
```

Declared by `Verification.SourceElaboration.Synthesis.CallResultRefinement.definedOverloadResult`; implemented by `Synthesis.canRefineDefinedResult`, `Synthesis.applyCall`.

### Misfit and alternate-overload retry stages

Executed in `Verification.SourceElaboration.Synthesis.OverloadRetryStage.order` order over `Verification.SourceElaboration.Synthesis.OverloadRetryStage` — **untrusted proposal (checked by SinglePass)**.

#### #1 `primaryMisfit`

Re-walks the call with each unadmitted actual (or hint-derived generic argument) contextually typed at its selected parameter; kept when every misfit is admitted.

```math
\frac{\forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{misfits},\ \exists x \in \mathrm{args}[\mathrm{fst}]?.\mathrm{bind}(\mathrm{fun}\ x \Rightarrow \mathrm{exprs}.\mathrm{get}?(x.\mathrm{span}).\mathrm{bind}(\mathrm{fun}\ x' \Rightarrow x'.2.\mathrm{toOption})),\ x \mathrel{<:} \mathrm{snd}}{\mathrm{primaryMisfitAdmitted}(\mathrm{args},\ \mathrm{exprs},\ \mathrm{misfits})}\ (\textsf{primaryMisfit},\ \#1)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadRetryStage.primaryMisfit`; implemented by `Synthesis.primaryMisfitAdmitted`, `Synthesis.exprCall`.

#### #2 `alternateOverload`

For non-generic multi-overload calls whose primary retry fails, tries each remaining arity-compatible overload's parameter list in order until one succeeds with no misfits (`altMisfits`).

```math
\frac{\begin{gathered} \mathrm{newMisfits} = [] \\ \forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{alt}.\mathrm{filter}(\mathrm{fun}\ p \Rightarrow p.1 < \mathrm{args}.\mathrm{length}),\ \exists x \in \mathrm{args}[\mathrm{fst}]?.\mathrm{bind}(\mathrm{fun}\ x \Rightarrow \mathrm{exprs}.\mathrm{get}?(x.\mathrm{span}).\mathrm{bind}(\mathrm{fun}\ x' \Rightarrow x'.2.\mathrm{toOption})),\ x \mathrel{<:} \mathrm{snd} \end{gathered}}{\mathrm{alternateOverloadAdmitted}(\mathrm{args},\ \mathrm{exprs},\ \mathrm{alt},\ \mathrm{newMisfits})}\ (\textsf{alternateOverload},\ \#2)
```

Declared by `Verification.SourceElaboration.Synthesis.OverloadRetryStage.alternateOverload`; implemented by `Synthesis.alternateOverloadAdmitted`, `Synthesis.alternateMisfitLists`, `Synthesis.exprCall`.

**Defining equations & constants** (extracted from Lean):

- `alternateMisfitLists` (`Synthesis.alternateMisfitLists`): Candidate alternate parameter lists queued for `OverloadRetryStage.alternateOverload` when a non-generic multi-overload call leaves misfits on its initial walk.

```math
\begin{aligned}
\mathrm{alternateMisfitLists}(\mathrm{retrying},\ c,\ \mathrm{candidates},\ \mathrm{selected},\ \mathrm{misfits}) &\triangleq \mathrm{if}\ \mathrm{misfits} \ne [] \land \neg\mathrm{retrying} \\
&\quad \land c.\mathrm{binders} = [] \land \mathrm{candidates}.\mathrm{length} > 1 \\
&\quad \mathrm{then}\ \mathrm{candidates}.\mathrm{filter}(\mathrm{fun}\ p \Rightarrow p.1 \ne \mathrm{selected}).\mathrm{map}(\mathrm{fun}\ p \Rightarrow p.1.\mathrm{arguments}.\mathrm{zipIdx}.\mathrm{map}(\mathrm{fun}\ (\mathrm{fst},\ \mathrm{snd}) \Rightarrow (\mathrm{snd},\ \mathrm{fst}))) \\
&\quad \mathrm{else}\ []
\end{aligned}
```

### Lowering signature arity buckets

Executed in `Verification.SourceElaboration.ArityBucket.order` order over `Verification.SourceElaboration.ArityBucket` via `Verification.SourceElaboration.inArityBucket` — **lowering selection (checked by SinglePass)**.

#### #1 `exactArity`

Fixed signatures whose parameter count equals the actual argument count.

```math
\frac{p.\mathrm{arguments}.\mathrm{length} = n}{\mathrm{inArityBucket}_G(n,\ p,\ \mathrm{exactArity})}\ (\textsf{exactArity},\ \#1)
```

Declared by `Verification.SourceElaboration.ArityBucket.exactArity`; implemented by `SourceElaboration.inArityBucket`, `SourceElaboration.selectSignature`.

#### #2 `omittedTrailing`

Longer fixed signatures whose omitted trailing parameters each admit `undefined` (`admitsUndefined`).

```math
\frac{n < p.\mathrm{arguments}.\mathrm{length} \qquad \forall A \in p.\mathrm{arguments}.\mathrm{drop}(n),\ \mathrm{admitsUndefined}_G(A)}{\mathrm{inArityBucket}_G(n,\ p,\ \mathrm{omittedTrailing})}\ (\textsf{omittedTrailing},\ \#2)
```

Declared by `Verification.SourceElaboration.ArityBucket.omittedTrailing`; implemented by `SourceElaboration.inArityBucket`, `SourceElaboration.admitsUndefined`, `SourceElaboration.selectSignature`.

**Defining equations & constants** (extracted from Lean):

- `admitsUndefined` (`SourceElaboration.admitsUndefined`): Label 3 is `undefined`: see `SourceTypes.initial`. A position a call may omit is one whose declared contract admits that value, because `undefined` is what the machine binds there.

```math
\mathrm{admitsUndefined}_G(A) \triangleq \exists x \in \mathrm{expand}_G(A),\ x \in \{\mathrm{undefined},\ \mathrm{unknown}\}
```

### Lowering signature preference tiers

Executed in `Verification.SourceElaboration.SignaturePreference.order` order over `Verification.SourceElaboration.SignaturePreference` via `Verification.SourceElaboration.matchesSignaturePreference` — **lowering selection (checked by SinglePass)**.

#### #1 `coversAndReceives`

Covers every actual label (`A ⊆ D`) and matches the passed receiver labels (`Rr ⊆ receiver`).

```math
\frac{\mathrm{actualsCovered}(\mathrm{As},\ p) \qquad \mathrm{receiverCovered}(\mathrm{Rr},\ p)}{\mathrm{matchesSignaturePreference}(\mathrm{As},\ \mathrm{Rr},\ p,\ \mathrm{coversAndReceives})}\ (\textsf{coversAndReceives},\ \#1)
```

Declared by `Verification.SourceElaboration.SignaturePreference.coversAndReceives`; implemented by `SourceElaboration.matchesSignaturePreference`, `SourceElaboration.actualsCovered`, `SourceElaboration.receiverCovered`, `SourceElaboration.selectSignature`.

#### #2 `coversActuals`

Covers every actual label (`A ⊆ D`), regardless of receiver labels.

```math
\frac{\mathrm{actualsCovered}(\mathrm{As},\ p)}{\mathrm{matchesSignaturePreference}(\mathrm{As},\ \mathrm{Rr},\ p,\ \mathrm{coversActuals})}\ (\textsf{coversActuals},\ \#2)
```

Declared by `Verification.SourceElaboration.SignaturePreference.coversActuals`; implemented by `SourceElaboration.matchesSignaturePreference`, `SourceElaboration.actualsCovered`, `SourceElaboration.selectSignature`.

#### #3 `matchesReceiver`

Matches the passed receiver labels (`Rr ⊆ receiver`), regardless of actual labels.

```math
\frac{\mathrm{receiverCovered}(\mathrm{Rr},\ p)}{\mathrm{matchesSignaturePreference}(\mathrm{As},\ \mathrm{Rr},\ p,\ \mathrm{matchesReceiver})}\ (\textsf{matchesReceiver},\ \#3)
```

Declared by `Verification.SourceElaboration.SignaturePreference.matchesReceiver`; implemented by `SourceElaboration.matchesSignaturePreference`, `SourceElaboration.receiverCovered`, `SourceElaboration.selectSignature`.

#### #4 `firstCompatible`

First arity-compatible signature in declaration order.

```math
\frac{}{\mathrm{matchesSignaturePreference}(\mathrm{As},\ \mathrm{Rr},\ p,\ \mathrm{firstCompatible})}\ (\textsf{firstCompatible},\ \#4)
```

Declared by `Verification.SourceElaboration.SignaturePreference.firstCompatible`; implemented by `SourceElaboration.matchesSignaturePreference`, `SourceElaboration.selectSignature`.

**Defining equations & constants** (extracted from Lean):

- `actualsCovered` (`SourceElaboration.actualsCovered`): Every actual label appears in its parameter's label union (`A ⊆ D`).

```math
\mathrm{actualsCovered}(\mathrm{As},\ p) \triangleq \forall (\mathrm{fst},\ \mathrm{snd}) \in \mathrm{As}.\mathrm{zip}(p.\mathrm{arguments}),\ \forall a \in \mathrm{fst},\ a \in \mathrm{snd}
```

- `receiverCovered` (`SourceElaboration.receiverCovered`): Every receiver label appears in the signature's receiver union (`Rr ⊆ receiver`).

```math
\mathrm{receiverCovered}(\mathrm{Rr},\ p) \triangleq \forall a \in \mathrm{Rr},\ a \in p.\mathrm{receiver}
```
<!-- end generated: front-overload-selection -->

## Function literals

A body has no type; an expression body the parser
writes as statements (a guard's Boolean return, `booleanReturn`) shares
its expression's span, which keeps the expression's type. A function literal
passed as an actual takes its unwritten parameters' types from its
parameter's signature taking the most parameters; any other literal is at
its written parameters and receiver (a method's `this`). Its body reads each binding
it captures that a slot holds (`cellLocals`: the unit's or an enclosing
literal's) at its type where the literal is made, one a cell holds at its
declared type; `--force-proposals captures` reads a
cell's at its type there too, the adversarial proposal. A literal of no
rest that is not a guard is stated at its own parameters' row and, beside
it, at each signature the expected callable states binding more
parameters whose leading ones are within its own (variadic: at least as
many), each at its own result and effect, each offered row at the offered signature's
result where the body's is within it (`{s with call_effect}`), a use's
offer at the literal's own leading parameters (`discarded_signature`);
where the expected signature's leading
parameters differ from its own in representation, at that signature alone. A constant holding
a literal of no type parameters and no rest, unannotated or annotated at
one signature, read where one fixed signature binding more parameters
whose leading ones are within the literal's is expected (an argument, an
annotated binding, a return), offers the literal that signature
(`closure_offer`). A module constant, unannotated, holding a literal of
no type parameters, rest, defaults or guard whose result is written, is
also at its signature extended by a rest of `unknown`, its code
discarding the further actuals, as a module function's slot is. Where a unit's walk finds such an offer, the unit is
walked once more with each offered row stated at its literal, the walk's
one retry, at most one walk beyond the first.
`--force-proposals offers` offers every longer signature whatever its leading
parameters, the adversarial proposal. A defaulted parameter is offered
with `undefined`, bound in the body at its type less `undefined` joined
with its default's (a parameter of `unknown` at `unknown`), its default
made at that type at the literal's entry, before the body, its effect the literal's
(`--force-proposals defaults` leaves it out, the adversarial proposal). A
literal with an array rest is stated at its rest arrow, the pack of the
rest's element, at its written effect else the ordinary one
(`ClosureSetup`'s own signature of an array rest); a rest of a tuple of
required positions is one fixed parameter per position. Its effect is the one
it writes (`Effects<…>`); else the projection of its body's per-exit
summary ([definition and application rules](SOURCE-ELABORATION.md#definition-and-application-rules)):
each write at the grade its rule accepts (an assignment of a binding it does
not declare or a field write the values, `x ??= v` of such a binding whose
`v` changes nothing `init`; an element write the values and a spine's
growth; an array's `length` both), each call at its instance's per-exit
contract read below the call's entry, the spine of a constant holding a
spine the run allocated (one initialized by a call whose instance states a
fresh result, or by such a constant) discharged; a `for...of` each step of
its stepper's first signature, its receiver the iterator the call made
(`--force-proposals steps` leaves the steps out, the adversarial proposal);
composed along its control flow (an untrusted heuristic); its footprint the normal exit's bound, a
throw bounded where the exceptional exit's bound is within it; and an expression body that is a
call whose instance states a fresh result states one. `--force-proposals fresh` takes every named receiver as
such a constant, the adversarial proposal. A
generic function literal (one writing type parameters, a class's generic
method included) is claimed at the scheme its annotations state, before
its unit's walk: its binders its own, each bound its written one; its
receiver its written `this`, an arrow's every value; its parameters and
result as written, a defaulted parameter with `undefined`, an array rest
its element; its effect its written one, else, for an expression body
that with its defaults calls nothing (`Synthesis.mayCall`), keeping values
and spines and bounding its throws, else the ordinary effect. Its scheme row and binder
rows are `Scheme.closureRows`', so its annotations, and its body's walk,
read each binder as a rigid row; the walk states it at that scheme where
its body's effect is within the scheme's, and states a call of a local
holding a scheme with its callee at the call's instance (`closureRows`'
instances): a binder's row that is a meet (a bounded binder, `T extends
U` reading `T ⊓ U`) at the one clause row holding the meet of its
binders' types' clauses with the row's own (`SchemeInstances.meetOk`), and
elsewhere a meet naming several binders at the type every other's labels
include; a scheme's rest is stated at the argument pack of its positions
read at the binders, a binder's meet row there at the binder's type
itself, the labels a spread's spine must hold (`SpreadsInto`). An unwritten result whose parameters contain no nested scheme is
proposed by a preliminary body walk
, then checked at the scheme’s rigid
rows with the body. A result that this walk cannot determine supplies no
scheme. Any generic literal a walk meets before the scheme rows are made (a
declaration's footprint, the initialization's walk), is walked at its own
parameters as any other literal. A
callback is stated at that effect on every row it offers, never at its
parameter's (its throw unbounded where the parameter's exceptional exit is). Of a call's several
signatures, each callback is walked first at the first one's parameter
under the binders its receiver and other actuals give, and the signature
chosen is the first whose parameters admit the walked actuals and whose
callback parameter each callback's type is within (the checker's
subtyping of arrows, which bounds the callback's effect by the
parameter's), in the store after those walks, with every binder it
mentions bound; where none admits a
callback, the first stating each callback's promise, else the first
admitting the other actuals, the callback at its own effect, which the
pass then refuses. A binder the chosen signature does not mention is at
the empty type. `--force-proposals callbacks` chooses the first signature and
states each callback at its parameter's effect, the adversarial
proposal. A callback whose parameter is a binder another actual's
parameter takes at a position of one of its methods is walked at the
callable the actual's method of that key takes there: of its signatures
of that arity taking a callable there, the last whose effect covers the
parameter's method's, else the first (a string's `replace` dispatching to
a native regex's `[Symbol.replace]`); the
binder is then read off the walked callback. The binders a
callback's result would give are first read off the type expected of the
call's value, where that instance admits the actuals. An empty array
literal in a callback's body is made at no expected array naming a binder
of the call that no actual has given a type yet: it keeps its own type,
an array of no element, and the binder is read
off the callback's other returns. A written type
guard or assertion is stated with its promise, its result the guarded
type, and also at its own parameters. A constant holding a function
literal that reads it is walked with the constant at its written type,
else at its written signature keeping values and spines and bounding its
throws, raised to the type the walk gives the literal until the two
agree, at most four rounds. Its self reads offer the literal longer signatures as any read
of a constant holding a literal does; where the walk
states offered rows at the literal, the constant is read at the type the
walk gives the literal, those rows included, written or not. Its own check decides it ([a footprint](SINGLE-PASS.md#a-footprint)).
A field of an object literal at a key the expected record states as a
method is walked at the callable a read of that method bound to the
record is, its signatures the method's: a literal there is stated at each of them
binding more parameters, an iterator's `next` at `(value) => …` beside
its own row. A generic function literal at a key the expected record
states as a scheme is allocated at that scheme, the store's contract the
annotation's; the allocation's typing checks the
literal's own scheme within it.
A constant holding such a literal, read where one variadic signature of
an element rest binding at least as many fixed parameters is expected,
offers the literal that signature at its own leading parameters
(`closure_offer`). A literal walked with no
expected type (a field of an argument's object literal) is stated,
beside its own row, at the rows the parameter's callable offers it once
the call's instance is chosen (`fit`, `contextRows`).
A constant holding a class value whose constructor's body returns an
allocation last, read where a constructor type is expected (a
dictionary's field at its index's value, less the `undefined` of an
absent read), is offered: each method of its
prototype chain a constant of a literal holds, the signature the
expected instance's member states binding more parameters, at the
class's instance as receiver; and the class value, the construct
signature giving that instance, at that signature's parameters where it
binds more than the constructor, else at the constructor's; a variadic
construct signature of an element rest as it is. A class value is held at its
own construct signatures, the offered ones among them, as a callable is;
the constructor's code is checked at each (`ClosureSetup`).
A member stating its signatures at several receivers (an array's methods
at a dense and at a sparse array) is called at those whose receiver
admits the walked receiver, each callback walked first at the first of
them, and its type at the call states those rows.
A call whose instance's result is the empty type, under no handler and
in no async body, changes nothing on a normal return, for a literal's
effect and for a declaration's footprint; its throw is its signature's. Under a handler or
in an async body its throw is caught and the heap it leaves is a normal
return's: the call changes what its instance's footprint states.
`--force-proposals no-return` reads it as changing nothing there too, the
adversarial proposal.
A synchronous throw operand outside a handler or finalizer contributes
only its exceptional effect, since it has no normal exit. A finalizer’s body and handler retain those effects:
the finalizer may replace a throw with a normal return.

## Declarations

Each function a wanted unit reaches, callees first, is proposed what its
own checked steps establish (`PassProposals.proposals`). Its member is
planned with every function proposed before it at its proposal and every
other at its written effect, else at the ordinary effect, and run by the
single pass with its footprint open, its loop heads' facts settled as its
check settles them (`inferredSettle`). The pass certifies a closed footprint
by three routes (direct, regional, and closed-spec), and proposal inference
reads the same three. On the direct and regional routes, each visited step
$`n`$ has a local summary $`\ell_r(n)`$, a closed bound at each exit. On the
direct route it is read
from the step's visit's certificate (`SinglePass.StepCertificate`): at each
exit the meet of the closed bounds of the exit specifications the step's
rules establish, `top` where none bounds it (`PassProposals.localSummary`),
its normal exit unreached where its result type is empty.
On the regional route it is the least of the step's alternatives (the
closed check, a call's frame, an element write's frame:
`ArgumentRegionGraph.checkClosedNode`, `callStep`, `elemWriteStep`), on normal
return and with the throw bounded, each frame rebased to the entry through
the regional facts (`Footprints.rebaseAll`) and read in the closed language.
A route's summary composes its steps' local summaries over the graph
(`PassProposals.composeGraph`): the bound $`p_n`$ of the paths reaching
node $`n`$ is the join, over its predecessors $`m`$ and over the handled
throws reaching it, of $`p_m \sqcup \ell_r(m).\mathsf{n}`$ and
$`p_m \sqcup \ell_r(m).\mathsf{x}`$; the normal exit joins
$`p_n \sqcup \ell_r(n).\mathsf{n}`$ at the returns, the exceptional exit
$`p_n \sqcup \ell_r(n).\mathsf{x}`$ at the nodes with no handler. Where
the member qualifies for closed-spec certification
(`MemberRun.tryClosedSpecLazy` / `MainAcceptedAt.closedSpec`: not polymorphic,
no stated fresh spine, spine regions, fine-grained spec, or confined entry)
and the direct route's normal bound is strictly above keep/keep and not
already forced by non-path call frames on returning paths, the third route
reuses the direct walk with hoisted graph precomputation
(`EffectSpecCheck.proposeTablePrecomp`, `EffectSpec.ofFootprint`,
`SinglePass.checkWalkEffectSpecFast`) and probes componentwise over the closed
lattice below the direct bound to discharge mutations confined to fresh local
objects, fresh array regions, fresh view buffers, or fine-grained callee specs
(skipping the regional walk when keep/keep is already reached, and committing
for a fresh-spine return only when `freshRegion` also certifies). The regional
route wins over the direct route when its normal bound is strictly below the
direct route's, and the closed-spec route wins over both when its normal bound
is strictly below theirs:

```math
\frac{S_r=\mathrm{compose}(\ell_r)\quad r\in\{\mathsf{direct},\mathsf{regional}\}\quad S_{12}=\begin{cases}S_{\mathsf{regional}} & S_{\mathsf{regional}}.\mathsf{n}\sqsubset S_{\mathsf{direct}}.\mathsf{n}\\ S_{\mathsf{direct}} & \text{otherwise}\end{cases}\quad S_{\mathsf{spec}}=\mathrm{closedSpec}(f)}
     {\mathrm{propose}(f)=\begin{cases}S_{\mathsf{spec}} & S_{\mathsf{spec}}.\mathsf{n}\sqsubset S_{12}.\mathsf{n}\\ S_{12} & \text{otherwise}\end{cases}}\ \textsf{steps-footprint}
```

A plan reads the proposal's projection:
the normal bound, its throws bounded where the exceptional bound is within
it and it is less than the ordinary effect. A function is proposed nothing
where its footprint is the ordinary effect or one of its runs stops. The same rule
covers a generic function and one with a rest parameter.

A self-recursive function's own reads, a per-exit summary of its normal
and exceptional bounds, start at both exits keeping everything and are
joined exit by exit with what its steps establish until each exit they
establish is within the one read (`ClassSummary.within`, a weakening at each
exit, `ClassSummary.within_weakens`),
$`I_0=\bot,\ I_{n+1}=I_n\sqcup T_f(I_n)`$: a round that does not stop raises
a component of an exit's bound, at most 4 for each of the 3 components of
the 2 exits, so at most 25 rounds reach both exits at `top` and stop. Stand-ins and recursion assumptions carry that summary.
The plan reads its projection (`ClassSummary.project`). A member of a cycle of two or more functions reads
the members not yet proposed at their written effect, else at the ordinary
effect. A function whose
result annotation can state a returned function's footprint
(`resultWithFootprint`: one function type of fixed signatures stating no
effect, throw bound or promise) is proposed, beside its footprint, the join
of the footprints of the signatures of the checked type of the value each
of its returns returns, as the footprint of the function it returns; its
callers read it, its returns establish it
(`resultWithFootprint`); `--force-proposals results` proposes it keeping values
and spines, the adversarial proposal (the controls
`returned-closure-footprint` `countLetters`, accepted unforced, and
`invalid-returned-closure-footprint` `lastRead`). Where the initialization
calls a function so proposed, the proposals are computed once more, the
initialization's walk typing the module values at the first proposals. A guard or an
assertion function is proposed like any other, its promise kept. A function
with a written effect keeps its footprint and throw bound, its steps
proposing its returned function's footprint; an async function keeps the
ordinary effect, by the language. The front states each proposal at the function's claim and
slot (`Front.withStandIns`): its callers read it and its own unit
establishes it.

## Imports that never return

An import of one fixed signature whose
declared result is the empty type, stating no promise, is read at the
footprint keeping values and spines (`Front.withNeverImports`): it has no
normal return, so its normal return meets every footprint; its throws
stay unbounded. The reading rests on the declared result, as every read
of the import does. An intrinsic (`%…%`) keeps its reviewed contract.
Pretext's `x ?? missing()` is the case: with it the functions calling
`missing` are proposed their own footprints.

## Imports

An import is read at the footprint its module establishes
where the fragment alone resolves it to a function of a module the fragment
lists (`Claims/Imports.lean`, `resolveRead`;
[certified imports](SOURCE-CONTRACTS.md#certified-imports)): its
declaration identity names that module, the function is the module's of the
declaration's name whose name lies within the declaration's span (a default
import's declaration names the function, a re-export's the module declaring
it; a function the parser leaves out, `absent`, is none), its binding is
stable (no code of its module writes it), and no other import binds its
local name; the entry's rows and the importer's reading of the import
correspond by the store-map checks (`FilePlans.refuseRows`). Only the reads the code the selected units reach mentions
are resolved, a module's top-level code counted where its functions read a
name it binds (`reachMentions`); a module's own imports are resolved the
same way, recursively. The modules are planned callees first, each from
its own fragment (`fragmentPlansWithModules`): its imports at what the
modules planned before establish, a module on a cycle with its reads of
the modules not yet planned at the ordinary effect; each function read
proposed the footprint its steps establish (`PassProposals.proposals`) or
the one it writes. Of the importer's functions reached, an async one, read
at the ordinary effect by the language, adds no names: its body is neither
run nor checked for the selected units. Before the modules are planned,
the reads are resolved from the importer down, a round at a time, each
module's front built once and kept for its plans (`Front.withQualified`):
a function read whose walk with every import at the least footprint
(keeping values and spines, bounding its throws) proposes the ordinary
effect is at the ordinary effect, and its module is planned for it no
further, nor are the modules only its code reads (first its own walk with
every module value at that footprint, then the walks of what it reaches, each function
returned at the least footprint too); nothing is so decided in a module
whose initialization calls a function returning one, whose values hold
the returned functions at the ordinary effect there. That its walk
at any established footprints proposes the ordinary effect too rests on
the walk's grades being monotone in its callees' footprints, conjectured;
where it fails, the read is at the ordinary effect, which needs no check.
The groups of the functions proposed more than the ordinary effect, and
every group they reach, are checked by the pass (in the interface stage,
[module interfaces](STAGE-STORE.md#single-pass-module-interfaces), or in
the importer's invocation), each verdict on its own line as the unit
`module:<location>#<unit>`, its loop heads' facts inferred (input slots,
implications, regional tables, `computedGiven`) and its region separations
proposed (`withFreshApart`) as for the file's own units. A read is at its proposal where
the function's group and every group it depends on, of its module and of
the modules it reads, was accepted there; the importer's units that
mention the read list that group in `depends`. Every other import, one
of no module fragment (a declaration file, a package), one the fragment
does not resolve, one of a module whose plans fail, and one whose
proposal is the ordinary effect or is not established, is at its declared
type with the ordinary effect (but the reading of an import that never
returns). The declared type is what the importer reads in every case;
only the effect rests on the module's check. `--force-proposals imports` proposes
every function read keeping values and spines and bounding its throws,
the adversarial proposal: the controls `certified-value-import`
`tallies` (accepted unforced) and `invalid-certified-write-value-import`
`zeros` are refused under it, each at its module's refusal of `tally`
and `drop`, which change the heap.

## Cells

A binding the unit assigns and holds in no slot (a module
binding, one a closure shares, every `let` of a module's initialization)
is narrowed by its own assignment and by tests, as a slot is, until a
statement changes a value location other than by assigning that binding:
from the next statement on it is at its declared type, whether or not the
walk has met an assignment of it. What a cell currently holds is a current-content fact,
which no step keeps across a write without a separation
([no general frame rule](FOOTPRINTS.md#support-and-respect)).
A handler's entry
and a finalizer's entry on a throw's route state each cell at its
declared type, and so does a return's route through a finalizer where
evaluating the returned value changes a value location: a throw keeps no
current-content fact (`ControlFlow.handlerFacts`). `--force-proposals cells` keeps the narrowing,
the controls `module-cache-keeps-lengths` `count`, `fresh-separation`
`handlerCell` (a shared `let` at a handler's entry) and
`module-cells-written-in-turn` `aside` (two module cells at a finalizer's
entry, on the throw's route and the return's).

## Early bindings

Each early binding of a statement list (the flow
graph's `.early` node) is bound from the list's entry on at its written
contract: its annotation, else its function literal's written receiver,
parameters (a defaulted one admitting `undefined`) and result at its
written effect, else the ordinary one; that is its storage contract. It
stays at that contract after its declaration, which writes its cell, every
later read checking the cell's contents against it; `--force-proposals early` holds it at
its initializer's type, the control `early-bindings` `count`. A
`return`'s value holds the statement's bindings at its own position,
where a finalizer holds the return.

## Finalizers

The flow graph copies a `finally` block per route that
leaves the `try` (`SourceFlow.sequence`). The copies of the normal
completion, the throw and each `break` or `continue` share one entry per
statement: the join of the statement's normal completion, the bindings a
throw of its body or handler leaves (each binding they assign at its
declared type) and each such jump's. A return's copy is walked from the
return's bindings, its statements' entries read by that copy's points
(a point whose scope holds `%return@p%`). A loop's close (the
iterator's `return` that a `for...of` over a program's iterable calls
when a `return` leaves it) is such a finalizer: each return's copy is
walked from the return's bindings, and the return's held value holds that
copy's completion. After the finalizer, its
bindings hold at the statement's start (the rethrow), at each return's
held value (that return's copy's), and for each jump; where a copy never
completes, these are at the empty type.

## Regions

A function whose statement states spine regions is
proposed at `top`; the regional check of its own regions certifies the
statement.

## Classes

A class value is the construct signature of its
constructor's written parameters and instance (its written result), with
its static fields, each at the class binding's annotation's type where it
states one. A fresh constructor (a class binding `C.[[class]]`) has first
the signature giving the instance its body allocates, its tail
allocations stating their own keys exactly; a class value whose code is
a constructor an earlier class value of its declaration was walked at
has that one's signatures. An allocation holding a prototype link states
its own keys exactly, the link at its walked type and each other key at
the expected record's field. A copy (`{ ...o }`) whose sources each state
their own keys exactly, with no optional field, states its own keys
exactly. Where a type is expected, each copy an object literal with spreads gives
is made at the first member of it whose field at each named key the part
is within, its named fields at that member's, where the copy is within
the member (`--force-proposals objects` states the expected type itself).
A copy (`{ ...o }`, `Object.assign`) is the union of the
copies its parts give: a named field set in each, a spread merged into
each once per label of its operand (a record's fields but its prototype
link and a key it also states as a method, a key two operands of an
intersection state at the field within the other's; a class value's
static fields; nothing from a primitive; no stated key from a string or a
function of no fields; a function's fields, open; a dictionary's string
fields, its string index the type of every other own string key and its
symbol index every symbol key's, two indexes of one key class, an
intersection's, not handled), a key the source surely has at its type,
one it may have at the union of both, or at a side's index, one either
may hold at an unknown type dropped; where a side states an index and
each says what it gives under every key of its class, the copy states
the index at the union of both sides' and that class's fields', and
each such field at it.
The initialization's generic closures, a generic class's methods among
them (each quantifying the class's binders, `C."m"#classI`), are claimed
at the schemes their annotations state, as scheme rows, before its walk
types the values holding them. A read off a generic class's name (a
static field) reads the class at an instance, each binder at its bound
(`unknown` where it states none), recorded as the read's type arguments;
a bound reading another binder is not handled there.
A fresh call bound to an unannotated constant and followed by an alias
or a mutating member use selects a matching overload whose result has no
required array positions, where one exists. The call creates that spine contract;
later uses retain it. Other uses retain their existing result proposal.
A member `o.m` of a union of objects each stating it at the same signatures
(a host family's node kinds, each its own receiver) is that member with
every member's receivers and schemes; each stating it at one signature of
no promise, binders or rest, all taking the same parameters at the same
effect, it is that signature returning the union of their results. Any other member of a union is read arm by arm,
each arm's member at that arm's receiver (its own or its prototype's) or
its field, the union of them: a union of callables.
A call of a union of callables, each arm of one fixed signature and no
binders, is each arm's call: every arm's count admits the actuals, each
actual is made at the parameter every arm states at its position, else at
its own type, and the value is the union
of the arms' results; for a declaration's footprint it is a call of no one
instance, changing anything and leaving a throw unbounded. `--force-proposals arms` states the first arm's signature alone,
the adversarial proposal. A bounded binder's value is called at its bound.
An array arm's `length` is a number beside the other arms' reads.
A keyed read `o[k]` is an array's or a string's element, an object's
field at each name the key may spell (its string literals, its numbers
that are array indices: an enum's reverse map, a record at a
literal-union key), else its index (a dictionary's, with `undefined`).
A member of a receiver typed by a bounded binder is read through the
bound (`Plans.boundOf`). A function's `toString` is `Function.prototype`'s. A member read the
read rule refuses at the walked receiver's type (a member no contract of
it states, a key no index constrains, a primitive's prototype stating
none: `readCell`) is the unit's refusal at that read, a call of one
callable none of whose signatures admits the actuals' count (the
lowering's `selectSignature`; a construction of a class of no binders, a
value of no call signature such as `Function`, and a variadic signature
whose argument lists are the empty type admitting none) the unit's
refusal at that call, and so is a call of a union of callables an arm of
which does not admit the count, a call of a union an arm of which states
no call signature (the lowering's split names an arrow at every arm), a
spread of an intersection of two operands with index signatures the
unit's refusal at that spread, and
an expression a part of which is; any other type the walk does not
determine is a construct the pass does not handle.
Each expression's type is read at its own statement's point,
where two statements' expressions share a span (a construction's parts).

## Function forms

`Object.assign(f, { … })` at its two annotations is
the callable object of the record annotation's fields at the function
annotation's signatures (its variadic ones where `f` has a rest
parameter), `f` walked at the function annotation and the literal at the
record's. `f.bind(o, a…)` of a target other than a member of `o` is, of
the target's fixed signatures (else its one variadic one), the first
stating no promise, keeping what binding keeps (`Effect.keeps`) and
taking the prefix within its first parameters: at any receiver, the
parameters left, its result and its effect past the prefix
(`Effect.drop`), with each further signature of the same parameters
promising about a parameter past the prefix. `o.m.bind(o)` (a
`for...of` over a program's iterable binds its iterator's `next` so) is
the member at any receiver at the effect binding keeps, of several
signatures its first of no promise binding keeps (`next(...[value]: [] |
[TNext])` at its zero-argument row) with each further one of its
parameters promising; of a union of hosts whose
members differ (`%iterator.next.bind(%iterator)` over a union of
iterables), the member read arm by arm, and bound, of each arm's member
its first signature of no promise binding keeps, where all take the same
parameters at the same effect, at any receiver taking them at the effect
binding keeps, returning the union of their results (the lowering splits the host's slot, `unionVar`, and binds
each arm's member, `bindMember`); `--force-proposals binds`
states it keeping values and spines, the adversarial proposal.
`f.apply(o, list)` and
`Reflect.apply(f, o, list)` are the target's one signature's result, the
call at its effect, for a list that is null, undefined or a tuple of
required positions, or, for a target taking only a rest, an array of any
length. A method at a computed key of one string literal is that member; at an
index key of an array, the array's element there, called at the array.

## Collected values

A spread of a program's iterable and an array
pattern over one collect the values its protocol's steps yield
(`collect`, `protocolPattern`, tools/fragment-statements.mts): the
collected array (`%items`, `%rest`, an unannotated `[]` the steps push
onto) is made at the array of the values a step not done yields, an
element binding (`let %vI = undefined`) at `undefined` or those values;
the step's type is the protocol's bound `next` of the statement's other
bindings, or of the next statement, walked ahead.
A `for...of`'s iteration intrinsic of no binders (a string's,
`%Iterate:string%`) is called at the iterable as a generic one is, its
stepper held at the loop's head and its `value` the element.

## Expected types

A spine's contract is fixed where the spine is made;
a read is a copy, an upcast of an immutable value, or an upcast of a spine
to a readonly view of it. An annotated declaration holds an object it is
initialized with at the members of its declared type the object is
within (a primitive, nullish or callable value as an assignment narrows
it; an early binding at its written contract), never at the exact type of
the spine it was made from; an object literal assigned to a binding a
slot holds likewise. So a value is made at the type its position
expects: a return's, an annotated declaration's, an assignment's (also
`??=`, `||=`, `&&=`), a field write's field, an element write's contents,
a cast's target, a function literal's result; and from there a
conditional's arms, the right operand of `&&`, `||`, `??` and `,`, an
object literal's fields (the union of the fields the expected members
state at the key) and an array literal's positions. By form: an object
literal states its own keys exactly (`HasTyUsing.alloc`'s bound), where
nothing is expected each field a literal's widened type, a name's, a
read's or a const assertion's (`true as const`) as it is; at a
dictionary with a writable index it is allocated at that dictionary with
each of its keys a field (at the dictionary's named field, else its
index), the optional fields it leaves out absent; at a record, it is that
record's form with each key a field the allocation writes (a stable key
the record states as a view stays a view), at the expected field, else at
the value's own type, as written where that is within the expected
record, else stating its own keys exactly. An array literal is made at the
one array member whose positions admit its elements, each element made at
its position; at an iterable other than an array, at the readonly array
of what it yields (its `[Symbol.iterator]`'s `next` results' `value`),
presence `readable`; where nothing is expected, at an array of its
elements' widened union, presence `readable`. `[…] as const` and `{…} as
const` make the operand at the const type. A function literal writing no
parameter's type is walked at the expected signature taking the most
parameters. A call's binders are read off the receiver and the actuals
first, those still unbound off the expected type; where the instance so
read has a result the expected type does not admit, the expected type's
instance where it binds every binder and admits the actuals. A call whose
signature states a fresh result is made at the first expected array whose
elements admit the result's.
An uncontextualized object literal nested directly in a fresh field
keeps its exact own-key bound, unless a following write assigns that
field or a following use expects a mutable open record there (and
neither exact keys nor a prototype link are required); a generic call
whose inferred result misses its expected type retries a result- or
resolution-binder actual at the expected type's contract for that
binder, keeping outer resolution literals exact.
A spread nested inside a fresh call actual receives the expected record
fields recursively; each spread operand that is a literal receives the
optional fields of that context, and each resulting copy is checked
within an expected arm.

## Narrowing

A tag test narrows a binding or path by the tag slice;
`unknown` (a `source` label) becomes the kinds of value the test does not
contradict where it contradicts some (`BranchRefinement.sourceSlice`); a
type parameter's value (its meet with its bound), where a test naming one
primitive family holds, becomes that family, as `unknown` does, and stays
where it fails; under any other test, a meet row becomes the meets of its
parts with each clause of it the test does not contradict, none where it
contradicts every one (`T ⊓ (number | null)` less `null` and `undefined`
is `T ⊓ number`, the lowering's `observedSlice`). Where a constant holding
a condition's value (a guard's call, a test, a conjunction of them,
`implicationForm`) is tested `true`, each constant and each parameter no
cell holds is at what the condition narrows where it holds
(`constantImplications`). A test that cannot give an answer (its value's slice for
it is empty, `!e` where `e` cannot give the other, `a || b` not `false`
where either operand is never falsy, not `true` where neither is ever
truthy, `a && b` dually) leaves the arm of that answer unreached, walked
for its entries; a loop whose test cannot answer `false` is left by its
breaks alone; a statement whose value has no type (a call of a function
returning `never`) does not complete, what follows it walked for its
entries, unreached, each binding at the empty type; an unreached expression whose type the walk does not determine is at
the empty type. `typeof x` is a `string`. A
call of a type guard, on its true arm, and a statement calling an
assertion function, after it, narrow the binding the promise names to
its members within the guarded type, else to that type; a method's
promise is read at the member's type. A family guard testing its
operand's field (`ts.isIdentifier(n)`) narrows the binding to the arms
whose field can answer so, `undefined` answering no `true` and, where
the guard throws on it, no `false` (`PromiseCalls.memberFieldSlice`). A
member read of a receiver that may be `null` or `undefined` reads the
others (it throws on those, `nullishSplit`), and past it the receiver,
where a slot of the unit holds it, is without them (`readNarrowing`);
an assignment, a join and a loop head end that as any narrowing. A destructuring
default is added where the part may be `undefined`, made at the part's
type less `undefined` (a parameter's default at its annotation's); a
function the default makes within a callable part's type is held at that
type (a parameter's type is what the body reads), an object literal
default at that type's members it is within. Strict equality with
a literal holding narrows the operand, where it may hold the literal
(`unknown` included), to the literal (but `0`, which `-0` equals too);
a comma expression tested is its last operand's test, where the test
assigns no binding; equality with an operand of any other type
narrows each operand to the union of its slices at the tags of the
other's type ([a strict comparison](STATE-AND-REFINEMENT.md#a-strict-comparison)). `k in x` holding states a record's optional
`k` present (a field where the record states one, else a view) and a
dictionary not naming `k` with `k` a view of its index. `Array.isArray`
holding keeps the labels the edge's observation keeps
(`arrayRefine`, `BranchRefinement.arraySlice`). A discriminant test no
member of a binding can answer so leaves the binding no value; an arm a
test leaves a binding or path no value is walked for its entries, and
where it completes or returns is unreached.
A member read whose receiver supplies no cell contract is a located
refusal, as `Plans.readCell`, including a binder meet
whose bound supplies no readable row. A primitive member whose prototype
is absent from the unit is likewise a located read refusal
(`Plans.primitiveArms`).

## Field contents

A statement entry states the member paths a test
narrowed (its `current` contents, an execution point's `entryCurrent`),
each a member of an object other than `length`: a test of the path, a
guard or a family guard whose actual it is (a guard's only where its call
changes no value of the heap), and a discriminant test of a member of it
(`o.key.kind` narrows `o.key` to the arms whose `kind` can answer so),
where some read of the unit's walk reads the path, or a longer path of its
root, at its narrowed type. A
path's narrowing ends at a write of its field, at an assignment of its
root (a destructuring assignment's from its first target on), after a
call whose instance may change a value of the heap (or whose callee is
unknown) but where each member of the path is a key every arm of its
receiver states stable, and, but such
stable paths, after the left operand of `&&` or `||` whose right operand's
walk ends a path; a guard's call narrows its actual's path only where its
own call ends none. A method call reads its member path at its narrowed type before walking
its actuals, as any other read; the
receiver remains the object holding the member. A path's prefix is read at its narrowed type; a
write of an element at a key naming no one field or number, and
`Object.assign`, end every path; after `o.f ??= v` (and `||=`, `&&=`)
the path `o.f` holds the assignment's value, and after `o.f = v`, of an
immutable binding's object every record arm of which states `f`, its
contract less the nullish values `v` does not admit; a handler states none. An array literal assigned to an array pattern of as many names or
members (`[o.f] = …`, at the field's type), none defaulted, is made at
the tuple of their declared types. A path narrowed
before a loop is stated at its head, at each statement entry of its body
and past its exit where nothing in its test, body and update ends it (a
write of a field the path reads, an assignment of its root, a call that
may change a value of the heap) and its root is no binding the loop
declares; over a `for...of`, also only where the iterable is an array,
the root holds no allocation (an object or array literal) and each member
of the path is a required field every record arm of its receiver states,
none a `length` (the locations an
iterator's step keeps).
Over a `for` or `while` loop, a path whose root the loop neither
declares nor assigns is held from its head on, through the test and the
body, where nothing in the loop calls or writes (an increment or an
assignment of a binding aside) or each member of the path is stable.
After such a call, each binding a function literal walked so far assigns
(one it captures, held in a cell) is at its declared type again.

## Named guard offers

A longer signature collected for a named guard
retains the guard's written promise and proposed body effect when the
requested promise matches.
Its leading parameters supply that row's interior; the body's result
remains Boolean. The code check establishes the promise separately at
every advertised row, including the original signature.

## Constructor result offers

When an offered constructor's result
widens one of the class's method signatures, a fixed argument pack offers
that result at the constructor's own parameters. An element-rest offer
keeps the variadic rule. The constructor body and every method row establish the
proposed result; fixed storage contracts remain unchanged.

## Async literal results

A generic module value retains which binders
have no written bound, through equation lowering and preparation. Direct
primitive candidates of those binders are widened
before resolution and fresh allocation; explicit arguments and declared
bounds retain their constraints. A literal's contextual result guides
async return calls before allocation.
A widened candidate's observation and resolution result are instantiated
by its resolution certificate before comparison with the expected result;
a failed resolution retains the original candidate. Thus the expected
resolution result bounds widening.
An async block's result is the union of its walked return calls, as for
an expression body. The resolution instance and each code
body's return are checked; no existing promise store changes contract.

## Implemented overload interiors

A literal with no binders, rest or
defaults, expected at several fixed signatures of its own arity, proposes
that callable and walks its body once at each signature's parameters and
result. Each row supplies its expression,
entry and local storage proposals through the existing closure overlay.
Captured cells keep their declared contracts. The front places each
overlay at the body's execution points; `ClosureSetup` checks its
row count, and the file plans check every code body.

## Annotated recursive constants

A non-early constant’s annotation supplies
its recursive signature; the self-effect starts at keep/keep with a bound
on throws. The four-round
self proposal checks agreement with the walked body;
the annotation supplies contextual parameter types. Each code body must
establish its proposed signature and footprint.

## Annotated module callables

An immutable annotated callable retains a
separately inferred keep/keep effect on the same receiver, parameters and
result, including its bound on throws. The default
receiver admits source values; the literal’s internal `top` receiver
also admits them. The declaration keeps its signature and every other
component. The initialization’s code body and each use check this proposal.

## Write footprints

A compound write at a numeric literal index proposes
value `any`, spine `grow`. A logical
write to a required writable field of source values proposes value `any`,
spine `keep`; the receiver
is a binding or a path with known contents. `ExpressionEffects.sourceField`
checks the principal invariant operand. Each proposal is checked against
the body by the pass's footprint check ([a footprint](SINGLE-PASS.md#a-footprint)).

## Growth and assignment

A write of a key a constant's records may lack
is at the contract it adds the key at (the optional field's, else the
value's type, a literal's widened), the constant's records owning it
after. `Object.assign`'s value is the target's fields and then each
source's, a later key replacing an earlier one.

## Loop head types

At the head of a `while` or `for` loop, a binding
the loop assigns is at its declared type, but a source binding a slot
holds (no cell) that enters narrower than its declared type, with no
literal that widens within the declared type (`let i = 0` at `number`
widens at the head, as TypeScript widens a mutable binding's literals):
that one is at the join of
its entry type and its types on the edges back to the head, the loop's
test, body and update walked again from that join until the edges add
nothing, at most three walks, the walk's state restored after each; kept
where the join settles strictly within the declared type, else at the
declared type. The head's
types are its point claims, so the pass checks every edge into the head
against them, the entry and each back edge ([steps and obligations](SINGLE-PASS.md#5-steps-and-obligations)).
`--force-proposals head-entry` states such a binding at its entry type,
unwalked, the adversarial proposal: `loop-head-contents` `continued`,
accepted unforced, is refused at an edge into its loop's head.

## First use through a module function

A use of an unannotated
constant's fresh array as an actual of a module function reads the
function at its one written signature, its slot's extension by a rest of
`unknown` aside: `joined([...a, ...xs])`
of `joined(terms: Term[])` builds `xs = forms.map(…)` at `Term[]`. The
pass checks the allocation at that contract and every use against it.

## Expected instance with a receiver

Where the instance the actuals give
has a result the expected type does not admit, the expected type's
instance binds the receiver's binders from the receiver first, an input as
the actuals are: `calls.map(name)` expected at
`(string | undefined)[]` is the call at `U` of `string | undefined`. The
instance must still admit every actual; the pass checks the call at it.

## Rethrowing handlers

A `try` with no finalizer whose handler has no
normal exit (it completes only by a throw) contributes its body's changes
alone to a normal return's footprint, the body's calls graded as outside
any handler; the handler's changes leave a throw unbounded where they
exceed the body's. The function's own unit checks
the proposal (the footprint check, a dead handler region bounding
throws alone).

## Captured cells' contents

No member path whose root a cell holds (a
`let` a closure shares, a captured binding of a function literal) is
narrowed: a field's contents are stated of an immutable binding's
object alone. A test that changes a value location
ends a cell's narrowed contents in both its arms, at the step
; and a cell whose contract names a type
parameter keeps its contract under a test, as `observed_contents` keeps a
contract that is no union of atoms. A member of a
union of objects is read at every object clause of each arm, a bounded
binder's meet row at its bound's clauses (`Synthesis.memberFor`).

## Dispatched callbacks

For a declaration's footprint, a callback walked
at the callable an actual's method takes (a string's `replace` at a
regex's `[Symbol.replace]`) changes what that method's signature and the
callback's own signatures state, the call's member read at its claimed
row; any other function passed to a
generic module function's call changes everything. The function's own unit
checks the proposal; `--force-proposals callbacks` still refuses
`invalid-map-fresh-alias` `drained`.

## Casts through `unknown`

`x as unknown` is at `x`'s type
, so the outer cast of `x as unknown as H`
is the obligation that `x` meets `H` (a sealed handle's representation and
invariant); the cast's own claim is checked against its annotation
(`Atoms.lean`'s `cast-annotation`).
