-- expression lowering consumes a syntax-owned execution plan with explicit sequencing and branch choices.
module

public import Verification.Source.Fragment

public section

/-! Execution plans separate source operand evaluation from typed primitive
    lowering. Saved values retain their source origin for claim lookup. -/
namespace Verification.SourceExecution
open Fragment

inductive Effect where
  | none
  | havoc
  | cellWrite (name : String) (value : Span)
  | cellUpdate (name : String) (source : Span)

structure Saved where
  id : Nat
  name : String
  source : Span
  role : String := "value"

inductive Test where
  | truthy
  | nullish
  | defined
  | tag (tag : Tag) (equal : Bool)
  deriving BEq

inductive Reference where
  | local (name : String) (source : Span)
  | field (original : Expr) (receiver : Saved) (key : Option Saved)

/-- An atom's syntax contains saved-value reads in place of executable operands.
    The original syntax supplies annotation and source-admission metadata. -/
inductive Operation where
  | evaluate (original prepared : Expr) (effect : Effect)
  | methodRead (original : Expr) (receiver : Saved) (key : Option Saved)
      (call : Expr)
  | invokeSaved (original prepared : Expr) (receiver method : Saved)
  | snapshotSpread (original : Expr) (value : Saved) (call : Expr)
  | snapshotObject (original : Expr) (value : Saved)
  | referenceRead (source : Span) (reference : Reference)
  | referenceWrite (source : Span) (reference : Reference) (value : Saved)
  | updateSaved (original : Expr) (reference : Reference) (previous : Saved) (rhs : Option Saved)
  /-- An array assignment pattern takes the iterator of its source, an array,
  before any target's reference is evaluated. -/
  | arraySource (source : Span) (array : Saved)
  | positionRead (source : Span) (array : Saved) (index : Nat)
  | arrayRest (source : Span) (array : Saved) (start : Nat) (slice : Bool)
  | emptyObject (source : Span)
  | addField (original : Expr) (base : Saved) (key : PropKey) (value : Saved) (final : Bool)
  | mergeObjects (source : Span) (left right : Saved) (final assign : Bool)
  /-- The outcome of a condition read for its truth alone, `true` or
      `false`, at the empty span where the condition starts: no source
      expression's value, and no claim's. -/
  | outcome (source : Span) (truth : Bool)
  deriving Nonempty

inductive Plan where
  | atom (source : Span) (operation : Operation)
  | sequence (source : Span) (binding : Saved) (evaluate next : Plan)
  | choose (source condition : Span) (test : Test) (binding : Saved)
      (evaluate yes no : Plan)
  deriving Nonempty

private abbrev Builder := StateM Nat

private def saved (root : Span) (origin : Span) (role : String := "value") : Builder Saved := do
  let id ← get
  set (id+1)
  return ⟨id, s!"%eval@{root.1}:{root.2}:{id}%", origin, role⟩

private def readSaved (binding : Saved) : Expr := .var binding.source binding.name

private def effect : Expr → Effect
  | .assign _ name _ rhs => .cellWrite name rhs.span
  | .construct .. | .call .. | .invoke .. | .callWithReceiver .. | .applyWithReceiver ..
  | .write .. | .indexWrite .. | .elemWrite .. | .objectAssign ..
  => .havoc
  | _ => .none



/-- The discriminant checked first by a positive conjunction. -/
private partial def leadingTagTest : Expr → Option (String × Option PropKey × List Tag)
  | .logical _ true left _ => leadingTagTest left
  | .tagMember _ _ field tags _ (.var _ name) => some (name, field, tags)
  | _ => none

/-- Whether an expression is a conjunction, whose `false` answer is reached
both where its left operand fails and where its right one does. -/
private def conjunction : Expr → Bool
  | .logical _ true _ _ => true
  | _ => false

/-- Three alternatives guarded by disjoint cases of one discriminant, the
first two reaching their `false` answer along more than one path (one of
them a conjunction), so that the third is reached along several. The
right-hand alternative establishes its own discriminator fact. -/
private def separateTagAlternatives (first second third : Expr) : Bool :=
  (conjunction first || conjunction second) &&
  match leadingTagTest first, leadingTagTest second, leadingTagTest third with
  | some (a, af, atags), some (b, bf, btags), some (c, cf, ctags) =>
    a == b && b == c && af == bf && bf == cf &&
      !(atags.any btags.contains) && !(atags.any ctags.contains) && !(btags.any ctags.contains)
  | _, _, _ => false

/-- A comparison or shape test on an optional chain rooted at a member read
    against a pure literal (`o.f?.k === lit`, `typeof o.f?.v === "string"`),
    whose value is always a Boolean primitive and which `jump` short-circuits
    on the receiver's nullishness. -/
private def optionalMemberTest : Expr → Bool
  | .equality _ _ (.optional _ _ (.read ..) _) (.lit ..)
  | .equality _ _ (.lit ..) (.optional _ _ (.read ..) _)
  | .singletonTest _ _ _ true (.optional _ _ (.read ..) _) (.lit ..)
  | .singletonTest _ _ _ false (.lit ..) (.optional _ _ (.read ..) _)
  | .shapeTest _ _ _ (.optional _ _ (.read ..) _) => true
  | _ => false

/-- Whether evaluating `e` cannot mutate any local binding, heap state, or
    synthetic chain/object temporary (no writes, assignments, updates, calls,
    optional/object rebindings, or statement blocks). -/
private partial def isEffectFree : Expr → Bool
  | .var .. | .lit .. | .lambda .. => true
  | .not _ a | .unary _ _ a | .cast _ _ a | .shapeTest _ _ _ a
  | .tagMember _ _ _ _ _ a | .read _ _ a => isEffectFree a
  | .equality _ _ l r | .singletonTest _ _ _ _ l r | .arith _ _ l r
  | .index _ _ l r | .elemAt _ l r | .inKeys _ l r
  | .comma _ l r | .logical _ _ l r | .coalesce _ l r => isEffectFree l && isEffectFree r
  | .ifBody _ c a b => isEffectFree c && isEffectFree a && isEffectFree b
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.all isEffectFree
  | .ctor _ _ statics => statics.all fun (_, e) => isEffectFree e
  | .write .. | .indexWrite .. | .elemWrite .. | .assign .. | .update ..
  | .logicalAssign .. | .nullishAssign .. | .objectAssign .. | .arrayAssign ..
  | .call .. | .invoke .. | .construct .. | .callWithReceiver ..
  | .applyWithReceiver .. | .bindWithReceiver .. | .withValue ..
  | .optional .. | .withObject .. | .block .. => false

mutual
private partial def operand (root : Span) (e : Expr) (role : String)
    (next : Saved → Builder Plan) : Builder Plan := do
  let binding ← saved root e.span role
  let value ← expression root e
  return .sequence root binding value (← next binding)

/-- Evaluate an operand into `next`: closed literals stay inline
    unconditionally; local variable reads stay inline when every subsequent
    operand of the same primitive is effect-free (so nothing can mutate
    bindings between reading it and running the primitive). -/
private partial def exprOperand (root : Span) (e : Expr) (role : String)
    (trailingSafe : Bool) (next : Expr → Builder Plan) : Builder Plan :=
  match e with
  | .lit .. => next e
  | .var .. => if trailingSafe then next e else operand root e role fun s => next (readSaved s)
  | _ => operand root e role fun s => next (readSaved s)

private partial def operands (root : Span) (es : List Expr)
    (next : List Saved → Builder Plan) : Builder Plan :=
  match es with
  | [] => next []
  | e :: rest => operand root e "value" fun binding =>
      operands root rest fun bindings => next (binding :: bindings)

private partial def reference (root : Span) (target : Expr)
    (next : Reference → Builder Plan) : Builder Plan :=
  match target with
  | .var source name => next (.local name source)
  | .read _ _ receiver => operand root receiver "receiver" fun receiver =>
      next (.field target receiver none)
  | .index _ _ receiver key | .elemAt _ receiver key =>
      operand root receiver "receiver" fun receiver =>
        operand root key "key" fun key => next (.field target receiver (some key))
  | _ => next (.local "" target.span)

/-- `e`'s execution plan in ANF (`sequence`, `choose`, `atom`). -/
private partial def expression (root : Span) (e : Expr) : Builder Plan := do
  let atom := fun prepared => Plan.atom e.span (.evaluate e prepared (effect e))
  match e with
    | .var .. | .lit .. | .lambda .. | .ctor .. | .block .. => pure (atom e)
    | .not pos a => exprOperand root a "value" true fun a => do pure (atom (.not pos a))
    | .unary pos op a => exprOperand root a "value" true fun a => do pure (atom (.unary pos op a))
    | .cast pos annot a => exprOperand root a "value" true fun a => do pure (atom (.cast pos annot a))
    | .shapeTest pos tag equal a => exprOperand root a "value" true fun a => do
        pure (atom (.shapeTest pos tag equal a))
    | .tagMember pos domain field tags u a => operand root a "value" fun a => do
        pure (atom (.tagMember pos domain field tags u (readSaved a)))
    | .read pos field a => exprOperand root a "receiver" true fun a => do pure (atom (.read pos field a))
    | .equality pos equal left right => exprOperand root left "value" (isEffectFree right) fun left => do
        exprOperand root right "value" true fun right => do pure (atom (.equality pos equal left right))
    | .singletonTest pos tag equal testLeft left right =>
        exprOperand root left "value" (isEffectFree right) fun left => do
          exprOperand root right "value" true fun right => do
            pure (atom (.singletonTest pos tag equal testLeft left right))
    | .arith pos op left right => exprOperand root left "value" (isEffectFree right) fun left => do
        exprOperand root right "value" true fun right => do pure (atom (.arith pos op left right))
    | .index pos field receiver key => exprOperand root receiver "receiver" (isEffectFree key) fun receiver => do
        exprOperand root key "key" true fun key => do pure (atom (.index pos field receiver key))
    | .elemAt pos receiver key => exprOperand root receiver "receiver" (isEffectFree key) fun receiver => do
        exprOperand root key "key" true fun key => do pure (atom (.elemAt pos receiver key))
    | .inKeys pos key object => exprOperand root key "key" (isEffectFree object) fun key => do
        exprOperand root object "receiver" true fun object => do pure (atom (.inKeys pos key object))
    | .assign pos name namePos rhs => exprOperand root rhs "value" true fun rhs => do
        pure (atom (.assign pos name namePos rhs))
    | .write pos field receiver rhs => operand root receiver "receiver" fun receiver => do
        operand root rhs "value" fun rhs => do pure (atom (.write pos field (readSaved receiver) (readSaved rhs)))
    | .indexWrite pos field receiver key rhs => operand root receiver "receiver" fun receiver => do
        operand root key "key" fun key => do operand root rhs "value" fun rhs => do
          pure (atom (.indexWrite pos field (readSaved receiver) (readSaved key) (readSaved rhs)))
    | .elemWrite pos receiver key rhs =>
        exprOperand root receiver "receiver" (isEffectFree key && isEffectFree rhs) fun receiver => do
          exprOperand root key "key" (isEffectFree rhs) fun key => do
            exprOperand root rhs "value" true fun rhs => do
              pure (atom (.elemWrite pos receiver key rhs))
    | .alloc pos names es => operands root es fun es => do pure (atom (.alloc pos names (es.map readSaved)))
    -- A spread followed by an element that runs code is copied where it is
    -- written, as a call's is.
    | .arrayLit pos es [] => operands root es fun es => do pure (atom (.arrayLit pos (es.map readSaved) []))
    | .arrayLit pos es spreads => callArguments root e es spreads 0 fun es => do
        pure (atom (.arrayLit pos (es.map readSaved) spreads))
    | .comma _ left right => operand root left "discard" fun _ => do
        operand root right "value" fun right => do pure (atom (.var e.span right.name))
    -- `(a, b) && c` is `a, (b && c)`, `||` alike: `a` runs, then the
    -- operator over `b`, whose test then refines `c`'s operands.
    | .logical p andOp (.comma _ l r) right =>
        operand root l "discard" fun _ => expression root (.logical p andOp r right)
    | .logical _ andOp left right => logical root e left right andOp "condition"
    | .coalesce _ left right =>
        let binding ← saved root left.span "condition"
        pure (.choose e.span left.span .nullish binding (← expression root left)
          (← expression root right) (atom (.var e.span binding.name)))
    -- `c ? a : b`: `c` in a test position, its outcomes `a`'s and `b`'s
    -- evaluations (`jump`).
    | .ifBody _ condition yes no => do
        jump root e.span condition (← expression root yes) (← expression root no)
    | .optional _ mark receiver body =>
        let binding ← saved root mark "optional"
        let binding := { binding with name := chainName }
        pure (.choose e.span receiver.span .nullish binding (← expression root receiver)
          (atom (.lit e.span .vundef)) (← expression root body))
    -- `o.m?.(a)`'s object, saved under `objectName` for the body, which
    -- reads the method off it and passes it as the call's receiver.
    | .withObject _ mark object body =>
        let binding ← saved root mark "receiver"
        let binding := { binding with name := objectName }
        pure (.sequence e.span binding (← expression root object) (← expression root body))
    | .nullishAssign _ name namePos rhs =>
        let target := Expr.var namePos name
        reference root target fun location => do
          let previous ← saved root namePos "condition"
          let write ← operand root rhs "value" fun value => do
            pure (.atom e.span (.referenceWrite e.span location value))
          pure (.choose e.span namePos .nullish previous
            (.atom namePos (.referenceRead namePos location)) write (atom (.var e.span previous.name)))
    | .logicalAssign _ op target rhs => reference root target fun location => do
        let previous ← saved root target.span "condition"
        let read := Plan.atom target.span (.referenceRead target.span location)
        let write ← operand root rhs "value" fun value => do
          pure (.atom e.span (.referenceWrite e.span location value))
        let keep := atom (.var e.span previous.name)
        let test := if op == .nullish then Test.nullish else .truthy
        pure (.choose e.span target.span test previous read
          (if op == .orElse then keep else write) (if op == .orElse then write else keep))
    | .update _ _ target rhs _ => reference root target fun location => do
        let previous ← saved root target.span "previous"
        let read := Plan.atom target.span (.referenceRead target.span location)
        let update ← match rhs with
          | none => pure (Plan.atom e.span (.updateSaved e location previous none))
          | some rhs => operand root rhs "value" fun rhs => do
            pure (.atom e.span (.updateSaved e location previous (some rhs)))
        pure (.sequence e.span previous read update)
    | .withValue pos fn initial functionType bagType =>
      match fn, initial with
      | .lambda .., .alloc initialPos names fields =>
        operands root fields fun fields => pure
          (atom (.withValue pos fn (.alloc initialPos names (fields.map readSaved)) functionType bagType))
      | _, _ => pure (atom e)
    | .construct pos callee args spreads typeArgs =>
        exprOperand root callee "callee" (args.all isEffectFree) fun callee => do
          callExprArguments root e args spreads 0 fun args => do
            pure (atom (.construct pos callee args spreads typeArgs))
    | .bindWithReceiver pos callee receiver args =>
        match callee, receiver, args with
        | .read _ _ object@(.var _ x), .var _ y, [] =>
          if x == y then
            operand root object "receiver" fun object => do
              let method ← saved root callee.span "method"
              let read := Plan.atom callee.span (.methodRead callee object none e)
              let after ← operand root receiver "receiver" fun receiver => do
                pure (atom (.bindWithReceiver pos (readSaved method) (readSaved receiver) []))
              pure (.sequence e.span method read after)
          else exprOperand root callee "callee" (isEffectFree receiver) fun callee => do
            exprOperand root receiver "receiver" true fun receiver => do
              pure (atom (.bindWithReceiver pos callee receiver []))
        | _, _, _ =>
            exprOperand root callee "callee" (isEffectFree receiver && args.all isEffectFree) fun callee => do
              exprOperand root receiver "receiver" (args.all isEffectFree) fun receiver => do
                callExprArguments root e args [] 0 fun args => do
                  pure (atom (.bindWithReceiver pos callee receiver args))
    | .callWithReceiver pos callee receiver args =>
        exprOperand root callee "callee" (isEffectFree receiver && args.all isEffectFree) fun callee => do
          exprOperand root receiver "receiver" (args.all isEffectFree) fun receiver => do
            callExprArguments root e args [] 0 fun args => do
              pure (atom (.callWithReceiver pos callee receiver args))
    | .applyWithReceiver pos callee receiver list requiredList =>
        let listFree := match list with | none => true | some l => isEffectFree l
        exprOperand root callee "callee" (isEffectFree receiver && listFree) fun callee => do
          exprOperand root receiver "receiver" listFree fun receiver => do match list with
          | none => pure (atom (.applyWithReceiver pos callee receiver none requiredList))
          | some list => exprOperand root list "value" true fun list => do
              pure (atom (.applyWithReceiver pos callee receiver (some list) requiredList))
    | .call pos callee args spreads typeArgs effectArgs =>
        exprOperand root callee "callee" (args.all isEffectFree) fun callee => do
          callExprArguments root e args spreads 0 fun args => do
            pure (atom (.call pos callee args spreads typeArgs effectArgs))
    | .invoke pos callee args spreads typeArgs =>
        let prepare := fun receiver key => do
          let method ← saved root callee.span "method"
          let read := Plan.atom callee.span (.methodRead callee receiver key e)
          let call ← callExprArguments root e args spreads 0 fun args => do
            pure (.atom e.span (.invokeSaved e (.invoke pos callee args spreads typeArgs) receiver method))
          pure (.sequence e.span method read call)
        match callee with
        | .read _ _ receiver => operand root receiver "receiver" fun receiver => do prepare receiver none
        | .index _ _ receiver key | .elemAt _ receiver key =>
            operand root receiver "receiver" fun receiver => do operand root key "key" fun key => do prepare receiver (some key)
        | _ => pure (atom e)
    | .build _ names es =>
        let empty ← saved root e.span "object"
        let body ← objectParts root e names es empty
        pure (.sequence e.span empty (.atom e.span (.emptyObject e.span)) body)
    | .objectAssign _ target sources => operand root target "receiver" fun target => do
        objectSources root e sources target
    | .arrayAssign _ targets rest rhs => operand root rhs "receiver" fun array => do
        let discard ← saved root rhs.span "discard"
        pure (.sequence e.span discard (.atom rhs.span (.arraySource rhs.span array))
          (← arrayAssignments root e array targets rest))

/-- `a && b` and `a || b`: right-associates same-operator chains (`(a && b) && c`
    has the same evaluation order and value as `a && (b && c)` in JavaScript,
    likewise `||`), and dispatches `optionalMemberTest` operands through `jump`
    so value-producing logical chains preserve the receiver narrowing and heap
    link identically to `if` conditions. -/
private partial def logicalWith (root : Span) (e left : Expr) (rhs : Plan) (andOp : Bool) (role : String) :
    Builder Plan := do
  if let .logical _ andOp' a b := left then
    if andOp == andOp' then
      let inner ← logicalWith root e b rhs andOp role
      return ← logicalWith root e a inner andOp role
  if optionalMemberTest left then
    let keepLit := Plan.atom e.span (.evaluate e (.lit e.span (.vbool (!andOp))) (effect e))
    return ← jump root e.span left (if andOp then rhs else keepLit) (if andOp then keepLit else rhs)
  let binding ← saved root left.span role
  let lhs ← expression root left
  let keep := Plan.atom e.span (.evaluate e (.var e.span binding.name) (effect e))
  pure (.choose e.span left.span .truthy binding lhs
    (if andOp then rhs else keep) (if andOp then keep else rhs))

private partial def logical (root : Span) (e left right : Expr) (andOp : Bool) (role : String) :
    Builder Plan := do
  let rhs ← expression root right
  logicalWith root e left rhs andOp role

/-- A condition in a test position, as the short-circuit translation of a
    Boolean condition into branches: `jump root place cond yes no` evaluates
    `cond`'s operands as JavaScript does, once each and left to right, and
    continues with `yes` where `cond` is truthy and with `no` where it is
    falsy. `&&`, `||`, `!`, `?:` and a comma are decomposed; any other
    operand is evaluated by its value plan, observed at its span, and
    dispatched on its truthiness (role `truth`). No operator it decomposes
    yields a value. Each dispatch is placed at the span of the innermost `&&`
    or `||` it is an operand of, else at `place`, the span of the
    expression or statement condition whose test it is. -/
private partial def jump (root place : Span) (cond : Expr) (yes no : Plan) : Builder Plan :=
  match cond with
  | .logical p true a b => do jump root p a (← jump root p b yes no) no
  | .logical p false a b => do
    if let (.logical _ false first second, .atom _ (.outcome ..), .atom _ (.outcome ..)) := (a, yes, no) then
      if separateTagAlternatives first second b then
        -- Join the first two alternatives before the last one. Their
        -- Boolean result gates the suffix without replaying any operand.
        let internal := (p.1, p.1)
        let earlier ← jump root a.span a (.atom internal (.outcome internal true)) (.atom internal (.outcome internal false))
        let result ← saved root internal "short-circuit-prefix"
        let test ← saved root internal "condition"
        let value := readSaved result
        let suffix ← jump root p b yes no
        return .sequence p result earlier (.choose internal internal .truthy test
          (.atom internal (.evaluate value value .none)) yes suffix)
    jump root p a yes (← jump root p b yes no)
  | .not _ a => jump root place a no yes
  | .ifBody _ c a b => do jump root place c (← jump root place a yes no) (← jump root place b yes no)
  | .comma _ left right => operand root left "discard" fun _ => jump root place right yes no
  -- A strict-equality, singleton, or shape test on an optional chain rooted at
  -- a member read (`o.f?.k !== "tag"`, `typeof o.f?.v === "string"`) against a
  -- pure literal short-circuits on the receiver's nullishness before evaluating
  -- the chain's body, keeping the receiver's narrowing and heap link across the
  -- branch without reading `o.f` twice. Bare identifiers are handled at the
  -- parser boundary (`chainComparison`), which excludes ambient globals.
  | .equality p equal (.optional _ mark receiver@(.read ..) body) (.lit lp v) => do
      let binding ← saved root mark "optional"
      let binding := { binding with name := chainName }
      let undefMatches := match v with | .vundef => true | _ => false
      let onNullish := if equal == undefMatches then yes else no
      let onPresent ← jump root place (.equality p equal body (.lit lp v)) yes no
      pure (.choose place receiver.span .nullish binding (← expression root receiver) onNullish onPresent)
  | .equality p equal (.lit lp v) (.optional _ mark receiver@(.read ..) body) => do
      let binding ← saved root mark "optional"
      let binding := { binding with name := chainName }
      let undefMatches := match v with | .vundef => true | _ => false
      let onNullish := if equal == undefMatches then yes else no
      let onPresent ← jump root place (.equality p equal (.lit lp v) body) yes no
      pure (.choose place receiver.span .nullish binding (← expression root receiver) onNullish onPresent)
  | .singletonTest p tag equal true (.optional _ mark receiver@(.read ..) body) (.lit lp v) => do
      let binding ← saved root mark "optional"
      let binding := { binding with name := chainName }
      let onNullish := if equal == tagHolds tag .undef then yes else no
      let onPresent ← jump root place (.singletonTest p tag equal true body (.lit lp v)) yes no
      pure (.choose place receiver.span .nullish binding (← expression root receiver) onNullish onPresent)
  | .singletonTest p tag equal false (.lit lp v) (.optional _ mark receiver@(.read ..) body) => do
      let binding ← saved root mark "optional"
      let binding := { binding with name := chainName }
      let onNullish := if equal == tagHolds tag .undef then yes else no
      let onPresent ← jump root place (.singletonTest p tag equal false (.lit lp v) body) yes no
      pure (.choose place receiver.span .nullish binding (← expression root receiver) onNullish onPresent)
  | .shapeTest p tag equal (.optional _ mark receiver@(.read ..) body) => do
      let binding ← saved root mark "optional"
      let binding := { binding with name := chainName }
      let onNullish := if equal == tagHolds tag .undef then yes else no
      let onPresent ← jump root place (.shapeTest p tag equal body) yes no
      pure (.choose place receiver.span .nullish binding (← expression root receiver) onNullish onPresent)
  | .equality p equal operand lit@(.lit _ v) => do
    let tag? : Option Tag := match v with
      | .vnull => some .isNul | .vundef => some .isUndef | .vbool b => some (.boolEq b)
      | .vstr s => some (.strEq s) | .vbigint n => some (.bigintEq n)
      | .vnum bits => if (Float.ofBits bits).isNaN then none else some (.numEq bits)
    match tag? with
    | some tag =>
      let binding ← saved root operand.span "truth"
      pure (.choose place p (.tag tag equal) binding (← expression root operand) yes no)
    | none =>
      let binding ← saved root p "truth"
      pure (.choose place p .truthy binding (← expression root (.equality p equal operand lit)) yes no)
  | .equality p equal lit@(.lit _ v) operand => do
    let tag? : Option Tag := match v with
      | .vnull => some .isNul | .vundef => some .isUndef | .vbool b => some (.boolEq b)
      | .vstr s => some (.strEq s) | .vbigint n => some (.bigintEq n)
      | .vnum bits => if (Float.ofBits bits).isNaN then none else some (.numEq bits)
    match tag? with
    | some tag =>
      let binding ← saved root operand.span "truth"
      pure (.choose place p (.tag tag equal) binding (← expression root operand) yes no)
    | none =>
      let binding ← saved root p "truth"
      pure (.choose place p .truthy binding (← expression root (.equality p equal lit operand)) yes no)
  | .shapeTest p tag equal operand => do
    let binding ← saved root operand.span "truth"
    pure (.choose place p (.tag tag equal) binding (← expression root operand) yes no)
  | .singletonTest p tag equal true operand (.lit _ _) => do
    let binding ← saved root operand.span "truth"
    pure (.choose place p (.tag tag equal) binding (← expression root operand) yes no)
  | .singletonTest p tag equal false (.lit _ _) operand => do
    let binding ← saved root operand.span "truth"
    pure (.choose place p (.tag tag equal) binding (← expression root operand) yes no)
  | e => do
    let binding ← saved root e.span "truth"
    pure (.choose place e.span .truthy binding (← expression root e) yes no)

/-- A condition whose truth alone its consumer reads: its value on every
    path is the outcome literal of that path (`jump`). -/
private partial def truthOf (root : Span) (cond : Expr) : Builder Plan :=
  let start : Span := (cond.span.1, cond.span.1)
  jump root cond.span cond (.atom start (.outcome start true)) (.atom start (.outcome start false))

private partial def callArguments (root : Span) (call : Expr) (args : List Expr) (spreads : List Nat) (index : Nat)
    (next : List Saved → Builder Plan) : Builder Plan :=
  match args with
  | [] => next []
  | e :: rest => operand root e "argument" fun value => do
      if spreads.contains index && rest.any (fun arg => match arg with | .var .. | .lit .. => false | _ => true) then
        let copied ← saved root e.span "spread"
        let after ← callArguments root call rest spreads (index+1) fun values => next (copied :: values)
        pure (.sequence root copied (.atom e.span (.snapshotSpread e value call)) after)
      else callArguments root call rest spreads (index+1) fun values => next (value :: values)

private partial def callExprArguments (root : Span) (call : Expr) (args : List Expr) (spreads : List Nat) (index : Nat)
    (next : List Expr → Builder Plan) : Builder Plan :=
  match args with
  | [] => next []
  | e :: rest =>
    if spreads.contains index && rest.any (fun arg => match arg with | .var .. | .lit .. => false | _ => true) then
      operand root e "argument" fun value => do
        let copied ← saved root e.span "spread"
        let after ← callExprArguments root call rest spreads (index+1) fun values => next (readSaved copied :: values)
        pure (.sequence root copied (.atom e.span (.snapshotSpread e value call)) after)
    else
      exprOperand root e "argument" (rest.all isEffectFree) fun value =>
        callExprArguments root call rest spreads (index+1) fun values => next (value :: values)

private partial def objectParts (root : Span) (original : Expr) (names : List (Option String))
    (es : List Expr) (base : Saved) : Builder Plan :=
  match names, es with
  | name :: names, e :: es => operand root e "value" fun value => do
      let merged ← saved root original.span "object"
      let operation := match name with
        | some key => Operation.addField original base (.str key) value es.isEmpty
        | none => .mergeObjects original.span base value es.isEmpty false
      let after ← objectParts root original names es merged
      pure (.sequence original.span merged (.atom original.span operation) after)
  | _, _ => pure (.atom original.span (.evaluate original (.var original.span base.name) .none))

private partial def objectSources (root : Span) (original : Expr) (sources : List Expr)
    (base : Saved) : Builder Plan :=
  match sources with
  | [] => pure (.atom original.span (.evaluate original (.var original.span base.name) .none))
  | e :: rest => operand root e "value" fun value => do
      let merged ← saved root original.span "object"
      let after ← objectSources root original rest merged
      pure (.sequence original.span merged (.atom original.span (.mergeObjects original.span base value rest.isEmpty true)) after)

private partial def arrayAssignments (root : Span) (original : Expr) (array : Saved)
    (targets : List (ArrayElem Expr)) (rest : Option (Span × Bool × ArrayElem Expr)) : Builder Plan :=
  match targets with
  | [] => match rest with
      | none => pure (.atom original.span (.evaluate original (.var original.span array.name) .none))
      | some (source, slice, target) => reference root target.target fun location => do
        let value ← saved root source "rest"
        let after := Plan.atom original.span (.evaluate original (.var original.span array.name) .none)
        let discard ← saved root original.span "discard"
        pure (.sequence original.span value (.atom source (.arrayRest source array target.index slice))
          (.sequence original.span discard
            (.atom source (.referenceWrite source location value)) after))
  | target :: targets => reference root target.target fun location => do
      let place := target.target.span
      let value ← saved root place "element"
      let read := Plan.atom place (.positionRead place array target.index)
      let read ← match target.default_ with
        | none => pure read
        | some fallback => do
          let test ← saved root place "condition"
          pure (.choose place place .defined test read
            (.atom place (.evaluate (.var place test.name) (.var place test.name) .none))
            (← expression root fallback))
      let discard ← saved root original.span "discard"
      let after ← arrayAssignments root original array targets rest
      pure (.sequence original.span value read (.sequence original.span discard
        (.atom place (.referenceWrite place location value)) after))
end

/-- The source expression's execution tree, with unique internal values scoped
    to this root. Construction consults syntax only. -/
def build (e : Expr) : Plan := (expression e.span e).run' 0

/-- A condition's execution tree: its truthiness alone is read. -/
def buildCondition (e : Expr) : Plan := (truthOf e.span e).run' 0

end Verification.SourceExecution
