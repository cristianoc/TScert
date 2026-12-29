module

public import Verification.Model.Operational.Calculus
public import Verification.Model.Operational.Bindings

@[expose] public section

/-! Operational control-flow graph machine over the untyped expression calculus.
`Target` and `Continuation` are declared with the calculus (`Calculus.lean`). -/
namespace Verification.ControlFlow
open PointClaims

/-- A node's handler is where a throw out of its expression goes: the target
receives the thrown value bound in a fresh slot, as a `bind` continuation
receives a value. A node with none lets the throw leave the program. -/
structure Node where
  expression : Tm
  continuation : Continuation
  handler : Option Target := none
  deriving DecidableEq, Repr

abbrev Program := List Node


/-- A run of a graph: at a node, evaluating a node's term (with its
continuation and handler), returned, or ended by a throw no handler caught. -/
inductive State where
  | at (label : Nat) (env : Env)
  | eval (term : Tm) (env : Env) (continuation : Continuation) (handler : Option Target)
  | done (value : Tm)
  | raised (value : Tm)

inductive Transition (P : Program) : Heap → State → Heap → State → Prop where
  | enter : P[l]? = some node →
      Transition P h (.at l ρ) h (.eval (instantiate 0 ρ node.expression) ρ node.continuation node.handler)
  | expr : Step h t h' t' → Transition P h (.eval t ρ k x) h' (.eval t' ρ k x)
  | ret : isVal v = true → Transition P h (.eval v ρ .ret x) h (.done v)
  | bind : isVal v = true → Transition P h (.eval v ρ (.bind l) x) h (.at l.label (mapEnv l.mapping (push v ρ)))
  | effect : isVal v = true → Transition P h (.eval v ρ (.effect l) x) h (.at l.label (mapEnv l.mapping ρ))
  | yes : Transition P h (.eval .tru ρ (.branch y n) x) h (.at y.label (mapEnv y.mapping ρ))
  | no : Transition P h (.eval .fls ρ (.branch y n) x) h (.at n.label (mapEnv n.mapping ρ))

  | yesBind : Transition P h (.eval .tru ρ (.branchBind y n) x) h (.at y.label (mapEnv y.mapping (push .tru ρ)))
  | noBind : Transition P h (.eval .fls ρ (.branchBind y n) x) h (.at n.label (mapEnv n.mapping (push .fls ρ)))

  | tagBind : isVal v = true →
      Transition P h (.eval v ρ (.tagBind tag y n) x) h
        (.at (if tagHoldsIn h tag v then y else n).label
          (mapEnv (if tagHoldsIn h tag v then y else n).mapping (push v ρ)))
  /-- A throw out of a node with a handler goes there, the thrown value bound. -/
  | handle : Raises t v →
      Transition P h (.eval t ρ k (some l)) h (.at l.label (mapEnv l.mapping (push v ρ)))
  /-- A throw out of a node without one ends the run. -/
  | raise : Raises t v → Transition P h (.eval t ρ k none) h (.raised v)


inductive Execution (P : Program) : Nat → Heap → State → Heap → State → Prop where
  | refl : Execution P 0 h s h s
  | next : Transition P h s h' s' → Execution P n h' s' h'' s'' → Execution P (n+1) h s h'' s''


end Verification.ControlFlow
