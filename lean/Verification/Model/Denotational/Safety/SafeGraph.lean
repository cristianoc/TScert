module

public import Verification.Model.Operational.ControlFlowMachine
public import Verification.Model.Operational.ObjectCoherence
public import Verification.Model.Denotational.Worlds.KindsWrites
public import Verification.Model.Denotational.Safety.Safety

@[expose] public section

/-! Step-indexed safety and reference validity for the operational CFG machine. -/
namespace Verification.ControlFlow
open PointClaims

/-- **The references a graph state holds** are valid: its environment's
values, a running term's, a returned or thrown value's. -/
def StateRefs {n : Nat} (W : WorldT n) : State → Prop
  | .at _ ρ => ∀ i, RefsOk W (ρ i)
  | .eval t ρ _ _ => RefsOk W t ∧ ∀ i, RefsOk W (ρ i)
  | .done v => RefsOk W v
  | .raised v => RefsOk W v

theorem push_refs {n : Nat} {W : WorldT n} {v : Tm} {ρ : Env} (hv : RefsOk W v) (hρ : ∀ i, RefsOk W (ρ i)) :
    ∀ i, RefsOk W (push v ρ i)
  | 0 => hv
  | i + 1 => hρ i

theorem mapEnv_refs {n : Nat} {W : WorldT n} {ρ : Env} (m : PointClaims.Mapping) (hρ : ∀ i, RefsOk W (ρ i)) :
    ∀ i, RefsOk W (mapEnv m ρ i) := fun _ => hρ _

mutual
/-- **A source term mentions no location**: `refs` of a term
`ObjectCoherence.sourceTerm` admits is empty, by induction on the term. -/
theorem sourceTerm_refs : ∀ {t : Tm}, ObjectCoherence.sourceTerm t = true → refs t = []
  | .var _, _ | .nul, _ | .undef, _ | .tru, _ | .fls, _ | .num _, _ | .str _, _ | .bigint _, _
  | .sym _, _ => rfl
  | .invoke f r args, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1.1, sourceTerm_refs h.1.2, sourceArgs_refs h.2, List.append_nil]
  | .construct f args, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1, sourceArgs_refs h.2, List.append_nil]
  | .letE a b, h | .writeAt _ a b, h | .arith _ a b, h | .elemAt a b, h | .merge _ a b, h
  | .indexAt a b, h | .makeKey a b, h | .truncSpine a b, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1, sourceTerm_refs h.2, List.append_nil]
  | .readAt _ a, h | .test _ a, h | .lenOf a, h | .spread a, h | .throw a, h => by
    simp only [ObjectCoherence.sourceTerm] at h
    simp only [refs, sourceTerm_refs h]
  | .setElem a b c, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1.1, sourceTerm_refs h.1.2, sourceTerm_refs h.2, List.append_nil]
  | .ite c a b, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1.1, sourceTerm_refs h.1.2, sourceTerm_refs h.2, List.append_nil]
  | .arrLit xs, h => by
    simp only [ObjectCoherence.sourceTerm] at h
    simp only [refs, sourceArgs_refs h]
  | .makeAt .absent _ xs, h => by
    simp only [ObjectCoherence.sourceTerm] at h
    simp only [refs, sourceArgs_refs h]
  | .makeAt (.bound t r pre) _ xs, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceTerm_refs h.1.1.1, sourceTerm_refs h.1.1.2, sourceArgs_refs h.1.2,
      sourceArgs_refs h.2, List.append_nil]
  | .makeAt (.graph _ E _ _ caps _ _ comp) _ xs, h => by
    simp only [ObjectCoherence.sourceTerm, Bool.and_eq_true] at h
    simp only [refs, sourceArgs_refs h.1.1, sourceArgs_refs h.1.2, sourceArgs_refs h.2, List.append_nil]
  | .objAt .., h | .arr _, h | .viewSpine .., h | .makeAt (.view ..) _ _, h | .goto .., h | .frame .., h => by
    simp [ObjectCoherence.sourceTerm] at h

theorem sourceArgs_refs : ∀ {xs : List Tm}, ObjectCoherence.sourceArgs xs = true → refsArgs xs = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [ObjectCoherence.sourceArgs, Bool.and_eq_true] at h
    simp only [refsArgs, sourceTerm_refs h.1, sourceArgs_refs h.2, List.append_nil]
end

/-- **A source term has valid references in every world**: it mentions no
location. -/
theorem sourceTerm_refsOk {t : Tm} (h : ObjectCoherence.sourceTerm t = true) {n : Nat} (W : WorldT n) :
    RefsOk W t := fun r hr => by rw [sourceTerm_refs h] at hr; cases hr

/-- **A program of source terms has valid node expressions in every world.** -/
theorem program_source_refsOk {P : Program} (h : P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true)
    {n : Nat} (W : WorldT n) : ∀ node ∈ P, RefsOk W node.expression :=
  fun node hn => sourceTerm_refsOk (List.all_eq_true.mp h node hn) W

/-- A node's instantiated expression refers to the node's and the
environment's references. -/
theorem node_refs {n : Nat} {W : WorldT n} {e : Tm} {ρ : Env} (he : RefsOk W e) (hρ : ∀ i, RefsOk W (ρ i)) :
    RefsOk W (instantiate 0 ρ e) := fun r hr =>
  (Kinds.instantiate_refs ρ e 0 r hr).elim (he r) (fun ⟨i, hi⟩ => hρ i r hi)

/-- The graph machine is safe: its state's references are valid, and it
returns a value of the result type, ends by a throw of a closed value, or
takes a transition. -/
def SafeGraph (Ξ : Fam) (P : Program) (T : Fam) : (n : Nat) → WorldT n → Heap → State → Prop
  | 0, W, _, s => StateRefs W s
  | n+1, W, h, s => StateRefs W s ∧
    (((∃ v, s = .done v ∧ isVal v = true ∧ T (n+1) W v) ∨ (∃ v, s = .raised v ∧ Scoped 0 v ∧ Ξ (n+1) W v)) ∨
    ∃ U : WorldT n, ∃ h' s', WExt (trunc n (Nat.le_succ n) W) U ∧
      WorldAdm U ∧ Transition P h s h' s' ∧ HeapOk n U h' ∧ SafeGraph Ξ P T n U h' s')


end Verification.ControlFlow
