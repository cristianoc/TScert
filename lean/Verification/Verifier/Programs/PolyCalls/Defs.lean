module

public import Verification.Verifier.Programs.EffectSpecCheck
public import Verification.Verifier.Programs.LocalConfinement

@[expose] public section

namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 1: `NoPrivRef` ↔ `Confinement.NoPriv` and `Anchored` from `Steps` -/

mutual
theorem tmVals_eq_vals (t : Tm) :
    CallEffects.tmVals t = vals allC Realm.all true true t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent => rfl
    | view s f n => rfl
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r, tmValsArgs_eq_valsArgs pre]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs caps]
  | makeAt cc ns xs =>
    cases cc with
    | absent => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | view s f n => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r,
        tmValsArgs_eq_valsArgs pre, tmValsArgs_eq_valsArgs xs]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E,
        tmValsArgs_eq_valsArgs caps, tmValsArgs_eq_valsArgs xs]
  | invoke f r args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmVals_eq_vals r, tmValsArgs_eq_valsArgs args]
  | construct f args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmValsArgs_eq_valsArgs args]
  | letE a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | readAt _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | indexAt a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | writeAt _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | test _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | ite c a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals c, tmVals_eq_vals a, tmVals_eq_vals b]
  | arith _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | arrLit xs => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
  | elemAt a i => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i]
  | setElem a i v => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i, tmVals_eq_vals v]
  | truncSpine a k => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals k]
  | lenOf a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | spread a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | throw a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | merge _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | makeKey k a => simp [CallEffects.tmVals, vals, tmVals_eq_vals k, tmVals_eq_vals a]
  | goto E _ _ L d _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d]
  | frame E _ t L d _ _ _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d, tmVals_eq_vals t]
  | _ => rfl
termination_by structural t

theorem tmValsArgs_eq_valsArgs (xs : List Tm) :
    CallEffects.tmValsArgs xs = valsArgs allC Realm.all true true xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [CallEffects.tmValsArgs, valsArgs, tmVals_eq_vals x, tmValsArgs_eq_valsArgs xs]
termination_by structural xs
end

theorem valDirectLoc_iff_next {v : Val} {l : Nat} :
    CallEffects.valDirectLoc v l ↔ ∃ a, next v a = some l := by
  constructor
  · rintro (⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, hm⟩ | ⟨f, buf, cs, rfl, hm⟩)
    · exact ⟨.key k, by simpa [next, fieldsOf] using hlk⟩
    · exact ⟨.view, rfl⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
  · rintro ⟨a, ha⟩
    cases a with
    | key k =>
      cases v <;> simp [next, fieldsOf] at ha
      case objAt fs c i => exact .inl ⟨fs, c, i, k, rfl, ha⟩
    | view =>
      cases v <;> simp [next, HeapKnowledge.descriptorSpine] at ha
      case objAt fs cc i =>
        cases cc <;> simp at ha
        case view s f n => subst ha; exact .inr (.inl ⟨fs, f, n, i, rfl⟩)
    | cell idx =>
      cases v <;> simp [next, spineEntries] at ha
      case arr ls =>
        cases hg : ls[idx]? with
        | none => rw [hg] at ha; cases ha
        | some o =>
          rw [hg] at ha
          cases o with
          | none => cases ha
          | some l' =>
            simp at ha; subst ha
            exact .inr (.inr (.inl ⟨ls, rfl, List.mem_of_getElem? hg⟩))
      case viewSpine f buf cs =>
        cases hg : cs[idx]? with
        | none => rw [hg] at ha; cases ha
        | some l' =>
          simp [hg] at ha; subst ha
          exact .inr (.inr (.inr ⟨f, buf, cs, rfl, List.mem_of_getElem? hg⟩))
    | code _ => simp [next] at ha

mutual
theorem tmVals_trans (t : Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmVals t →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmVals t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | ((ht | hr) | hp)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inr (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inr (.inr (tmValsArgs_trans pre hp hb))
    | graph ar E K st caps k rest comp =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | (hE | hC)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (tmValsArgs_trans E hE hb))
      · exact .inr (.inr (tmValsArgs_trans caps hC hb))
  | arr ls =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | viewSpine f buf cs =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | makeAt cc ns xs =>
    cases cc with
    | absent => intro a b ha hb; exact tmValsArgs_trans xs ha hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons] at ha ⊢
      rcases ha with rfl | hx
      · simp only [CallEffects.tmVals, List.mem_singleton] at hb; exact .inl hb
      · exact .inr (tmValsArgs_trans xs hx hb)
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with ((ht | hr) | hp) | hx
      · exact .inl (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inl (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inl (.inr (tmValsArgs_trans pre hp hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
    | graph _ E _ _ caps _ _ _ =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with (hE | hC) | hx
      · exact .inl (.inl (tmValsArgs_trans E hE hb))
      · exact .inl (.inr (tmValsArgs_trans caps hC hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
  | invoke f r args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hf | hr) | hargs
    · exact .inl (.inl (tmVals_trans f hf hb))
    · exact .inl (.inr (tmVals_trans r hr hb))
    · exact .inr (tmValsArgs_trans args hargs hb)
  | construct f args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with hf | hargs
    · exact .inl (tmVals_trans f hf hb)
    · exact .inr (tmValsArgs_trans args hargs hb)
  | letE x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | readAt _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | indexAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | writeAt _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | test _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | ite c x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hc | hx) | hy
    · exact .inl (.inl (tmVals_trans c hc hb))
    · exact .inl (.inr (tmVals_trans x hx hb))
    · exact .inr (tmVals_trans y hy hb)
  | arith _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | arrLit xs => intro a b ha hb; exact tmValsArgs_trans xs ha hb
  | elemAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | setElem x y z =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hx | hy) | hz
    · exact .inl (.inl (tmVals_trans x hx hb))
    · exact .inl (.inr (tmVals_trans y hy hb))
    · exact .inr (tmVals_trans z hz hb)
  | truncSpine x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | lenOf x => intro a b ha hb; exact tmVals_trans x ha hb
  | spread x => intro a b ha hb; exact tmVals_trans x ha hb
  | throw x => intro a b ha hb; exact tmVals_trans x ha hb
  | merge _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | makeKey x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | goto E _ _ L d _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hE | hL) | hd
    · exact .inl (.inl (tmValsArgs_trans E hE hb))
    · exact .inl (.inr (tmValsArgs_trans L hL hb))
    · exact .inr (tmVals_trans d hd hb)
  | frame E _ x L d _ _ _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with ((hE | hL) | hd) | hx
    · exact .inl (.inl (.inl (tmValsArgs_trans E hE hb)))
    · exact .inl (.inl (.inr (tmValsArgs_trans L hL hb)))
    · exact .inl (.inr (tmVals_trans d hd hb))
    · exact .inr (tmVals_trans x hx hb)
  | _ => intro _ _ ha; simp [CallEffects.tmVals] at ha
termination_by structural t

theorem tmValsArgs_trans (xs : List Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmValsArgs xs →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmValsArgs xs := by
  cases xs with
  | nil => intro _ _ ha; simp [CallEffects.tmValsArgs] at ha
  | cons x xs =>
    intro a b ha hb
    simp only [CallEffects.tmValsArgs, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmValsArgs_trans xs h hb)
termination_by structural xs
end

private theorem mem_tmVals_of_codeVals {u x : Val} (h : x ∈ codeVals allC u) :
    x ∈ CallEffects.tmVals u := by
  rw [tmVals_eq_vals]
  cases u with
  | objAt fs cc i => rw [vals_objAt]; exact List.mem_cons_of_mem _ h
  | _ => simp [codeVals] at h

private theorem mem_tmVals_of_codeReach {u x : Val} (h : CodeReach allC u x) :
    x = u ∨ x ∈ CallEffects.tmVals u := by
  induction h with
  | refl => exact .inl rfl
  | @step v y w hxy _ ih =>
    right
    have hy : y ∈ CallEffects.tmVals v := mem_tmVals_of_codeVals hxy
    rcases ih with rfl | hwy
    · exact hy
    · exact tmVals_trans v hy hwy

private theorem codeReach_of_mem_tmVals {u x : Val} (hu : isVal u = true)
    (hx : x ∈ CallEffects.tmVals u) : CodeReach allC u x := by
  cases u with
  | objAt fs cc i =>
    rw [tmVals_eq_vals, vals_objAt] at hx
    rcases List.mem_cons.mp hx with rfl | hc
    · exact .refl _
    · exact .step hc (.refl _)
  | arr ls =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | viewSpine f buf cs =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    simp only [CallEffects.tmVals, List.not_mem_nil] at hx
  | _ => simp [isVal] at hu

theorem noPrivRef_iff_noPriv {Priv : Nat → Prop} {v : Val} (hv : isVal v = true) :
    CallEffects.NoPrivRef Priv v ↔ Confinement.NoPriv Priv v := by
  constructor
  · intro h l ⟨x, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc x l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    rcases mem_tmVals_of_codeReach hcr with rfl | hm
    · have hxv : x ∈ CallEffects.tmVals x := by
        rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      exact h x hxv l hdl
    · exact h x hm l hdl
  · intro h x hx l hdl
    obtain ⟨a, hnx⟩ := valDirectLoc_iff_next.mp hdl
    exact h l ⟨x, codeReach_of_mem_tmVals hv hx, a, hnx⟩

theorem closedOutRef_iff_closedOut {h : Heap} (hh : HeapVals h) {Priv : Nat → Prop} :
    CallEffects.ClosedOutRef h Priv ↔ Confinement.ClosedOut h Priv := by
  constructor
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mp (hcl m hlt hnp v hv)
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mpr (hcl m hlt hnp v hv)

/-- **Any `Steps` run of a callback invocation is anchored against its closure,
receiver, and arguments** (proved from `Confinement.steps_confined_unreachable`). -/
theorem steps_anchored {k : Nat} {h h' : Heap} {cb r_cb : Val} {args_cb : List Val} {res u : Tm}
    (hh : HeapVals h)
    (hsteps : Steps k h res h' u)
    {Priv : Nat → Prop}
    (hnp_cb : CallEffects.NoPrivRef Priv cb)
    (hnp_r : CallEffects.NoPrivRef Priv r_cb)
    (hnp_args : ∀ a ∈ args_cb, CallEffects.NoPrivRef Priv a)
    (hbound : ∀ l, Priv l → l < h.length)
    (hclosed : CallEffects.ClosedOutRef h Priv)
    (hres_src : ∀ x ∈ vals allC Realm.empty true false res,
      x ∈ CallEffects.tmVals cb ∨ x ∈ CallEffects.tmVals r_cb ∨
      ∃ a ∈ args_cb, x ∈ CallEffects.tmVals a) :
    (∀ l, Priv l → h'[l]? = h[l]?) ∧ CallEffects.ClosedOutRef h' Priv := by
  have hcl : Confinement.ClosedOut h Priv := (closedOutRef_iff_closedOut hh).mp hclosed
  have hroots : ∀ x ∈ vals allC Realm.empty true false res, Confinement.NoPriv Priv x := by
    intro x hx l ⟨y, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc y l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    have hy_in_x : y ∈ CallEffects.tmVals x := by
      rcases mem_tmVals_of_codeReach hcr with rfl | hm
      · rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      · exact hm
    rcases hres_src x hx with h1 | h2 | ⟨a', ha', h3⟩
    · exact hnp_cb y (tmVals_trans cb h1 hy_in_x) l hdl
    · exact hnp_r y (tmVals_trans r_cb h2 hy_in_x) l hdl
    · exact hnp_args a' ha' y (tmVals_trans a' h3 hy_in_x) l hdl
  have hh' : HeapVals h' := by
    clear hroots hres_src hclosed hbound hnp_args hnp_r hnp_cb hcl
    induction hsteps with
    | refl => exact hh
    | next hs _ ih => exact ih (Confinement.step_heapVals hs hh)
  obtain ⟨hsame, hcl', _⟩ := steps_confined_unreachable hh hsteps hbound hcl hroots
  exact ⟨hsame, (closedOutRef_iff_closedOut hh').mpr hcl'⟩

/-- Anchoring directly from `NoPrivRef Priv res` and `Steps k h res h' u`. -/
theorem steps_anchored_of_noPrivRef {k : Nat} {h h' : Heap} {res u : Tm}
    (hh : HeapVals h) (hsteps : Steps k h res h' u)
    {Priv : Nat → Prop} (hnp : CallEffects.NoPrivRef Priv res)
    (hbound : ∀ l, Priv l → l < h.length) (hclosed : CallEffects.ClosedOutRef h Priv) :
    (∀ l, Priv l → h'[l]? = h[l]?) ∧ CallEffects.ClosedOutRef h' Priv := by
  have hcl : Confinement.ClosedOut h Priv := (closedOutRef_iff_closedOut hh).mp hclosed
  have hroots : ∀ x ∈ vals allC Realm.empty true false res, Confinement.NoPriv Priv x := by
    intro x hx l ⟨y, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc y l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    have hxin : x ∈ CallEffects.tmVals res := by
      rw [tmVals_eq_vals]
      exact vals_all allC res Realm.empty true false hx
    have hy_in_x : y ∈ CallEffects.tmVals x := by
      rcases mem_tmVals_of_codeReach hcr with rfl | hm
      · rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      · exact hm
    exact hnp y (tmVals_trans res hxin hy_in_x) l hdl
  have hh' : HeapVals h' := by
    clear hroots hclosed hbound hnp hcl
    induction hsteps with
    | refl => exact hh
    | next hs _ ih => exact ih (Confinement.step_heapVals hs hh)
  obtain ⟨hsame, hcl', _⟩ := steps_confined_unreachable hh hsteps hbound hcl hroots
  exact ⟨hsame, (closedOutRef_iff_closedOut hh').mpr hcl'⟩

/-! ## Section 2: Inert types and unconditional `NoPrivRef` -/

/-- Whether a single normalized clause denotes only primitive (inert) values
carrying no heap references. -/
def isInertClause {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .bool | .boolLit _ | .num | .numLit _ | .undef | .str | .strLit _
  | .bigint | .symbol | .bigintLit _ | .symbolLit _ | .numIn _ | .strIn _ | .int => true
  | _ => false

/-- Whether `A` is a plain type whose every expanded clause is inert. -/
def isInertTy [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all isInertClause

private theorem noPrivRef_of_inert_tmVals {Priv : Nat → Prop} {v : Val}
    (h : CallEffects.tmVals v = []) : CallEffects.NoPrivRef Priv v := by
  intro x hx; rw [h] at hx; cases hx

private theorem semWithArgsWith_inert {Ξ : Fam} {X : List ι → Fam} {P : List ι → ArgFam}
    {cbSig : List ι → Fam → ArgFam → Fam → Prop} {c : PositiveNormalization.Clause (List ι)}
    (hi : isInertClause c = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : PositiveNormalization.semWithArgsWith Ξ X P cbSig c n W v) :
    CallEffects.tmVals v = [] := by
  cases c with
  | nul =>
    simp only [PositiveNormalization.semWithArgsWith, nulT] at hv; subst hv; rfl
  | undef =>
    simp only [PositiveNormalization.semWithArgsWith, undefT] at hv; subst hv; rfl
  | bool =>
    simp only [PositiveNormalization.semWithArgsWith, boolT] at hv
    rcases hv with rfl | rfl <;> rfl
  | boolLit b =>
    simp only [PositiveNormalization.semWithArgsWith] at hv
    cases b <;> subst hv <;> rfl
  | num =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | numLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | int =>
    obtain ⟨_, rfl, _⟩ := hv; rfl
  | str =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | strLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | bigint =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | bigintLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | symbol =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | symbolLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | numIn _ =>
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | strIn _ =>
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | _ => simp [isInertClause] at hi

/-- **Every value of an inert type satisfies `NoPrivRef Priv` for every `Priv`** (proved). -/
theorem isInertTy_noPrivRef [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι}
    (hi : isInertTy G A = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : meaning G A n W v) (Priv : Nat → Prop) :
    CallEffects.NoPrivRef Priv v := by
  simp only [isInertTy, Bool.and_eq_true] at hi
  obtain ⟨c, hc, hsem⟩ := (expand_sem G A hi.1 n W v).mp hv
  have hic : isInertClause c = true := List.all_eq_true.mp hi.2 c hc
  exact noPrivRef_of_inert_tmVals (semWithArgsWith_inert hic hsem.1)

private theorem semWithArgsWith_inert_notObjArr {Ξ : Fam} {X : List ι → Fam} {P : List ι → ArgFam}
    {cbSig : List ι → Fam → ArgFam → Fam → Prop} {c : PositiveNormalization.Clause (List ι)}
    (hi : isInertClause c = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : PositiveNormalization.semWithArgsWith Ξ X P cbSig c n W v) :
    Footprints.isObj v = false ∧ Footprints.isArr v = false := by
  cases c with
  | nul =>
    simp only [PositiveNormalization.semWithArgsWith, nulT] at hv; subst hv; exact ⟨rfl, rfl⟩
  | undef =>
    simp only [PositiveNormalization.semWithArgsWith, undefT] at hv; subst hv; exact ⟨rfl, rfl⟩
  | bool =>
    simp only [PositiveNormalization.semWithArgsWith, boolT] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | boolLit b =>
    simp only [PositiveNormalization.semWithArgsWith] at hv
    cases b <;> subst hv <;> exact ⟨rfl, rfl⟩
  | num => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | numLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | int => obtain ⟨_, rfl, _⟩ := hv; exact ⟨rfl, rfl⟩
  | str => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | strLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | bigint => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | bigintLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | symbol => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | symbolLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | numIn _ => obtain ⟨_, _, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | strIn _ => obtain ⟨_, _, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | _ => simp [isInertClause] at hi

theorem isInertTy_notObjArr [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι}
    (hi : isInertTy G A = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : meaning G A n W v) :
    Footprints.isObj v = false ∧ Footprints.isArr v = false := by
  simp only [isInertTy, Bool.and_eq_true] at hi
  obtain ⟨c, hc, hsem⟩ := (expand_sem G A hi.1 n W v).mp hv
  exact semWithArgsWith_inert_notObjArr (List.all_eq_true.mp hi.2 c hc) hsem.1

/-- Whether every expanded clause of `A` is either inert (so not an object with
field `fk`) or a record/dict clause whose required field `fk` has an inert type. -/
def fieldIsInert [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) (fk : PropKey) : Bool :=
  G.plainTy A &&
  (expand G A).all fun cl =>
    isInertClause cl ||
    match cl with
    | .refs a _ _ _ _ _ _ | .dict a _ _ _ _ _ _ _ _ =>
        a.any fun (k, _, ty) => k == fk && isInertTy G ty
    | _ => false

theorem fieldIsInert_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (A : Ty ι) (fk : PropKey) :
    fieldIsInert (reassign G η) A fk = fieldIsInert G A fk := by
  have hi : isInertTy (reassign G η) = isInertTy G := by
    funext S; simp only [isInertTy, Parametricity.expand_reassign]; rfl
  simp only [fieldIsInert, Parametricity.expand_reassign, hi]; rfl

/-- Writing an inert value into an inert-typed required field at positive step
budget satisfies `Footprints.ScalarStep`. -/
theorem fieldIsInert_scalar [DecidableEq ι] {G : NormalGraph ι} {A B : Ty ι} {fk : PropKey}
    (hfi : fieldIsInert G A fk = true) (hiy : isInertTy G B = true)
    {n : Nat} (hn : 0 < n) {W : WorldT n} {h : Heap} (hok : HeapOk n W h)
    {fs : List (PropKey × Nat)} {cd : CallCode} {oid loc : Nat} {u v' : Val}
    (hx : meaning G A n W (.objAt fs cd oid))
    (hlk : fs.lookup fk = some loc) (hu : h[loc]? = some u)
    (hy : meaning G B n W v') :
    Footprints.ScalarStep u v' := by
  simp only [fieldIsInert, Bool.and_eq_true, List.all_eq_true] at hfi
  obtain ⟨hplA, hall⟩ := hfi
  obtain ⟨cl, hcl_mem, hsem⟩ := (expand_sem G A hplA n W (.objAt fs cd oid)).mp hx
  have hcl_ok := hall cl hcl_mem
  rcases Bool.or_eq_true_iff.mp hcl_ok with hin | hrec
  · have hno := (semWithArgsWith_inert_notObjArr hin hsem.1).1
    simp [Footprints.isObj] at hno
  · have extractRec : ∀ (a : List (Stored (List ι))),
        a.any (fun (k, _, ty) => k == fk && isInertTy G ty) = true →
        recT (ReferenceConjunctions.famsOf (meaning G) a) n W (.objAt fs cd oid) →
        Footprints.isObj u = false ∧ Footprints.isArr u = false := by
      intro a hany hrt
      obtain ⟨⟨k0, sr, ty⟩, hmem_a, hpred⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hk0, hity⟩ := hpred
      subst k0
      obtain ⟨flds, oid', heq_o, _, hfields⟩ := hrt
      cases heq_o
      have hmem_f : (fk, sr, meaning G ty) ∈ ReferenceConjunctions.famsOf (meaning G) a :=
        List.mem_map.mpr ⟨(fk, sr, ty), hmem_a, rfl⟩
      obtain ⟨l', c', hlk', hlu, _, hctr⟩ := hfields fk sr (meaning G ty) hmem_f
      rw [hlk] at hlk'; cases hlk'
      obtain ⟨u0, hu0, hmeet⟩ := hok.1.2 loc c' hlu
      rw [hu] at hu0; cases hu0
      have hty_u : meaning G ty 0 (trunc 0 (Nat.zero_le n) W) u :=
        (hctr 0 hn (trunc 0 (Nat.zero_le n) W) u).mp (hmeet 0 hn)
      exact isInertTy_notObjArr hity hty_u
    have hu_na : Footprints.isObj u = false ∧ Footprints.isArr u = false := by
      cases cl with
      | refs a _ _ _ _ _ _ => exact extractRec a hrec hsem.1.1.1
      | dict a _ _ _ _ _ _ _ _ => exact extractRec a hrec hsem.1.1.1
      | _ => cases hrec
    exact ⟨hu_na.1, hu_na.2, (isInertTy_notObjArr hiy hy).2⟩

/-- Whether an arrow's every parameter is an inert type (its receiver under
`cbSigOf` is already restricted to `undefT`). -/
def isInertArrow [DecidableEq ι] (G : NormalGraph ι) (a : CallEffects.Arrow (Ty ι)) : Bool :=
  a.arguments.all (isInertTy G)

/-- Whether a callback parameter type `S` admits only inert callback receivers
and arguments (allowing optional `| undefined | null`). -/
def isInertCbParam [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) : Bool :=
  S.all (fun i => G.plain i) &&
  (S.flatMap G.clauses).all fun c => match c with
    | .undef | .nul => true
    | .arrs [a] [] | .callable _ _ [a] [] _ => isInertArrow G a
    | _ => false

theorem isInertCbParam_sound [DecidableEq ι] {G : NormalGraph ι} {S : Ty ι}
    (hi : isInertCbParam G S = true) {rc : Fam} {acc : ArgFam} {res : Fam}
    (hcb : cbSigOf G (meaning G) S rc acc res) (Priv : Nat → Prop) :
    (∀ m V r_cb, rc m V r_cb → CallEffects.NoPrivRef Priv r_cb) ∧
    (∀ m V args_cb, acc m V args_cb → ∀ a ∈ args_cb, CallEffects.NoPrivRef Priv a) := by
  simp only [isInertCbParam, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨_, _, c, hc, a, hca, rfl, rfl, rfl⟩ := hcb
  have hci := hi.2 c hc
  have hia : isInertArrow G a = true := by
    rcases hca with rfl | ⟨p, r, m, rfl⟩ <;> simpa using hci
  simp only [isInertArrow, List.all_eq_true] at hia
  refine ⟨fun m V r_cb hr => by rw [hr.1]; exact noPrivRef_of_inert_tmVals rfl, fun m V args_cb ha a' ha' => ?_⟩
  obtain ⟨i, hi_idx⟩ := List.mem_iff_getElem?.mp ha'
  have hlt : i < args_cb.length := (List.getElem?_eq_some_iff.mp hi_idx).1
  have hle : args_cb.length ≤ a.arguments.length := by simpa using ha.1
  have hltA : i < a.arguments.length := Nat.lt_of_lt_of_le hlt hle
  have hAi : a.arguments[i]? = some a.arguments[i] := List.getElem?_eq_getElem hltA
  have hget : ((a.arguments.map (meaning G)).take args_cb.length)[i]? = some (meaning G a.arguments[i]) := by
    rw [List.getElem?_take_of_lt hlt, List.getElem?_map, hAi]; rfl
  have hm : meaning G a.arguments[i] m V a' := ArgsT_getElem? ha.2.1 hget hi_idx
  exact isInertTy_noPrivRef (hia a.arguments[i] (List.mem_of_getElem? hAi)) hm Priv

/-! ## Section 3: `EffectSpec.Same`, `OwnStep`, and `InterleavedAt` composition -/

/-- Whether an `EffectRegion`'s membership depends on no heap reads (`h` is ignored). -/
def regionReadsNoHeap : EffectRegion → Bool
  | .modState => true
  | .fields => false
  | .base (.field _ _) | .base (.fields _)
  | .base (.spine _ [])
  | .base (.path _ [] _) | .base (.pathFields _ []) => true
  | _ => false

theorem regionMem_of_noHeap {R : EffectRegion} (hnh : regionReadsNoHeap R = true)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h₀ h : Heap) (l : Nat) :
    R.mem modLoc ρ h l = R.mem modLoc ρ h₀ l := by
  cases R with
  | modState => rfl
  | fields => simp [regionReadsNoHeap] at hnh
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field _ _ | fields _ => rfl
    | spine x p =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path x p k =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | all | allFields | cls _ | cells _ | viewBuffer _ _ | pathCells _ _ | elemSpines _ _ =>
      simp [regionReadsNoHeap] at hnh

/-- Every `EffectSpec` with no heap-reading regions trivially satisfies `Same`
for every heap extension `h₀.length ≤ h.length`. -/
def specReadsNoHeap (sp : EffectSpec) : Bool :=
  sp.entries.all fun e => regionReadsNoHeap e.1

theorem effectSpec_same_of_noHeap {sp : EffectSpec} (hnh : specReadsNoHeap sp = true)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) {h₀ h : Heap} (hlen : h₀.length ≤ h.length) :
    sp.Same modLoc ρ h₀ h := by
  refine ⟨hlen, fun l _ => ?_⟩
  have hcov : sp.cov modLoc ρ h l = sp.cov modLoc ρ h₀ l := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro e he
    exact regionMem_of_noHeap (List.all_eq_true.mp hnh e he) modLoc ρ h₀ h l
  simp [EffectSpec.bnd, hcov]

theorem effectSpec_same_refl (sp : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h₀ : Heap) :
    sp.Same modLoc ρ h₀ h₀ :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- `InterleavedAt` always grows the heap when every callback step grows the heap. -/
theorem InterleavedAt.length_le {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    h₀.length ≤ h.length := by
  induction hint with
  | refl => exact Nat.le_refl _
  | ownStep _ hown ih => exact Nat.le_trans ih hown.2.1
  | cbStep _ hk hI ih => exact Nat.le_trans ih (hI_len _ _ _ _ _ hk hI)

/-- Every location in `owned` of `InterleavedAt` lies in `[h₀.length, h.length)`. -/
theorem InterleavedAt.owned_bounds {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    ∀ l, owned l → h₀.length ≤ l ∧ l < h.length := by
  induction hint with
  | refl => intro l hl; exact False.elim hl
  | ownStep h1 hown ih =>
    intro l hl
    have hlen1 := InterleavedAt.length_le hI_len h1
    obtain ⟨_, hlen_step, _, _, _, hnew, _, _⟩ := hown
    rcases hnew l hl with ho | ⟨hge, hlt⟩
    · have ⟨h1a, h1b⟩ := ih l ho
      exact ⟨h1a, Nat.lt_of_lt_of_le h1b hlen_step⟩
    · exact ⟨Nat.le_trans hlen1 hge, hlt⟩
  | cbStep _ hk hI ih =>
    intro l hl
    have ⟨h1a, h1b⟩ := ih l hl
    exact ⟨h1a, Nat.lt_of_lt_of_le h1b (hI_len _ _ _ _ _ hk hI)⟩

/-- **Composition of `InterleavedAt` with an empty callback effect (`I k _ _ h₁ h₂ → h₂ = h₁`)**:
collapses directly to `own.Holds modLoc ρ h₀ h`. -/
theorem InterleavedAt.empty_holds {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_eq : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₂ = h₁)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    own.Holds modLoc ρ h₀ h := by
  induction hint with
  | refl => exact EffectSpec.holds_refl own modLoc ρ h₀
  | ownStep _ hown ih =>
    refine ⟨Nat.le_trans ih.1 hown.2.1, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hown.2.2.1 l v₁ hlt hv₁
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂⟩
  | cbStep _ hk hI ih =>
    rw [hI_eq _ _ _ _ _ hk hI]
    exact ih

private theorem change_max_le_left (a b : Change) : a.le (a.max b) = true := by
  cases a <;> cases b <;> rfl

private theorem change_max_le_right (a b : Change) : b.le (a.max b) = true := by
  cases a <;> cases b <;> rfl

theorem change_le_trans' {a b c : Change} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Change.le, decide_eq_true_eq] at h1 h2 ⊢; omega

private theorem change_le_any (a : Change) : a.le .any = true := by
  cases a <;> rfl

theorem le_maxChanges_of_mem' : ∀ {cs : List Change} {x : Change},
    x ∈ cs → x.le (CallEffects.maxChanges cs) = true := by
  intro cs
  induction cs with
  | nil => intro x hx; cases hx
  | cons d rest ih =>
    intro x hx
    simp only [CallEffects.maxChanges, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact change_max_le_left x (rest.foldr Change.max Change.keep)
    · exact change_le_trans' (ih hrest) (change_max_le_right d (rest.foldr Change.max Change.keep))

/-- Syntactic upper bound combining two `EffectSpec`s: preserves `keep` entries
when one or both sides have `dflt = .keep` by upgrading the `.keep`-default side's
non-`keep` entries to `.any` when the other side has non-`keep` default. -/
def combineSpecs (a b : EffectSpec) : EffectSpec :=
  if a.entries.isEmpty && a.dflt == .keep then b
  else if b.entries.isEmpty && b.dflt == .keep then a
  else if a.dflt == .keep && b.dflt == .keep then
    { entries := a.entries ++ b.entries, dflt := .keep }
  else if a.dflt == .keep then
    { entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
      dflt := b.dflt }
  else if b.dflt == .keep then
    { entries := a.entries ++ (b.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)),
      dflt := a.dflt }
  else
    { entries := [], dflt := .any }

private theorem upgradeNonKeep_bnd_ge_left (a b : EffectSpec) (ha : a.dflt = .keep)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (a.bnd modLoc ρ h l).le
      (({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
          dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
  by_cases hka : a.bnd modLoc ρ h l = .keep
  · rw [hka]; simp [Change.le, Change.rank]
  · have hmem : ∃ p ∈ a.entries, p.1.mem modLoc ρ h l = true ∧ p.2 ≠ .keep := by
      unfold EffectSpec.bnd at hka
      cases hcs : a.cov modLoc ρ h l with
      | nil => rw [hcs, ha] at hka; exact (hka rfl).elim
      | cons c1 rest1 =>
        rw [hcs] at hka
        have hmx := CallEffects.maxChanges_mem_of_ne_nil (cs := c1 :: rest1) (by simp)
        have hc_in : maxChanges (c1 :: rest1) ∈ a.cov modLoc ρ h l := by rw [hcs]; exact hmx
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_in
        obtain ⟨p, ⟨hp, hpm⟩, hpeq⟩ := hc_in
        exact ⟨p, hp, hpm, hpeq.symm ▸ hka⟩
    obtain ⟨⟨R, c⟩, hp, hpm, hne⟩ := hmem
    have hany_in : Change.any ∈
        ({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
           dflt := b.dflt } : EffectSpec).cov modLoc ρ h l := by
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter, List.mem_append, List.mem_filterMap]
      refine ⟨(R, .any), ⟨.inl ⟨(R, c), hp, ?_⟩, hpm⟩, rfl⟩
      have hbf : (c == .keep) = false := by cases c <;> simp_all
      simp [hbf]
    unfold EffectSpec.bnd
    cases hcs : ({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
                   dflt := b.dflt } : EffectSpec).cov modLoc ρ h l with
    | nil => rw [hcs] at hany_in; cases hany_in
    | cons d ds =>
      rw [hcs] at hany_in
      have hge := le_maxChanges_of_mem' hany_in
      have hmx_any : maxChanges (d :: ds) = .any := by
        cases hm : maxChanges (d :: ds) <;> simp [hm, Change.le, Change.rank] at hge ⊢
      dsimp only; rw [hmx_any]; exact change_le_any _

private theorem upgradeNonKeep_bnd_ge_right (a b : EffectSpec)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (b.bnd modLoc ρ h l).le
      (({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
          dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
  let aAny : List (EffectRegion × Change) :=
    a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, Change.any)
  show (b.bnd modLoc ρ h l).le (({ entries := aAny ++ b.entries, dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true
  have ha_all_any : ∀ p ∈ aAny, p.2 = .any := by
    intro p hp
    simp only [aAny, List.mem_filterMap] at hp
    obtain ⟨⟨R, c⟩, _, hres⟩ := hp
    split at hres <;> cases hres; rfl
  unfold EffectSpec.bnd EffectSpec.cov
  rw [List.filter_append, List.map_append]
  cases h1 : (aAny.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd with
  | nil =>
    simp only [List.nil_append]
    cases (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd <;> exact Change.le_refl _
  | cons c1 rest1 =>
    have hc1_mem : c1 ∈ (aAny.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd := by rw [h1]; simp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1_mem
    have hp_any : p.2 = .any := ha_all_any p (List.mem_filter.mp hp).1
    rw [hp_any, List.cons_append]
    have hge : Change.any.le (maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd))) = true :=
      le_maxChanges_of_mem' List.mem_cons_self
    have hmx_any : maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd)) = .any := by
      cases hm : maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd)) <;>
        simp [hm, Change.le, Change.rank] at hge ⊢
    dsimp only; rw [hmx_any]; exact change_le_any _

private theorem effectSpec_bnd_comm_entries (xs ys : List (EffectRegion × Change)) (dflt : Change)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (({ entries := xs ++ ys, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) =
    (({ entries := ys ++ xs, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) := by
  have hle : ∀ (u v : List (EffectRegion × Change)),
      (({ entries := u ++ v, dflt := dflt } : EffectSpec).bnd modLoc ρ h l).le
      (({ entries := v ++ u, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
    intro u v
    unfold EffectSpec.bnd EffectSpec.cov
    rw [List.filter_append, List.map_append, List.filter_append, List.map_append]
    generalize (u.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
    generalize (v.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
    cases h1 : cs1 ++ cs2 with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h1
      simp [Change.le_refl]
    | cons d ds =>
      cases h2 : cs2 ++ cs1 with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h2
        simp at h1
      | cons e es =>
        apply CallEffects.maxChanges_le_of_all
        intro x hx
        have hxin : x ∈ cs1 ++ cs2 := by rw [h1]; exact hx
        have hxin2 : x ∈ cs2 ++ cs1 := by
          rcases List.mem_append.mp hxin with h | h
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ h
        exact le_maxChanges_of_mem' (h2 ▸ hxin2)
  have h1 := hle xs ys
  have h2 := hle ys xs
  cases hA : ({ entries := xs ++ ys, dflt := dflt } : EffectSpec).bnd modLoc ρ h l <;>
    cases hB : ({ entries := ys ++ xs, dflt := dflt } : EffectSpec).bnd modLoc ρ h l <;>
    simp_all [Change.le, Change.rank]

theorem combineSpecs_bnd_ge_left (a b : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (a.bnd modLoc ρ h l).le ((combineSpecs a b).bnd modLoc ρ h l) = true := by
  unfold combineSpecs
  split
  · rename_i ha
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at ha
    simp [EffectSpec.bnd, EffectSpec.cov, ha.1, ha.2, Change.le, Change.rank]
  · split
    · exact Change.le_refl _
    · split
      · rename_i hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        unfold EffectSpec.bnd EffectSpec.cov
        rw [List.filter_append, List.map_append]
        generalize (a.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
        generalize (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
        cases cs1 with
        | nil =>
          rw [hd.1]
          cases cs2 <;> simp [Change.le, Change.rank]
        | cons c1 rest1 =>
          simp only [List.cons_append]
          cases cs2 with
          | nil => simp [Change.le_refl]
          | cons c2 rest2 =>
            apply CallEffects.maxChanges_le_of_all
            intro x hx
            exact le_maxChanges_of_mem' (List.mem_append_left _ hx)
      · split
        · rename_i ha
          exact upgradeNonKeep_bnd_ge_left a b (beq_iff_eq.mp ha) modLoc ρ h l
        · split
          · rw [effectSpec_bnd_comm_entries]
            exact upgradeNonKeep_bnd_ge_right b a modLoc ρ h l
          · simp [EffectSpec.bnd, EffectSpec.cov, change_le_any]

theorem combineSpecs_bnd_ge_right (a b : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (b.bnd modLoc ρ h l).le ((combineSpecs a b).bnd modLoc ρ h l) = true := by
  unfold combineSpecs
  split
  · exact Change.le_refl _
  · split
    · rename_i hb
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hb
      simp [EffectSpec.bnd, EffectSpec.cov, hb.1, hb.2, Change.le, Change.rank]
    · split
      · rename_i hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        unfold EffectSpec.bnd EffectSpec.cov
        rw [List.filter_append, List.map_append]
        generalize (a.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
        generalize (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
        cases cs2 with
        | nil =>
          rw [hd.2]
          cases cs1 <;> simp [Change.le, Change.rank]
        | cons c2 rest2 =>
          cases cs1 with
          | nil => simp [Change.le_refl]
          | cons c1 rest1 =>
            simp only [List.cons_append]
            apply CallEffects.maxChanges_le_of_all
            intro x hx
            exact le_maxChanges_of_mem' (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      · split
        · exact upgradeNonKeep_bnd_ge_right a b modLoc ρ h l
        · split
          · rename_i hb
            rw [effectSpec_bnd_comm_entries]
            exact upgradeNonKeep_bnd_ge_left b a (beq_iff_eq.mp hb) modLoc ρ h l
          · simp [EffectSpec.bnd, EffectSpec.cov, change_le_any]

/-- **Composition of `InterleavedAt` when every callback step is bounded by a
spec `S` at `h₀`**: yields `(combineSpecs own S).Holds modLoc ρ h₀ h`. -/
theorem InterleavedAt.combine_holds {own S : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_S : ∀ k r args h₁ h₂, k < nVars → h₀.length ≤ h₁.length → I k r args h₁ h₂ →
      h₁.length ≤ h₂.length ∧
      ∀ l v, l < h₀.length → h₁[l]? = some v →
        ∃ v', h₂[l]? = some v' ∧ (S.bnd modLoc ρ h₀ l).Holds h₀.length v v')
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    (combineSpecs own S).Holds modLoc ρ h₀ h := by
  induction hint with
  | refl => exact EffectSpec.holds_refl _ modLoc ρ h₀
  | ownStep _ hown ih =>
    refine ⟨Nat.le_trans ih.1 hown.2.1, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hown.2.2.1 l v₁ hlt hv₁
    have hch₂' := hch₂.mono (combineSpecs_bnd_ge_left own S modLoc ρ h₀ l)
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂'⟩
  | cbStep _ hk hI ih =>
    obtain ⟨hlen, hstep⟩ := hI_S _ _ _ _ _ hk ih.1 hI
    refine ⟨Nat.le_trans ih.1 hlen, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hstep l v₁ hlt hv₁
    have hch₂' := hch₂.mono (combineSpecs_bnd_ge_right own S modLoc ρ h₀ l)
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂'⟩

/-- **A single `EffectSpec` step `S.Holds modLoc ρ h₁ h₂` with `S.Same modLoc ρ h₀ h₁`
and `h₀.length ≤ h₁.length` satisfies `S.bnd modLoc ρ h₀ l` at `h₀.length`**. -/
theorem effectSpec_step_at_entry {S : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h₀ h₁ h₂ : Heap} (hsame : S.Same modLoc ρ h₀ h₁) (hholds : S.Holds modLoc ρ h₁ h₂) :
    h₁.length ≤ h₂.length ∧
    ∀ l v, l < h₀.length → h₁[l]? = some v →
      ∃ v', h₂[l]? = some v' ∧ (S.bnd modLoc ρ h₀ l).Holds h₀.length v v' := by
  refine ⟨hholds.1, fun l v hlt hv₁ => ?_⟩
  obtain ⟨v', hv', hch⟩ := hholds.2 l v hv₁
  rw [hsame.2 l hlt] at hch
  exact ⟨v', hv', Change.Holds.trans hsame.1 (Change.Holds.refl _ _ _) hch⟩

/-- **Remapping slot indices in a `Footprints.Region`**, returning `none` if any
slot falls outside `f`. -/
def mapFootprintRegion (f : Nat → Option Nat) : Region → Option Region
  | .field x k => (f x).map (Region.field · k)
  | .fields x => (f x).map Region.fields
  | .cells x => (f x).map Region.cells
  | .viewBuffer x p => (f x).map (Region.viewBuffer · p)
  | .cls s => some (.cls s)
  | .allFields => some .allFields
  | .all => some .all
  | .path x p k => (f x).map (Region.path · p k)
  | .pathFields x p => (f x).map (Region.pathFields · p)
  | .pathCells x p => (f x).map (Region.pathCells · p)
  | .spine x p => (f x).map (Region.spine · p)
  | .elemSpines x p => (f x).map (Region.elemSpines · p)

def mapEffectRegion (f : Nat → Option Nat) : EffectRegion → Option EffectRegion
  | .base r => (mapFootprintRegion f r).map .base
  | .reach x acc => (f x).map (EffectRegion.reach · acc)
  | .modState => some .modState
  | .fields => some .fields

/-- Remap every entry of `sp` through `f`. Returns `none` if any entry cannot be
mapped (e.g. names an unmapped slot). -/
def mapEffectSpec (f : Nat → Option Nat) (sp : EffectSpec) : Option EffectSpec := do
  let entries ← sp.entries.mapM fun (r, c) => do
    let r' ← mapEffectRegion f r
    pure (r', c)
  pure { entries := entries, dflt := sp.dflt }

theorem mapFootprintRegion_mem {f : Nat → Option Nat} {r r' : Region}
    (hm : mapFootprintRegion f r = some r') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (h : Heap) (l : Nat) :
    r'.mem ρ₂ h l = r.mem ρ₁ h l := by
  cases r with
  | field x k =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | fields x =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | cells x =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | viewBuffer x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | cls s => cases hm; rfl
  | allFields => cases hm; rfl
  | all => cases hm; rfl
  | path x p k =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | pathFields x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | pathCells x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | spine x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | elemSpines x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]

theorem mapEffectRegion_mem {f : Nat → Option Nat} {r r' : EffectRegion}
    (hm : mapEffectRegion f r = some r') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r'.mem modLoc ρ₂ h l = r.mem modLoc ρ₁ h l := by
  cases r with
  | base b =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨b', hb', rfl⟩ := hm
    exact mapFootprintRegion_mem hb' hρ h l
  | reach x acc =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    simp [EffectRegion.mem, CallEffects.reachMem, hρ x y hy]
  | modState => cases hm; rfl
  | fields => cases hm; rfl

theorem mapEffectSpec_bnd {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hm : mapEffectSpec f sp = some sp') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    sp'.bnd modLoc ρ₂ h l = sp.bnd modLoc ρ₁ h l := by
  unfold mapEffectSpec at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  have hcov : ({ entries := entries', dflt := sp.dflt } : EffectSpec).cov modLoc ρ₂ h l =
      sp.cov modLoc ρ₁ h l := by
    simp only [EffectSpec.cov]
    have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
        es.mapM (fun (r, c) => (mapEffectRegion f r).bind fun r' => some (r', c)) = some es' →
        (es'.filter (fun p => p.1.mem modLoc ρ₂ h l)).map Prod.snd =
        (es.filter (fun p => p.1.mem modLoc ρ₁ h l)).map Prod.snd := by
      intro es
      induction es with
      | nil => intro es' h1; cases h1; rfl
      | cons e rest ih =>
        intro es' h1
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', heq⟩, rest', hrest, rfl⟩ := h1
        cases heq
        have hr_mem := mapEffectRegion_mem hr'' hρ modLoc h l
        simp only [List.filter_cons, hr_mem]
        split <;> simp [ih rest' hrest]
    exact go sp.entries entries' hent
  simp [EffectSpec.bnd, hcov]

/-! ## Section 4: `ClosureOrigin`, `ClosureTable`, `CallInst`, `SelfPoly`, and `Goal` -/

/-- Provenance of a closure object created by `.makeAt (.graph ...)` in a CFG. -/
structure ClosureOrigin where
  arity : Nat
  exprs : List Tm
  conts : List (ControlFlow.Continuation × Option ControlFlow.Target)
  start : Nat
  capSlots : List Nat
  kind : Invoke
  rest : Bool
  comp : ComponentTag
  deriving DecidableEq, Repr

/-- Per-node table mapping CFG slots to known inline closure origins. -/
structure ClosureTable where
  nodes : Array (List (Nat × ClosureOrigin)) := #[]
  deriving DecidableEq, Repr

def ClosureTable.at (t : ClosureTable) (l : Nat) : List (Nat × ClosureOrigin) :=
  t.nodes.getD l []

/-- One verified polymorphic call-site instantiation per effect variable. -/
inductive CallInstKind where
  /-- Callback omitted or proven `undefined`: `I _ _ h h' := h' = h`. -/
  | empty
  /-- Closed local effect `spec` (at caller CFG slots at the call node) checked
  against inline closure `polyCodeIdx` in `cbSlot`. -/
  | closed (spec : CallEffects.EffectSpec) (cbSlot : Nat) (polyCodeIdx : Nat)
  /-- Direct forwarding of enclosing HOF's effect variable `outerVar` (via
  callback param `cbLinkParam`), optionally discharging direct own-fields/spines
  of locally confined `freshOwnedSlots` via `Anchored` + inert callback params. -/
  | forwardVar (outerVar : Nat) (cbLinkParam : Nat) (freshOwnedSlots : List Nat := [])
  /-- Forwarding `Join<E_outerVar, extra>` through an inline wrapper closure
  `polyCodeIdx` in `cbSlot`. -/
  | joinInline (outerVar : Nat) (extra : CallEffects.EffectSpec) (cbSlot : Nat)
      (polyCodeIdx : Nat) (freshOwnedSlots : List Nat := [])
  deriving DecidableEq, Repr

/-- Verified instantiation record for one polymorphic `.invoke` node `node`. -/
structure CallInst where
  node : Nat
  insts : List CallInstKind
  resultSpec : CallEffects.EffectSpec
  pubSlots : List Nat := []
  width : Nat := 0
  deriving DecidableEq, Repr

/-- Per-node entry-link and module-owned provenance table:
- `links`: `(slot, entryPos)` pairs stating `ρ slot = entry entryPos`;
- `modOwned`: slots holding a `ConfinedOrFresh initial.length W₀` value;
- `maybeOwned`: `(slot, entryPos)` pairs stating either `ρ slot = entry entryPos`
  or every field location of `ρ slot` lies in `SelfPoly`'s `owned` set (e.g. a
  default-parameter merge `stats: Stats = { count: 0 }`). -/
structure EntryLinkNode where
  links : List (Nat × Nat) := []
  modOwned : List Nat := []
  maybeOwned : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

structure EntryLinkTable where
  nodes : Array EntryLinkNode := #[]
  deriving DecidableEq, Repr

def EntryLinkTable.at (t : EntryLinkTable) (l : Nat) : EntryLinkNode :=
  t.nodes.getD l {}

def EntryLinkNode.slotOf (n : EntryLinkNode) (entryPos : Nat) : Option Nat :=
  n.links.findSome? fun (s, e) => if e == entryPos then some s else none

/-- One bounded-callback call node inside a polymorphic HOF or `Join` wrapper. -/
structure CbCallNode where
  node : Nat
  cbVar : Nat
  cbSlot : Nat
  boundAtNode : CallEffects.EffectSpec
  pubSlots : List Nat := []
  deriving DecidableEq, Repr

/-- Specification for verifying a polymorphic HOF's or `Join` wrapper's own CFG
body (`Bound`, `Anch`, `Meet`, and `OwnStep`). -/
structure SelfPoly where
  pe : CallEffects.PolyEffect
  /-- `(effectVar, entrySlot)` pairs identifying the entry slot holding each
  callback parameter (or captured outer callback for a `Join` wrapper). -/
  cbEntrySlots : List (Nat × Nat) := []
  /-- Entry row position offset (`0` when entry frame starts with receiver at `0`,
  or `1` when receiverless so param `p` is at slot `p` instead of `p + 1`).
  Mapping row position `pos` to entry slot: `if receiverless then pos - 1 else pos`. -/
  receiverless : Bool := false
  links : EntryLinkTable := {}
  confined : EffectSpecCheck.ConfinedEntry := {}
  cbNodes : List CbCallNode := []
  /-- Per-node flag: `true` iff no bounded callback or forwarding poly call
  can have executed on any path from `start` to this node (so every location
  `h₀.length ≤ l < h.length` belongs to `owned₁`). -/
  beforeCb : Array Bool := #[]
  /-- Number of non-capture entry slots (receiver + formal params, or formal
  params alone when `receiverless = true`); slots `≥ nParams` are captures /
  `self` guaranteed `NoPrivRef` by any caller's `noLeak`. -/
  nParams : Nat := 0
  deriving DecidableEq, Repr

/-- Environment for evaluating a `@callbackRequires` precondition relative to an
arbitrary outer call environment `outerEnv` (`0` = outer receiver, `m + 1` = outer
argument `m`). Coincides with `CallEffects.callbackPreEnv` when `outerEnv = callEnv r args`. -/
def callbackPreEnvOf (arity : Nat) (outerEnv : Env) (r_cb : Tm) (args_cb : List Tm) : Env :=
  fun s =>
    if s == 0 then r_cb
    else if s ≤ arity then args_cb.getD (s - 1) .undef
    else outerEnv (s - arity)

theorem callbackPreEnvOf_callEnv (arity : Nat) (r : Tm) (args : List Tm) (r_cb : Tm) (args_cb : List Tm) :
    callbackPreEnvOf arity (CallEffects.callEnv r args) r_cb args_cb =
      CallEffects.callbackPreEnv arity args r_cb args_cb := by
  funext s
  unfold callbackPreEnvOf CallEffects.callbackPreEnv envOf
  have hlen : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
    intro k; induction k with
    | zero => intro xs; rfl
    | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
  have hget : ∀ k (xs : List Tm) i, i < k → (CallArguments.parameters k xs)[i]? = some (xs.getD i .undef) := by
    intro k; induction k with
    | zero => intro _ _ hi; omega
    | succ k ih =>
      intro xs i hi
      cases xs with
      | nil =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [CallArguments.parameters, List.getElem?_cons_succ]
          exact ih [] i (by omega)
      | cons x xs =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [CallArguments.parameters, List.getElem?_cons_succ]
          exact ih xs i (by omega)
  cases s with
  | zero => rfl
  | succ s' =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ]
    by_cases hle : s' + 1 ≤ arity
    · simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getElem?_append_left (by rw [hlen]; omega), hget arity args_cb s' (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD]
    · simp only [hle, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp only [CallEffects.callEnv, show s' + 1 - arity ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
      congr 2; omega

/-- What a callback parameter's optional `@callbackRequires` precondition states
against an outer call environment `outerEnv`. -/
def cbPreHoldsEnv (c : CallEffects.CallbackParamSpec) (outerEnv : Env)
    (r_cb : Tm) (args_cb : List Tm) (h : Heap) : Prop :=
  match c.callbackPre with
  | none => True
  | some (arity, facts) =>
      ∀ F ∈ facts,
        let ρ := callbackPreEnvOf arity outerEnv r_cb args_cb
        F.HoldsAt ⟨ρ, h⟩ ρ h

theorem cbPreHoldsEnv_callEnv (c : CallEffects.CallbackParamSpec) (r : Tm) (args : List Tm)
    (r_cb : Tm) (args_cb : List Tm) (h : Heap) :
    cbPreHoldsEnv c (CallEffects.callEnv r args) r_cb args_cb h ↔ c.PreHolds args r_cb args_cb h := by
  unfold cbPreHoldsEnv CallEffects.CallbackParamSpec.PreHolds
  cases c.callbackPre with
  | none => exact Iff.rfl
  | some p => simp only [callbackPreEnvOf_callEnv]

theorem cbPreHoldsEnv_of_env {c : CallEffects.CallbackParamSpec} {n : Nat}
    (hwf : c.preWf = true) (hb : c.preBelowRow n = true) {ρ₁ ρ₂ : Env}
    (heq : ∀ i, 1 ≤ i → i ≤ n → ρ₁ i = ρ₂ i) {r_cb : Tm} {args_cb : List Tm} {h : Heap} :
    cbPreHoldsEnv c ρ₁ r_cb args_cb h ↔ cbPreHoldsEnv c ρ₂ r_cb args_cb h := by
  unfold cbPreHoldsEnv
  cases hp : c.callbackPre with
  | none => exact Iff.rfl
  | some p =>
    rcases p with ⟨arity, facts⟩
    simp only [CallEffects.CallbackParamSpec.preWf, hp, Bool.and_eq_true, List.all_eq_true,
      List.isEmpty_iff] at hwf
    simp only [CallEffects.CallbackParamSpec.preBelowRow, hp, List.all_eq_true, decide_eq_true_eq] at hb
    refine forall_congr' fun F => imp_congr_right fun hF => ?_
    have hslot : ∀ s ∈ F.slots, callbackPreEnvOf arity ρ₁ r_cb args_cb s = callbackPreEnvOf arity ρ₂ r_cb args_cb s := by
      intro s hs
      have hle := hb F hF s hs
      unfold callbackPreEnvOf
      split
      · rfl
      · split
        · rfl
        · exact heq (s - arity) (by omega) (by omega)
    have hemp : F.entrySlots = [] := (hwf.2 F hF).1
    exact (HeapKnowledge.IndexFact.holdsAt_congr hslot).trans
      (HeapKnowledge.IndexFact.holdsAt_congr_entry rfl (fun s hs => by rw [hemp] at hs; cases hs))

/-- Entry environment typing generalized for `nonEscaping` callback slots `S`:
every non-scoped slot inhabits `meaning G T`, while every slot in `S` inhabits
`CallEffects.ScopedArg (meaning G T)`. Reduces to `EnvOk` when `S = []`. -/
def ScopedEnvOk {ι : Type} (G : NormalGraph ι) (S : List Nat) (Γ : List (Ty ι))
    (ρ : Env) (n : Nat) (W : WorldT n) : Prop :=
  (∀ x, Scoped 0 (ρ x)) ∧
  ∀ x T, Γ[x]? = some T →
    if S.contains x then CallEffects.ScopedArg (meaning G T) n W (ρ x)
    else meaning G T n W (ρ x)

theorem ScopedEnvOk.of_envOk {ι : Type} {G : NormalGraph ι} {S : List Nat} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : EnvOk G Γ ρ n W) :
    ScopedEnvOk G S Γ ρ n W := by
  refine ⟨h.1, fun x T hx => ?_⟩
  split
  · exact Or.inl (h.2 x T hx)
  · exact h.2 x T hx

theorem ScopedEnvOk.to_envOk {ι : Type} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : ScopedEnvOk G [] Γ ρ n W) :
    EnvOk G Γ ρ n W :=
  ⟨h.1, fun x T hx => by simpa using h.2 x T hx⟩

theorem ScopedEnvOk.transfer {ι : Type} {G : NormalGraph ι} {S : List Nat} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : ScopedEnvOk G S Γ ρ n W)
    {j : Nat} (hj : j ≤ n) {U : WorldT j} (hx : WExt (trunc j hj W) U) :
    ScopedEnvOk G S Γ ρ j U := by
  refine ⟨h.1, fun x T hT => ?_⟩
  have h1 := h.2 x T hT
  by_cases hsc : S.contains x = true
  · simp only [hsc, ↓reduceIte] at h1 ⊢
    exact (CallEffects.ScopedArg.adm (meaning_adm G T)).transfer h1 j hj U hx
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact (meaning_adm G T).transfer h1 j hj U hx

def SelfPoly.isBeforeCb (sp : SelfPoly) (l : Nat) : Bool :=
  sp.beforeCb.getD l false

/-- Entry slot indices holding `nonEscaping` callbacks in `sp`. -/
def SelfPoly.scopedEntrySlots (sp : SelfPoly) : List Nat :=
  (sp.cbEntrySlots.filter fun p =>
    sp.pe.callbacks.any fun c =>
      c.nonEscaping && c.effectVar == p.1 &&
      ((if sp.receiverless then c.param else c.param + 1) == p.2 || p.2 ≥ sp.nParams)).map (·.2)

/-- Callback preconditions in `sp` applicable to entry-callback pair `p = (effectVar, entrySlot)`. -/
def SelfPoly.cbPreHolds (sp : SelfPoly) (p : Nat × Nat) (outerEnv : Env)
    (r_c : Val) (args_c : List Val) (h : Heap) : Prop :=
  ∀ c ∈ sp.pe.callbacks, c.effectVar = p.1 →
    ((if sp.receiverless then c.param else c.param + 1) = p.2 ∨ sp.nParams ≤ p.2) →
    cbPreHoldsEnv c outerEnv r_c args_c h

/-- Whether entry slot `j` is an own-step capture slot: `sp.nParams ≤ j < nEntry`
and `j` is not a bounded callback slot in `sp.cbEntrySlots` (bounded callbacks
are invoked through `I_outer`, not leaked by `OwnStep`). -/
def isOwnCaptureSlot (sp : SelfPoly) (nEntry j : Nat) : Bool :=
  sp.nParams ≤ j && j < nEntry && !sp.cbEntrySlots.any (·.2 == j)

/-- Whether type `S` has at least one plain `.arrs` clause (so a diverging
callable `loopFnAt oid` inhabits `meaning G S`). -/
def hasArrsClause {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) : Bool :=
  S.any fun i => G.plain i && (G.clauses i).any fun
    | .arrs _ _ => true
    | _ => false

theorem hasArrsClause_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (S : Ty ι) :
    hasArrsClause (reassign G η) S = hasArrsClause G S := rfl

/-- Whether a node is a scoped inline closure allocation `.makeAt (.graph ... .call false _) ns xs`
with pure-nullish field initializers and callable result type (`hasArrsClause`). -/
def isScopedMake {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Bool :=
  match node.expression with
  | .makeAt (.graph _ _ _ _ _ .call false _) ns xs =>
      ns.length == xs.length && ns.all (· != CallArguments.arraySpineField) &&
      xs.all (fun x => x == .nul || x == .undef) &&
      ProgramCertificates.checkScope c.context.length node.expression &&
      hasArrsClause G c.type
  | _ => false

theorem isScopedMake_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (c : PointClaim ι) (node : Node) :
    isScopedMake (reassign G η) c node = isScopedMake G c node := rfl

/-- Per-node list of CFG slots currently holding scoped (`nonEscaping`)
callbacks or closures capturing them. -/
structure ScopedTable where
  slots : Array (List Nat) := #[]
  deriving DecidableEq, Repr

def ScopedTable.at (st : ScopedTable) (l : Nat) : List Nat :=
  st.slots.getD l []

/-- Top-level goal passed to `SinglePass.run` when verifying a polymorphic HOF
or a unit calling polymorphic HOFs. -/
structure Goal where
  selfPoly : Option SelfPoly := none
  callInsts : List CallInst := []
  closures : ClosureTable := {}
  /-- Per-node scoped-callback slots (`checkNonEscaping`). -/
  scopedSlots : ScopedTable := {}
  /-- Scoped inline closure allocation nodes `(l_mk, polyCodeIdx)`. -/
  scopedMkNodes : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Whether an `EffectSpec` modifies only direct `Priv`-owned regions (keeping
every location outside `Priv` unchanged, so `FrameSpec.outside width holders`
is sound at the call even when `pubSlots` is empty). -/
def specOnlyPrivOwned (owned ownedArr : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, ch) =>
    ch == .keep ||
    match R with
    | .base (.field x fk) | .base (.path x [] fk) =>
        if fk == arraySpineKey then ownedArr.contains x else owned.contains x
    | .base (.fields x) | .base (.pathFields x []) => owned.contains x
    | .base (.spine x []) | .base (.cells x) | .base (.pathCells x []) => ownedArr.contains x
    | _ => false

/-- Map a `SelfPoly` row position `pos` (`0` = receiver, `i + 1` = param `i`) to
an entry slot index (shifting by `- 1` when `receiverless = true`). -/
def selfEntryPos (receiverless : Bool) (pos : Nat) : Option Nat :=
  if receiverless then
    match pos with
    | 0 => none
    | i + 1 => some i
  else some pos

/-- Map a `SelfPoly` row position `pos` to a current CFG slot at node `l` using
`sp.links`. -/
def selfNodeSlot (sp : SelfPoly) (l : Nat) (pos : Nat) : Option Nat :=
  (selfEntryPos sp.receiverless pos).bind (sp.links.at l).slotOf

/-- Whether an `EffectSpec` `S` keeps `.reach p acc` unchanged at entry `h₀`
when `p` is an entry-public parameter (`OldPublic W₀ h₀ (ρ₀ p)`), so every
non-`.keep` entry of `S` is either `.modState` (disjoint from `OldPublic`) or
a `.base r` with `regionDisjointReach r acc`. -/
def specKeepsEntryReach (S : EffectSpec) (p : Nat) (acc : List CallEffects.AccPath) : Bool :=
  CallEffects.AccPath.prefixClosed acc &&
  S.wf &&
  (S.dflt == .keep || S.entries.any fun (R, c) => c == .keep && R == .reach p acc) &&
  S.entries.all fun (R, c) =>
    c == .keep ||
    match R with
    | .modState => true
    | .base r => regionDisjointReach r acc
    | _ => false

/-- Whether every entry-heap-reading region across `sp.pe.bounds` is a `.reach p acc`
on an entry-public parameter `p` (under `mh`) kept by `sp.pe.own` and every
`B ∈ sp.pe.bounds`. Under this condition, induction on `InterleavedAt` keeps
every location in every such entry reach equal to `h₀` (hence `OldPublic W₀ h₀`)
across all own steps and callbacks, even after callbacks clear `publicSlots`. -/
def allBoundsKeptEntryPublic (sp : SelfPoly) (nEntry : Nat) (mh : Option (List Nat)) : Bool :=
  match mh with
  | none => false
  | some m =>
    sp.pe.bounds.all fun B =>
      B.wf && B.entries.all fun (R, _) =>
        regionReadsNoHeap R ||
        match R with
        | .reach p acc =>
          match selfEntryPos sp.receiverless p with
          | some origPos =>
            origPos < nEntry && !m.contains origPos &&
            specKeepsEntryReach sp.pe.own p acc &&
            sp.pe.bounds.all fun B' => specKeepsEntryReach B' p acc
          | none => false
        | _ => false

/-- Whether `(x, acc)` at node `l` is linked to an entry-public parameter `p`
whose `.reach p acc` is kept unchanged across the entire `InterleavedAt`
execution (`allBoundsKeptEntryPublic`). -/
def isKeptPublicReach (sp : SelfPoly) (l nEntry : Nat) (mh : Option (List Nat))
    (x : Nat) (acc : List CallEffects.AccPath) : Bool :=
  allBoundsKeptEntryPublic sp nEntry mh &&
  match mh with
  | none => false
  | some m =>
    (sp.links.at l).links.any fun (s, origPos) =>
      s == x && origPos < nEntry && !m.contains origPos &&
      let p := if sp.receiverless then origPos + 1 else origPos
      specKeepsEntryReach sp.pe.own p acc &&
      sp.pe.bounds.all fun B' => specKeepsEntryReach B' p acc

theorem allBoundsKeptEntryPublic_mono_nEntry {sp : SelfPoly} {n₁ n₂ : Nat} {mh : Option (List Nat)}
    (hle : n₁ ≤ n₂) (h : allBoundsKeptEntryPublic sp n₁ mh = true) :
    allBoundsKeptEntryPublic sp n₂ mh = true := by
  unfold allBoundsKeptEntryPublic at h ⊢
  cases mh with
  | none => cases h
  | some m =>
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    intro B hB
    refine ⟨(h B hB).1, fun e he => ?_⟩
    rcases (h B hB).2 e he with hnh | hr
    · exact .inl hnh
    · right
      cases h1 : e.1 with
      | reach p acc =>
        rw [h1] at hr
        dsimp only at hr ⊢
        cases hse : selfEntryPos sp.receiverless p with
        | none => rw [hse] at hr; cases hr
        | some origPos =>
          rw [hse] at hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
          exact ⟨⟨⟨Nat.lt_of_lt_of_le hr.1.1.1 hle, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
      | _ => rw [h1] at hr; cases hr

theorem isKeptPublicReach_mono_nEntry {sp : SelfPoly} {l n₁ n₂ : Nat} {mh : Option (List Nat)}
    {x : Nat} {acc : List CallEffects.AccPath} (hle : n₁ ≤ n₂)
    (h : isKeptPublicReach sp l n₁ mh x acc = true) :
    isKeptPublicReach sp l n₂ mh x acc = true := by
  simp only [isKeptPublicReach, Bool.and_eq_true] at h ⊢
  refine ⟨allBoundsKeptEntryPublic_mono_nEntry hle h.1, ?_⟩
  cases mh with
  | none => cases h.2
  | some m =>
    obtain ⟨p, hp, hpred⟩ := List.any_eq_true.mp h.2
    refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred ⊢
    exact ⟨⟨⟨hpred.1.1.1, Nat.lt_of_lt_of_le hpred.1.1.2 hle⟩, hpred.1.2⟩, hpred.2⟩

/-- Region-level lift of `isKeptPublicReach` for `checkWithinBound` / `checkOwnEmbed`. -/
def isKeptPublicRegion (sp : SelfPoly) (l nEntry : Nat) (mh : Option (List Nat))
    (R : EffectRegion) : Bool :=
  match R with
  | .reach x acc => isKeptPublicReach sp l nEntry mh x acc
  | _ => false

/-- Entry-public reach regions `(x, acc)` at node `l` kept unchanged across all
steps of `sp` (even after callbacks clear `publicSlots`). -/
def SelfPoly.keptPublicReachesAt (sp : SelfPoly) (conf : LocalConfinement.Table) (l : Nat) :
    List (Nat × List CallEffects.AccPath) :=
  (sp.pe.bounds.flatMap fun B =>
    B.entries.filterMap fun (R, c) =>
      match R, c with
      | .reach p acc, .keep =>
        match selfNodeSlot sp l p with
        | some x =>
          if !(conf.at l).publicSlots.contains x && isKeptPublicReach sp l sp.nParams conf.modHolders x acc then
            some (x, acc)
          else none
        | none => none
      | _, _ => none).eraseDups

theorem SelfPoly.keptPublicReachesAt_sound {sp : SelfPoly} {conf : LocalConfinement.Table}
    {l x : Nat} {acc : List CallEffects.AccPath}
    (h : (x, acc) ∈ sp.keptPublicReachesAt conf l) :
    isKeptPublicReach sp l sp.nParams conf.modHolders x acc = true := by
  unfold SelfPoly.keptPublicReachesAt at h
  have hm := List.mem_eraseDups.mp h
  obtain ⟨B, _, hmB⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨R, c⟩, _, hres⟩ := List.mem_filterMap.mp hmB
  cases R with
  | reach p acc' =>
    cases c with
    | keep =>
      simp only at hres
      cases hsn : selfNodeSlot sp l p with
      | none => rw [hsn] at hres; cases hres
      | some x' =>
        rw [hsn] at hres
        dsimp only at hres
        split at hres
        · rename_i hk
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          exact (Bool.and_eq_true _ _ |>.mp hk).2
        · cases hres
    | _ => simp at hres
  | _ => simp at hres

/-- Frame specifications (`FrameSpec.modSpec`, plus `FrameSpec.outside` when
`resultSpec` modifies only `Priv`-owned regions) contributed by `Goal` at each
bounded-callback node, each polymorphic call node, and each `SelfPoly` `@state`
call node with kept entry-public reaches, combined with
`LocalConfinement.Table.framed` via `FrameSpec.coversUnion` (rule Meet). -/
def Goal.framedAt (g : Goal) (conf : Option LocalConfinement.Table) (l : Nat) :
    List Confinement.FrameSpec :=
  let (owned, ownedArr, fresh, holders) := match conf with
    | some c => ((c.at l).owned, (c.at l).ownedArr, (c.at l).freshFields, (c.at l).holders)
    | none => ([], [], [], [])
  match g.callInsts.find? (·.node == l) with
  | some ci =>
      let base := [Confinement.FrameSpec.modSpec ci.resultSpec ci.pubSlots owned ownedArr fresh []]
      if specOnlyPrivOwned owned ownedArr ci.resultSpec then
        base ++ [Confinement.FrameSpec.outside ci.width holders]
      else base
  | none =>
      match g.selfPoly with
      | none => []
      | some sp =>
          match sp.cbNodes.find? (·.node == l) with
          | some cb => [Confinement.FrameSpec.modSpec cb.boundAtNode cb.pubSlots owned ownedArr fresh []]
          | none =>
              match conf with
              | none => []
              | some c =>
                  let mods := c.modOutsideNodes.filter (·.1 == l)
                  if mods.isEmpty then []
                  else
                    let kr := sp.keptPublicReachesAt c l
                    if kr.isEmpty then []
                    else mods.map fun (_, spMod) =>
                      Confinement.FrameSpec.modSpec spMod (c.at l).publicSlots owned ownedArr fresh (c.directPathsAt l) [] [] kr

def Goal.framed (g : Goal) (conf : Option LocalConfinement.Table) :
    List (Nat × List Confinement.FrameSpec) :=
  let cbLs := match g.selfPoly with
    | none => []
    | some sp => sp.cbNodes.map (·.node)
  let instLs := g.callInsts.map (·.node)
  let modLs := match g.selfPoly, conf with
    | some _, some c => c.modOutsideNodes.map (·.1)
    | _, _ => []
  (cbLs ++ instLs ++ modLs).eraseDups.filterMap fun l =>
    let ss := g.framedAt conf l
    if ss.isEmpty then none else some (l, ss)

/-- Extra checked `EffectSpec` supplied by `Goal` at a polymorphic call node
(used by `LocalConfinement` to keep `OldPublicAt` across calls whose `resultSpec`
modifies only local/confined storage, e.g. `callerTwoCalls`). -/
def Goal.extraCallSpecAt (g : Goal) (l : Nat) : Option CallEffects.EffectSpec :=
  (g.callInsts.find? (·.node == l)).map (·.resultSpec)


end Verification.PolyCalls
