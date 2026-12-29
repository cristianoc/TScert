module

public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstHelpers

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 5: Soundness of `checkCbNode` and `checkOwnStep` -/

section SelfPolySteps
variable {ι : Type} [DecidableEq ι] [Hashable ι]

private theorem inspect_steps_prefix_poly : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → HeapVals h → h.IsPrefix h' := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hst _ _; cases hst; exact List.prefix_refl _
  | succ k ih =>
    intro h h' t t' hst hp hh
    cases hst with
    | next hs hrest =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
      exact hpref.trans (ih hrest hp' (step_heapVals hs hh))

private theorem steps_writeAt_inv {k : Nat} {h h' : Heap} {f : PropKey} {a b v : Val}
    (ha : isVal a = true) (hb : isVal b = true) (hv : isVal v = true)
    (hsteps : Steps k h (.writeAt f a b) h' v) :
    ∃ fs c oid loc, a = .objAt fs c oid ∧ fs.lookup f = some loc ∧ loc < h.length ∧
      h' = h.set loc b ∧ v = .nul := by
  cases hsteps with
  | refl => simp [isVal] at hv
  | next hst hrest =>
    cases hst with
    | writeC1 h1 => exact False.elim (value_no_step ha h1)
    | writeC2 _ h2 => exact False.elim (value_no_step hb h2)
    | writeField _ hlk hlt =>
      cases hrest with
      | refl => exact ⟨_, _, _, _, rfl, hlk, hlt, rfl, rfl⟩
      | next hs2 _ => exact False.elim (value_no_step (v := .nul) rfl hs2)

private theorem invoke_first_step {k : Nat} {h h' : Heap} {fnV rV v : Val} {argsV : List Val} {res : Tm}
    (hv : isVal v = true)
    (hinv : CallArguments.Invoke ⟨fnV, rV, argsV⟩ res)
    (hsteps : Steps k h (.invoke fnV rV argsV) h' v) :
    ∃ k', k = k' + 1 ∧ Steps k' h res h' v := by
  cases hsteps with
  | refl => simp [isVal] at hv
  | next hst hrest =>
    have hstep_inv := CallArguments.Invoke.step hinv h
    obtain ⟨rfl, rfl⟩ := Step_det hst hstep_inv
    exact ⟨_, rfl, hrest⟩

private theorem refsOk_lt_of_heapOk {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    ∀ {l r}, roleAt W l = some r → l < h.length := by
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  intro l r hr
  rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1

private theorem refsOk_field_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {k : PropKey} {l : Nat}
    (hok : HeapOk n W h) (hrf : RefsOk W v) (hlk : (fieldsOf v).lookup k = some l) : l < h.length := by
  cases v with
  | objAt fs c oid =>
    simp only [fieldsOf] at hlk
    have hmem := lookup_mem_pair hlk
    have hmem_obj : Ref.slot k l ∈ objRefs fs oid := by
      simp only [objRefs, List.mem_cons]
      exact .inr (List.mem_map.mpr ⟨(k, l), hmem, rfl⟩)
    have hsr : RefOk W (.slot k l) := hrf (.slot k l) (by
      cases c <;> simp only [refs, List.mem_append] <;> first | exact hmem_obj | exact .inl hmem_obj)
    simp only [RefOk] at hsr
    cases hr : roleAt W l with
    | none => rw [hr] at hsr; exact hsr.elim
    | some r => exact refsOk_lt_of_heapOk hok hr
  | _ => simp [fieldsOf] at hlk

private theorem refsOk_spine_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {sp : Nat}
    (hok : HeapOk n W h) (hrf : RefsOk W v)
    (hsp : (fieldsOf v).lookup arraySpineKey = some sp ∨ HeapKnowledge.descriptorSpine v = some sp) :
    sp < h.length := by
  rcases hsp with h1 | h2
  · exact refsOk_field_lt hok hrf h1
  · cases v with
    | objAt fs c oid =>
      cases c with
      | view sp' fmt len =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at h2; subst h2
        have hsr := hrf (.view sp' fmt len (fs.lookup arraySpineKey).isNone) (by simp [refs])
        obtain ⟨_, _, _, hrl⟩ := hsr
        exact refsOk_lt_of_heapOk hok hrl
      | _ => simp [HeapKnowledge.descriptorSpine] at h2
    | _ => simp [HeapKnowledge.descriptorSpine] at h2

private theorem heapOk_get_refsOk {n : Nat} {W : WorldT n} {h : Heap} {l : Nat} {u : Val}
    (hok : HeapOk n W h) (hget : h[l]? = some u) : RefsOk W u := by
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  obtain ⟨u', hu', hsh⟩ := hok.2 l (roles W)[l] (List.getElem?_eq_getElem (by omega))
  rw [hget] at hu'; cases hu'
  exact hsh.2

private theorem noPriv_field_not_priv {Priv : Nat → Prop} {u : Val} {k : PropKey} {l : Nat}
    (hnp : Confinement.NoPriv Priv u) (hlk : (fieldsOf u).lookup k = some l) : ¬ Priv l :=
  hnp l ⟨u, Reach.CodeReach.refl u, .key k, hlk⟩

private theorem noPriv_spine_not_priv {Priv : Nat → Prop} {u : Val} {sp : Nat}
    (hnp : Confinement.NoPriv Priv u)
    (hsp : (fieldsOf u).lookup arraySpineKey = some sp ∨ HeapKnowledge.descriptorSpine u = some sp) :
    ¬ Priv sp := by
  rcases hsp with h1 | h2
  · exact noPriv_field_not_priv hnp h1
  · exact hnp sp ⟨u, Reach.CodeReach.refl u, .view, h2⟩

private theorem spineCells_eq_and_props {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {Priv : Nat → Prop} {u : Val}
    (hok : HeapOk n W h₁) (hcl : Confinement.ClosedOut h₁ Priv)
    (hagree : ∀ l, l < h₁.length → ¬ Priv l → h₂[l]? = h₁[l]?)
    (hrf : RefsOk W u) (hnp : Confinement.NoPriv Priv u) :
    Footprints.spineCells h₂ u = Footprints.spineCells h₁ u ∧
    ∀ c, some c ∈ Footprints.spineCells h₁ u → c < h₁.length ∧ ¬ Priv c := by
  have hent : ∀ o : Option Nat,
      (∀ sp, o = some sp → sp < h₁.length ∧ ¬ Priv sp) →
      Footprints.entriesAt h₂ o = Footprints.entriesAt h₁ o ∧
      ∀ c, some c ∈ Footprints.entriesAt h₁ o → c < h₁.length ∧ ¬ Priv c := by
    intro o ho
    cases o with
    | none => exact ⟨rfl, fun _ h => by simp [Footprints.entriesAt] at h⟩
    | some sp =>
      obtain ⟨hlt, hnp_sp⟩ := ho sp rfl
      have hsp_eq := hagree sp hlt hnp_sp
      refine ⟨by simp [Footprints.entriesAt, hsp_eq], fun c hc => ?_⟩
      simp only [Footprints.entriesAt] at hc
      cases hget : h₁[sp]? with
      | none => rw [hget] at hc; cases hc
      | some w =>
        rw [hget] at hc; simp only [Option.bind_some] at hc
        have hrf_w := heapOk_get_refsOk hok hget
        have hnp_w := hcl sp hlt hnp_sp w hget
        cases hse : spineEntries w with
        | none => rw [hse] at hc; cases hc
        | some ls =>
          rw [hse, Option.getD_some] at hc
          obtain ⟨idx, hidx, hls_eq⟩ := List.mem_iff_getElem.mp hc
          have hnp_c : ¬ Priv c := hnp_w c ⟨w, Reach.CodeReach.refl w, .cell idx, by
            simp [Reach.next, hse, List.getElem?_eq_getElem hidx, hls_eq]⟩
          cases w with
          | arr ls' =>
            simp only [spineEntries, Option.some.injEq] at hse; subst hse
            have hsr := hrf_w (.elem c) (by simp [refs, spineRefs, hc])
            obtain ⟨_, hrl⟩ := hsr
            exact ⟨refsOk_lt_of_heapOk hok hrl, hnp_c⟩
          | viewSpine _ _ ls' =>
            simp only [spineEntries, Option.some.injEq] at hse; subst hse
            obtain ⟨c0, hc0, heq⟩ := List.mem_map.mp hc
            cases heq
            have hsr := hrf_w (.elem c) (by simp [refs, hc0])
            obtain ⟨_, hrl⟩ := hsr
            exact ⟨refsOk_lt_of_heapOk hok hrl, hnp_c⟩
          | _ => simp [spineEntries] at hse
  unfold Footprints.spineCells
  have h1 := hent ((fieldsOf u).lookup arraySpineKey) (fun sp hsp =>
    ⟨refsOk_field_lt hok hrf hsp, noPriv_field_not_priv hnp hsp⟩)
  have h2 := hent (HeapKnowledge.descriptorSpine u) (fun sp hsp =>
    ⟨refsOk_spine_lt hok hrf (.inr hsp), noPriv_spine_not_priv hnp (.inr hsp)⟩)
  refine ⟨by rw [h1.1, h2.1], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc1 | hc2
  · exact h1.2 c hc1
  · exact h2.2 c hc2

private theorem list_filterMap_congr {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_any_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem reachMem_eq_of_noPriv_agree {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {Priv : Nat → Prop}
    {acc : List CallEffects.AccPath} {ρ : Env} {x : Nat}
    (hok : HeapOk n W h₁) (hcl : Confinement.ClosedOut h₁ Priv)
    (hagree : ∀ l, l < h₁.length → ¬ Priv l → h₂[l]? = h₁[l]?)
    (hrf : RefsOk W (ρ x)) (hnp : Confinement.NoPriv Priv (ρ x)) :
    ∀ l, CallEffects.reachMem acc ρ h₂ x l = CallEffects.reachMem acc ρ h₁ x l := by
  have hstep : ∀ (step : String) (u : Val), RefsOk W u → Confinement.NoPriv Priv u →
      CallEffects.stepVal h₂ step u = CallEffects.stepVal h₁ step u ∧
      ∀ w ∈ CallEffects.stepVal h₁ step u, RefsOk W w ∧ Confinement.NoPriv Priv w := by
    intro step u hrfu hnpu
    unfold CallEffects.stepVal
    split
    · obtain ⟨hsc_eq, hsc_pr⟩ := spineCells_eq_and_props hok hcl hagree hrfu hnpu
      rw [hsc_eq]
      constructor
      · apply list_filterMap_congr
        intro o ho
        cases o with
        | none => rfl
        | some c =>
          obtain ⟨hlt, hnpc⟩ := hsc_pr c ho
          simp only [Option.bind_some, hagree c hlt hnpc]
      · intro w hw
        obtain ⟨o, ho, hget⟩ := List.mem_filterMap.mp hw
        cases o with
        | none => cases hget
        | some c =>
          obtain ⟨hltc, hnpc⟩ := hsc_pr c ho
          simp only [Option.bind_some] at hget
          exact ⟨heapOk_get_refsOk hok hget, hcl c hltc hnpc w hget⟩
    · cases hlk : (fieldsOf u).lookup (.str step) with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some loc =>
        have hlt := refsOk_field_lt hok hrfu hlk
        have hnp_l := noPriv_field_not_priv hnpu hlk
        dsimp only
        rw [hagree loc hlt hnp_l]
        cases hget : h₁[loc]? with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some w =>
          refine ⟨rfl, fun w' hw' => ?_⟩
          simp only [List.mem_singleton] at hw'; subst hw'
          exact ⟨heapOk_get_refsOk hok hget, hcl loc hlt hnp_l w' hget⟩
  have hreach : ∀ (p : List String) (us : List Val),
      (∀ u ∈ us, RefsOk W u ∧ Confinement.NoPriv Priv u) →
      p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₂ step)) us =
        p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) us ∧
      ∀ u ∈ p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) us,
        RefsOk W u ∧ Confinement.NoPriv Priv u := by
    intro p
    induction p with
    | nil => intro us hus; exact ⟨rfl, hus⟩
    | cons step rest ih =>
      intro us hus
      simp only [List.foldl_cons]
      have hfm : us.flatMap (CallEffects.stepVal h₂ step) = us.flatMap (CallEffects.stepVal h₁ step) :=
        list_flatMap_congr fun u hu => (hstep step u (hus u hu).1 (hus u hu).2).1
      rw [hfm]
      exact ih _ fun w hw => by
        obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
        exact (hstep step u (hus u hu).1 (hus u hu).2).2 w hwu
  intro l
  unfold CallEffects.reachMem
  apply list_any_congr
  intro e _
  obtain ⟨hrv_eq, hrv_pr⟩ := hreach e.path [ρ x] (by simp [hrf, hnp])
  change ((e.path.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₂ step)) [ρ x]).any _) =
         ((e.path.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) [ρ x]).any _)
  rw [hrv_eq]
  apply list_any_congr
  intro u hu
  have hsc := (spineCells_eq_and_props hok hcl hagree (hrv_pr u hu).1 (hrv_pr u hu).2).1
  simp only [CallEffects.accEntryLocs, hsc]

private theorem readPath_eq_of_prefix {n : Nat} {W : WorldT n} {h₁ h₂ : Heap}
    (hok : HeapOk n W h₁) (hpref : h₁.IsPrefix h₂) :
    ∀ (p : List String) (v : Val), RefsOk W v →
      HeapKnowledge.readPath h₂ v p = HeapKnowledge.readPath h₁ v p ∧
      ∀ u, HeapKnowledge.readPath h₁ v p = some u → RefsOk W u := by
  intro p
  induction p with
  | nil => intro v hv; exact ⟨rfl, fun u hu => by cases hu; exact hv⟩
  | cons k rest ih =>
    intro v hv
    cases v with
    | objAt fs c oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str k) with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some loc =>
        have hlt := refsOk_field_lt hok hv (show (fieldsOf (.objAt fs c oid)).lookup (.str k) = some loc from hlk)
        have heq : h₂[loc]? = h₁[loc]? := by
          obtain ⟨ts, rfl⟩ := hpref
          rw [List.getElem?_append_left hlt]
        dsimp only
        rw [heq]
        cases hget : h₁[loc]? with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some w => exact ih w (heapOk_get_refsOk hok hget)
    | _ => simp [HeapKnowledge.readPath]

private theorem regionMem_eq_of_prefix {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {ρ : Env} {modLoc : CallEffects.WorldPreds}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ) (hpref : h₁.IsPrefix h₂) (R : EffectRegion)
    (hnoAF : R ≠ .base .allFields)
    {l : Nat} (hlt : l < h₁.length) :
    R.mem modLoc ρ h₂ l = R.mem modLoc ρ h₁ l := by
  have hagree : ∀ m, m < h₁.length → ¬ False → h₂[m]? = h₁[m]? := fun m hm _ => by
    obtain ⟨ts, rfl⟩ := hpref; rw [List.getElem?_append_left hm]
  have hcl : Confinement.ClosedOut h₁ (fun _ => False) := Confinement.ClosedOut.empty h₁
  have hnp : ∀ u, Confinement.NoPriv (fun _ => False) u := fun _ _ _ => id
  cases R with
  | modState | fields => rfl
  | reach x acc => exact reachMem_eq_of_noPriv_agree hok hcl hagree (hρ x) (hnp (ρ x)) l
  | base r =>
    cases r with
    | field x k | fields x => rfl
    | cls _ => simp only [EffectRegion.mem, Region.mem, hagree l hlt id]
    | allFields => exact absurd rfl hnoAF
    | all => simp only [EffectRegion.mem, Region.mem, hlt, Nat.lt_of_lt_of_le hlt hpref.length_le, decide_true]
    | cells x =>
      simp only [EffectRegion.mem, Region.mem,
        (spineCells_eq_and_props hok hcl hagree (hρ x) (hnp (ρ x))).1]
    | viewBuffer x p =>
      simp only [EffectRegion.mem, Region.mem]
      obtain ⟨hrp_eq, hrp_ok⟩ := readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)
      rw [hrp_eq]
      cases hget : HeapKnowledge.readPath h₁ (ρ x) p with
      | none => rfl
      | some u =>
        have hvbo : HeapKnowledge.viewBufferOf h₂ u = HeapKnowledge.viewBufferOf h₁ u := by
          unfold HeapKnowledge.viewBufferOf
          cases hds : HeapKnowledge.descriptorSpine u with
          | none => rfl
          | some s =>
            have hs_lt := refsOk_spine_lt hok (hrp_ok u hget) (.inr hds)
            simp only [hagree s hs_lt id]
        simp only [Option.bind_some, hvbo]
        cases HeapKnowledge.viewBufferOf h₁ u with
        | none => rfl
        | some _ => rw [hagree l hlt id]
    | path x p k =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | pathFields x p =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | spine x p =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | pathCells x p =>
      simp only [EffectRegion.mem, Region.mem]
      obtain ⟨hrp_eq, hrp_ok⟩ := readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)
      rw [hrp_eq]
      cases hget : HeapKnowledge.readPath h₁ (ρ x) p with
      | none => rfl
      | some u =>
        simp only [(spineCells_eq_and_props hok hcl hagree (hrp_ok u hget) (hnp u)).1]
    | elemSpines x p =>
      simp only [EffectRegion.mem, Region.mem]
      obtain ⟨hrp_eq, hrp_ok⟩ := readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)
      rw [hrp_eq]
      cases hget : HeapKnowledge.readPath h₁ (ρ x) p with
      | none => rfl
      | some u =>
        dsimp only
        obtain ⟨hsc_eq, hsc_pr⟩ := spineCells_eq_and_props hok hcl hagree (hrp_ok u hget) (hnp u)
        rw [hsc_eq]
        apply list_any_congr
        intro o ho
        cases o with
        | none => rfl
        | some c =>
          obtain ⟨hltc, _⟩ := hsc_pr c ho
          simp only [hagree c hltc id]

theorem boundsSame_of_prefix {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {h₀ : Heap} {s : IndexedHeap} {h' : Heap}
    (hpref : s.h.IsPrefix h')
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (hnoAF : sp.pe.bounds.all (fun B_j => B_j.entries.all fun (R, _) => R != .base .allFields) = true)
    (hsame : ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h) :
    ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h' := by
  have hρ_self : RootsOk s.W (Target.selfCallEnv sp.receiverless L d) := by
    intro i
    have h0 : RefsOk W₀ (Target.selfCallEnv sp.receiverless L d i) := by
      unfold Target.selfCallEnv
      split
      · cases i with
        | zero => intro r hr; simp [refs] at hr
        | succ j => exact hρ₀ j
      · exact hρ₀ i
    exact RefsOk_mono hwext (RefsOk_trunc hle_n h0)
  intro B hB
  have hB_noAF := List.all_eq_true.mp hnoAF B hB
  have hsB := hsame B hB
  refine ⟨Nat.le_trans hsB.1 hpref.length_le, fun loc hlt => ?_⟩
  rw [← hsB.2 loc hlt]
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov]; congr 1
  apply List.filter_congr
  intro ⟨R, c⟩ hmem
  have hR_ne : R ≠ .base .allFields := by
    have := List.all_eq_true.mp hB_noAF (R, c) hmem
    simpa [bne_iff_ne] using this
  exact regionMem_eq_of_prefix s.ok hρ_self hpref R hR_ne (Nat.lt_of_lt_of_le hlt hsB.1)

private theorem boundsSame_of_noPriv_agree {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {l : Nat} {h₀ : Heap} {s : IndexedHeap} {h' : Heap} {ρ : Env} {Priv : Nat → Prop}
    (hwl : widthFn l = width)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀.length s.h Priv)
    {owned : Nat → Prop}
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hρ : RootsOk s.W ρ) (hm₀ : h₀.length ≤ s.h.length)
    (hlen : s.h.length ≤ h'.length)
    (hagree : ∀ loc, loc < s.h.length → ¬ Priv loc → h'[loc]? = s.h[loc]?)
    (hsame : ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hchk : sp.pe.bounds.all (fun B_j =>
      PolyCalls.specReadsNoHeap B_j ||
      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt =>
        B_jAt.entries.all fun (R, _) =>
          PolyCalls.regionReadsNoHeap R ||
          match R with
          | .reach z _ => z < width && !(conf.at l).holders.contains z
          | _ => false) = true) :
    ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h' := by
  intro B hB
  have hsB := hsame B hB
  have h1 := List.all_eq_true.mp hchk B hB
  simp only [Bool.or_eq_true] at h1
  rcases h1 with hnh | hmap
  · exact PolyCalls.effectSpec_same_of_noHeap hnh _ _ (Nat.le_trans hm₀ hlen)
  · cases hmB : PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B with
    | none => rw [hmB] at hmap; cases hmap
    | some B_at =>
      rw [hmB] at hmap
      have hall := List.all_eq_true.mp hmap
      refine ⟨Nat.le_trans hsB.1 hlen, fun loc hlt => ?_⟩
      rw [← hsB.2 loc hlt]
      rw [← PolyCalls.mapEffectSpec_bnd hmB (fun _ _ hs => selfNodeSlot_env hln hs),
          ← PolyCalls.mapEffectSpec_bnd hmB (fun _ _ hs => selfNodeSlot_env hln hs)]
      unfold EffectSpec.bnd; congr 1
      simp only [EffectSpec.cov]; congr 1
      apply List.filter_congr
      intro ⟨R, c⟩ hmem
      have hR := hall (R, c) hmem
      simp only [Bool.or_eq_true] at hR
      rcases hR with hnhR | hreach
      · exact PolyCalls.regionMem_of_noHeap hnhR (CallEffects.WorldPreds.ofWorld W₀) ρ s.h h' loc
      · cases R with
        | reach z acc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hreach
          have hnp_z : Confinement.NoPriv Priv (ρ z) :=
            hcf.2.2.2.2.2.1 z (by rw [hwl]; exact hreach.1) (fun hmem_h => by
              rw [List.contains_iff_mem.mpr hmem_h] at hreach; cases hreach.2)
          exact reachMem_eq_of_noPriv_agree s.ok hcf.2.1 hagree (hρ z) hnp_z loc
        | _ => cases hreach

omit [DecidableEq ι] [Hashable ι] in
/-- Shared `OwnStep` builder whenever `s.h → h'` keeps every `< s.h.length`
location outside `Priv` (covers pure, `ownedArr`, `owned` field write, and
`confinedCallNormal`). -/
theorem ownStep_of_keep_outside_priv {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {inputs : List (Ty ι)} {sp : PolyCalls.SelfPoly} {h₀ : Heap} {s : IndexedHeap} {h' : Heap}
    {Priv owned : Nat → Prop}
    (hbd : ∀ loc, Priv loc → h₀.length ≤ loc ∧ loc < s.h.length)
    (hpriv_sub : ∀ loc, Priv loc → owned loc)
    (hlen : s.h.length ≤ h'.length)
    (hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → h'[loc]? = s.h[loc]?) :
    sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀
      owned (fun loc => owned loc ∨ (s.h.length ≤ loc ∧ loc < h'.length)) s.h h'
      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
  refine ⟨heapOk_scoped s.ok, hlen, ?_, ?_, fun _ => .inl, fun _ h => h, fun _ _ _ hge hlt => .inr ⟨hge, hlt⟩, ?_⟩
  · intro loc v hlt hv
    have hnp : ¬ Priv loc := fun hp => Nat.not_lt.mpr (hbd loc hp).1 hlt
    have hlt1 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv).1
    rw [← hkeep loc hlt1 hnp] at hv
    exact ⟨v, hv, Change.Holds.refl _ _ _⟩
  · intro loc hlt1 _ _ _ hno
    exact hkeep loc hlt1 (fun hp => hno (hpriv_sub loc hp))
  · intro PrivE Extra _ _ _ _ hcl1 loc hlt2 hnot v hget
    by_cases hlt1 : loc < s.h.length
    · have hnp : ¬ Priv loc := fun hp => hnot (.inr (.inl (.inl (hpriv_sub loc hp))))
      rw [hkeep loc hlt1 hnp] at hget
      have hnp1 := hcl1 loc hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) v hget
      intro x hx m hdm hm
      rcases hm with h1 | (h2 | ⟨hge1, _⟩) | h3
      · exact hnp1 x hx m hdm (.inl h1)
      · exact hnp1 x hx m hdm (.inr (.inl h2))
      · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok loc hlt1 v hget x hx m hdm)
      · exact hnp1 x hx m hdm (.inr (.inr h3))
    · exact False.elim (hnot (.inr (.inl (.inr ⟨Nat.le_of_not_lt hlt1, hlt2⟩))))

omit [Hashable ι] in
/-- `invokeNoLeak` + `checkScope` yields `NoPrivRef (PrivE ∨ owned ∨ Extra)` on
the instantiated call term. -/
private theorem invokeNoLeak_noPrivRef_scoped {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀}
    {L : List Tm} {d : Tm} {inputs : List (Ty ι)} {sp : PolyCalls.SelfPoly}
    {S : List Nat} {l : Nat} {c : PointClaim ι} {h₀ : Heap} {s : IndexedHeap} {ρ : Env} {t : Tm}
    {PrivE Extra : Nat → Prop}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context (ScopedCallbacks.maskScoped S ρ) s.n s.W)
    (hnm : ScopedCallbacks.tmMentionsAny S 0 t = false)
    {owned : Nat → Prop}
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hown_ge : ∀ loc, owned loc → h₀.length ≤ loc)
    (hext_ge : ∀ loc, Extra loc → h₀.length ≤ loc)
    (hnl : ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf L d j))
    (hscope : ProgramCertificates.checkScope c.context.length t = true)
    (hinl : PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length t = true) :
    CallEffects.NoPrivRef (fun m => PrivE m ∨ owned m ∨ Extra m) (instantiate 0 ρ t) := by
  have hop : ∀ a : Tm, ProgramCertificates.checkScope c.context.length a = true →
      ScopedCallbacks.tmMentionsAny S 0 a = false →
      (match a with
       | .var sv => PolyCalls.isInertTy G (c.context.getD sv []) ||
           (sp.links.at l).links.any fun (s', origPos) => s' == sv && PolyCalls.isOwnCaptureSlot sp inputs.length origPos
       | .undef | .nul | .tru | .fls | .num _ | .str _ => true
       | _ => false) = true →
      CallEffects.NoPrivRef (fun m => PrivE m ∨ owned m ∨ Extra m) (instantiate 0 ρ a) := by
    intro a hsc ha_nm ha
    cases a with
    | var sv =>
      have hlt : sv < c.context.length := by simpa [ProgramCertificates.checkScope] using hsc
      have hns : S.contains sv = false := by simpa [ScopedCallbacks.tmMentionsAny] using ha_nm
      simp only [Bool.or_eq_true] at ha
      rcases ha with hinert | hany
      · have hty := he.2 sv _ (List.getElem?_eq_getElem hlt)
        rw [ScopedCallbacks.maskScoped_not_mem hns] at hty
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hinert
        simpa [instantiate] using PolyCalls.isInertTy_noPrivRef hinert hty (fun m => PrivE m ∨ owned m ∨ Extra m)
      · obtain ⟨⟨s', origPos⟩, hmem, hpred⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨rfl, hop_own⟩ := hpred
        have heq := hln.1 s' origPos hmem
        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, heq]
        exact noPrivRef_union (hnl origPos hop_own)
          (refsOk_noPrivRef_ge hok₀ (hρ₀ origPos) (fun m hm => hm.elim (hown_ge m) (hext_ge m)))
    | undef | nul | tru | fls | num _ | str _ =>
      intro x hx _ _ _
      simp only [instantiate, CallEffects.tmVals] at hx
      cases hx
    | _ => simp at ha
  have hcheckScopes : ∀ {w : Nat} {ts : List Tm}, ProgramCertificates.checkScopes w ts = true →
      ∀ t ∈ ts, ProgramCertificates.checkScope w t = true := by
    intro w ts
    induction ts with
    | nil => intro _ _ ht; cases ht
    | cons a rest ih =>
      intro h t ht
      simp only [ProgramCertificates.checkScopes, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | hm
      · exact h.1
      · exact ih h.2 t hm
  have hnmList : ∀ {ts : List Tm}, ScopedCallbacks.tmMentionsAnyList S 0 ts = false →
      ∀ t ∈ ts, ScopedCallbacks.tmMentionsAny S 0 t = false := by
    intro ts; induction ts with
    | nil => intro _ _ ht; cases ht
    | cons a rest ih =>
      intro h t ht
      simp only [ScopedCallbacks.tmMentionsAnyList, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp ht with rfl | hm
      · exact h.1
      · exact ih h.2 t hm
  cases t with
  | invoke fn recv args =>
    simp only [ProgramCertificates.checkScope, Bool.and_eq_true] at hscope
    simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hnm
    simp only [PolyCalls.invokeNoLeak, Bool.and_eq_true, List.all_eq_true] at hinl
    obtain ⟨⟨hfn, hrecv⟩, hargs⟩ := hinl
    intro x hx m hdm hm
    simp only [instantiate, instantiateArgs_eq_map, CallEffects.tmVals, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact hop fn hscope.1.1 hnm.1.1 hfn x h1 m hdm hm
    · exact hop recv hscope.1.2 hnm.1.2 hrecv x h2 m hdm hm
    · obtain ⟨a, ha, hxa⟩ := mem_of_mem_tmValsArgs h3
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      exact hop a0 (hcheckScopes hscope.2 a0 ha0) (hnmList hnm.2 a0 ha0) (hargs a0 ha0) x hxa m hdm hm
  | _ => simp [PolyCalls.invokeNoLeak] at hinl

omit [Hashable ι] in
/-- **Soundness of `checkCbNode` (Rule Bound + Rule Anch + Rule Callback-Pre)**:
a bounded-callback call node is safe on the real environment `ρ` and on normal return
establishes `cb.boundAtNode` at `isConfined W₀`, advances `InterleavedAt` via `.cbStep`,
and preserves `B.Same` for all `B ∈ sp.pe.bounds`. -/
theorem checkCbNode_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {S : List Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {cb : PolyCalls.CbCallNode}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : IndexedHeap} {Priv : Nat → Prop}
    {sctx : SelfPolyCtx G W₀ ε.heap inputs L d sp}
    (hchk : PolyCalls.checkCbNode G images codes sums inputs sp conf node c stepK deriv cb = true)
    (hcb_find : sp.cbNodes.find? (·.node == cb.node) = some cb)
    (hpre_chk : ScopedCallbacks.callbackPreCheckOk sp S cb.node c node stepK = true)
    (hcb_ns : ∀ fnSlot recv argTms, node.expression = .invoke (.var fnSlot) recv argTms →
      ScopedCallbacks.tmMentionsAny S 0 recv = false ∧ ScopedCallbacks.tmMentionsAnyList S 0 argTms = false)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context (ScopedCallbacks.maskScoped S ρ) s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε (ScopedCallbacks.maskScoped S ρ) s.h)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn cb.node ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf cb.node ρ W₀ ε.heap s.h)
    (hst : SelfPolyState sctx cb.node ρ s.h Priv) :
    cb.boundAtNode.wf = true ∧
    cb.pubSlots.all (conf.at cb.node).publicSlots.contains = true ∧
    ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
      LocalConfinement.isConfArrElemWrite c.context.length (conf.at cb.node) node.expression ||
      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at cb.node)) = false ∧
    SafePostExcV (excOf G)
      (fun k' U' u => ∀ drv, deriv = some drv → meaning G (ProgramCertificates.claim drv).type k' U' u)
      (fun _ _ h' _ =>
        cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ s.h h' ∧
        CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
          (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
          hst.owned h' ∧
        ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h')
      (fun _ _ _ _ => True)
      s.n s.W s.h (instantiate 0 ρ node.expression) := by
  let ρm := ScopedCallbacks.maskScoped S ρ
  cases hder : deriv with
  | none => rw [hder] at hchk; cases hchk
  | some drv =>
    rw [hder] at hchk
    unfold PolyCalls.checkCbNode at hchk
    cases hexpr : node.expression with
    | invoke fn recv argTms =>
      cases fn with
      | var fnSlot =>
        obtain ⟨hrecv_ns, hargs_ns⟩ := hcb_ns fnSlot recv argTms hexpr
        rw [hexpr] at hchk href
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hrecv_u⟩, hnotConfCall⟩, hsc⟩, hrv⟩, harv⟩, hpub⟩, htm_eq⟩, hint_ref⟩, htr⟩, hrest⟩ := hchk
        have hnot_flag : ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
            LocalConfinement.isConfArrElemWrite c.context.length (conf.at cb.node) node.expression ||
            LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at cb.node)) = false := by
          rw [hder, hexpr]
          unfold LocalConfinement.isConfArrElemWrite
          simp [Purity.inspectTerm, isVal, hnotConfCall]
        cases hfind : sp.cbEntrySlots.find? (·.1 == cb.cbVar) with
        | none => rw [hfind] at hrest; cases hrest
        | some p_es =>
          cases hB : sp.pe.bounds[cb.cbVar]? with
          | none => rw [hfind, hB] at hrest; cases hrest
          | some B_entry =>
            rw [hfind, hB] at hrest
            obtain ⟨var0, entrySlot⟩ := p_es
            have hvar0 : var0 = cb.cbVar := by simpa using List.find?_some hfind
            subst hvar0
            have hes_mem : (cb.cbVar, entrySlot) ∈ sp.cbEntrySlots := List.mem_of_find?_eq_some hfind
            have hcbVar_lt : cb.cbVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB).1
            simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hrest
            obtain ⟨⟨⟨⟨hlink, hmapB⟩, hwfB⟩, harrs⟩, hpres⟩ := hrest
            cases ha1 : PolyCalls.extractCbArrowUnique G (inputs.getD entrySlot []) with
            | none => rw [ha1] at harrs; cases harrs
            | some a1 =>
              cases ha2 : PolyCalls.extractCbArrowUnique G (c.context.getD cb.cbSlot []) with
              | none => rw [ha1, ha2] at harrs; cases harrs
              | some a2 =>
                rw [ha1, ha2] at harrs
                simp only [Bool.and_eq_true, beq_iff_eq] at harrs
                obtain ⟨ha_eq, hds⟩ := harrs
                subst ha_eq
                have heR : EnvOk G (claim drv).context ρm s.n s.W :=
                  PromiseCalls.envOk_intRefines hint_ref he hkS.2.2.2.2.2
                have hlen_ctx : (claim drv).context.length = c.context.length := by
                  simp only [PromiseCalls.intRefines, Bool.and_eq_true, beq_iff_eq] at hint_ref
                  exact hint_ref.1
                have hrecv_m : instantiate 0 ρm recv = instantiate 0 ρ recv :=
                  instantiate_maskScoped_of_not_mentions hrecv_ns
                have hargs_m : argTms.map (instantiate 0 ρm) = argTms.map (instantiate 0 ρ) := by
                  have hgen : ∀ ts : List Tm, ScopedCallbacks.tmMentionsAnyList S 0 ts = false →
                      ts.map (instantiate 0 ρm) = ts.map (instantiate 0 ρ) := by
                    intro ts; induction ts with
                    | nil => intro _; rfl
                    | cons x xs ih =>
                      intro h; simp only [ScopedCallbacks.tmMentionsAnyList, Bool.or_eq_false_iff] at h
                      simp only [List.map_cons, ih h.2, List.cons.injEq, and_true]
                      exact instantiate_maskScoped_of_not_mentions h.1
                  exact hgen argTms hargs_ns
                rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
                cases sn with
                | zero => omega
                | succ n' =>
                dsimp only at hle_n hwext hm₀ hroles hcf hold hst hρ href heR hkS
                have href_m : RefsOk sW (instantiate 0 ρm (claim drv).term) := by
                  rw [htm_eq]
                  simp only [instantiate, instantiateArgs_eq_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
                    hrecv_m, hargs_m]
                  simp only [instantiate, instantiateArgs_eq_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at href
                  intro loc hloc
                  simp only [refs, refsArgs_eq, List.mem_append] at hloc
                  rcases hloc with (h1 | h2) | h3
                  · exact ScopedCallbacks.rootsOk_maskScoped hρ cb.cbSlot loc h1
                  · exact href loc (by simp [refs, h2])
                  · exact href loc (by simp [refs, refsArgs_eq, h3])
                obtain ⟨hne_u_m, hne_n_m, _, _, hr_v, hr_ty, hr_r, ha_v, ha_r, ha_ty, hres_sub⟩ :=
                  cbDerivSig_sound htm_eq (by rw [hlen_ctx]; exact hsc) hrv harv
                    (Bool.or_eq_true_iff.mp htr) hds hcodes hsums heR sadm sok href_m
                rw [hrecv_m] at hr_v hr_ty hr_r
                rw [hargs_m] at ha_v ha_r ha_ty
                have hne_u : ρ cb.cbSlot ≠ .undef := by
                  unfold ρm ScopedCallbacks.maskScoped at hne_u_m
                  split at hne_u_m
                  · exact ScopedCallbacks.maskVal_ne_undef_iff.mp hne_u_m
                  · exact hne_u_m
                have hne_n : ρ cb.cbSlot ≠ .nul := by
                  unfold ρm ScopedCallbacks.maskScoped at hne_n_m
                  split at hne_n_m
                  · exact ScopedCallbacks.maskVal_ne_nul_iff.mp hne_n_m
                  · exact hne_n_m
                have hcb_eq : ρ cb.cbSlot = envOf L d entrySlot := hst.links.1 cb.cbSlot entrySlot hlink
                have hn'_lt_sn : n' < n' + 1 := Nat.lt_succ_self n'
                have hn'_lt : n' < k₀ := Nat.lt_of_lt_of_le hn'_lt_sn hle_n
                let V' : WorldT n' := trunc n' (Nat.le_succ n') sW
                have hW'_0 : WExt (trunc n' (Nat.le_of_lt hn'_lt) W₀) V' := by
                  simpa [V', trunc_trunc] using WExt_trunc (Nat.le_succ n') hwext
                have hcb_sig := sctx.hcbSigs (cb.cbVar, entrySlot) hes_mem
                obtain ⟨hrc_eq, harg_eq, hres_eq⟩ := PolyCalls.extractCbArrowUnique_unique ha1 hcb_sig
                have hr_ty' : (sctx.cbSigs entrySlot).1 n' V' (instantiate 0 ρ recv) := by
                  rw [hrc_eq]
                  exact ⟨by rw [hrecv_u]; rfl, (meaning_adm G a1.1).down_le (n' + 1) n' (Nat.le_succ n') sW _ hr_ty⟩
                have ha_ty' : (sctx.cbSigs entrySlot).2.1 n' V' (argTms.map (instantiate 0 ρ)) := by
                  rw [harg_eq]
                  exact ArgsShort_transfer (fun A hA => by
                    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hA; exact meaning_adm G T)
                    ha_ty n' (Nat.le_succ n') V' (WExt_refl _)
                have hfn_r' : RefsOk V' (envOf L d entrySlot) := by
                  rw [← hcb_eq]; exact RefsOk_trunc (Nat.le_succ n') (hρ cb.cbSlot)
                have hr_r' : RefsOk V' (instantiate 0 ρ recv) :=
                  RefsOk_trunc (Nat.le_succ n') hr_r
                have ha_r' : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk V' a := fun a ha =>
                  RefsOk_trunc (Nat.le_succ n') (ha_r a ha)
                have hpre_cb : sp.cbPreHolds (cb.cbVar, entrySlot) (Target.selfCallEnv sp.receiverless L d)
                    (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) sh := by
                  intro c0 hc0 hev0 _
                  exact ScopedCallbacks.callbackPreCheckOk_sound hcb_find hexpr hpre_chk hkS
                    (fun p s0 hsn => selfNodeSlot_env hst.links hsn) c0 hc0 hev0
                obtain ⟨res_c, hinv, hsafe_c⟩ := sctx.hcbOk (cb.cbVar, entrySlot) hes_mem
                  (hcb_eq ▸ hne_u) (hcb_eq ▸ hne_n) n' hn'_lt V' hW'_0
                  (WorldAdm_trunc (Nat.le_succ n') sadm) sh
                  (HeapOk_trunc n' sW sh sok) hfn_r'
                  ⟨hst.owned, hst.interleaved⟩ (fun B hB' => hst.boundsSame B (List.mem_of_getElem? hB'))
                  (instantiate 0 ρ recv) hr_v hr_ty' hr_r'
                  (argTms.map (instantiate 0 ρ)) ha_v ha_r' ha_ty' hpre_cb
                have hinst_eq : instantiate 0 ρ (.invoke (.var cb.cbSlot) recv argTms) =
                    .invoke (ρ cb.cbSlot) (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) := by
                  simp [instantiate, instantiateArgs_eq_map]
                have hsafe_c' : SafePostExcV (excOf G)
                    (fun k' U' u => ∀ drv', some drv = some drv' → meaning G (ProgramCertificates.claim drv').type k' U' u)
                    (fun _ _ h' _ =>
                      cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ sh h' ∧
                      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
                        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                        hst.owned h' ∧
                      ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h')
                    (fun _ _ _ _ => True) n' V' sh res_c :=
                  SafePostExcV.consequence_below'
                    (fun _ _ _ _ h => h)
                    (fun k' _ U' u hu drv' hdr => by
                      cases hdr; exact hres_sub k' U' u (hres_eq ▸ hu))
                    (fun _ _ _ h' _ hI => by
                      have hB_holds := sctx.hbound cb.cbVar B_entry hB
                        (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) sh h'
                        ⟨hst.owned, hst.interleaved⟩ (hst.boundsSame B_entry (List.mem_of_getElem? hB)) hI
                      have hB_at : cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ sh h' :=
                        (mapEffectSpec_holds_iff hmapB (fun _ _ hs => selfNodeSlot_env hst.links hs)).mpr hB_holds
                      exact ⟨hB_at, hst.interleaved.cbStep hcbVar_lt hI,
                        boundsSame_of_totalSpec_mod (s := ⟨n' + 1, sW, sh, spos, sadm, sok⟩)
                          hρ hroles hst.links hold hst.boundsSame hpres (fun _ _ => ⟨rfl, rfl⟩) hB_at⟩)
                    (fun _ _ _ _ _ _ => trivial) hsafe_c
                refine ⟨hwfB, hpub, by rwa [hder, hexpr] at hnot_flag, ?_⟩
                rw [hinst_eq]
                refine ⟨hinst_eq ▸ href, .inr ⟨V', sh, res_c, WExt_refl _, WorldAdm_trunc (Nat.le_succ n') sadm,
                  (hcb_eq.symm ▸ hinv).step sh, HeapOk_trunc n' sW sh sok, hsafe_c'⟩⟩
      | _ => rw [hexpr] at hchk; cases hchk
    | _ => rw [hexpr] at hchk; cases hchk

omit [Hashable ι] in
/-- Structural-recursion helper: `selectedOperands` + checked tree implies `checkScope`
on the top-level claim term. -/
private theorem selectedOperands_checkScope {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {stepK : HeapKnowledge.Knowledge} :
    ∀ (e : ProgramCertificates.Evidence ι),
      ExpressionEffects.selectedOperands e = true →
      (ProgramCertificates.checkTreeUsing G images e codes sums = true ∨
       PromiseCalls.requiresTree G images stepK codes sums e = true) →
      ProgramCertificates.checkScope (claim e).context.length (claim e).term = true
  | .node je re pse, ho, ht => by
    have hcs_all : ∀ {w : Nat} {ts : List Tm}, (∀ a ∈ ts, ProgramCertificates.checkScope w a = true) →
        ProgramCertificates.checkScopes w ts = true := by
      intro w ts
      induction ts with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro ha
        simp only [ProgramCertificates.checkScopes, Bool.and_eq_true]
        exact ⟨ha a (by simp), ih (fun b hb => ha b (by simp [hb]))⟩
    cases re with
    | sub prf =>
      cases pse with
      | cons q rs =>
        cases rs with
        | nil =>
          simp only [ExpressionEffects.selectedOperands] at ho
          have hloc : LocalUsing G images je (.sub prf) [claim q] codes (sums := sums) ∧
              (checkTreeUsing G images q codes sums = true ∨
               PromiseCalls.requiresTree G images stepK codes sums q = true) := by
            rcases ht with h1 | h2
            · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
              exact ⟨h1.1, .inl (h1.2 ⟨q, by simp⟩ (List.mem_attach _ _))⟩
            · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at h2
              refine ⟨h2.1, .inr ?_⟩
              cases q with
              | node _ rq _ =>
                cases rq with
                | sub _ => simp [PromiseCalls.requiresApp] at h2
                | _ => exact h2.2
          obtain ⟨hΓe, hte, _⟩ := hloc.1
          simp only [claim]
          rw [← hΓe, ← hte]
          exact selectedOperands_checkScope q ho hloc.2
        | cons _ _ => simp [ExpressionEffects.selectedOperands] at ho
      | nil => simp [ExpressionEffects.selectedOperands] at ho
    | app eff =>
      simp only [ExpressionEffects.selectedOperands, List.all_eq_true, Bool.and_eq_true] at ho
      have hloc : LocalUsing G images je (.app eff) (pse.map claim) codes (sums := sums) (allowRequires := true) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
          cases pse with
          | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
          | cons jf rest =>
            cases rest with
            | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
            | cons jr jas =>
              rcases je with ⟨Γ, tm, A⟩
              cases tm <;> try exact (h1.1 : False).elim
              obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1.1
              refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
              split at a8
              · exact ⟨a8.1, a8.2.1, a8.2.2.1, .inl rfl⟩
              · exact (a8 : False).elim
        · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1.1.2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf rest =>
        cases rest with
        | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
        | cons jr jas =>
          rcases je with ⟨Γ, tm, A⟩
          cases tm <;> try exact (hloc : False).elim
          rename_i fn' recv' args'
          obtain ⟨hΓf, htf, hΓr, htr, hargs, _, hctxs, _⟩ := hloc
          have hsf := (ho jf (by simp)).2; rw [hΓf, htf] at hsf
          have hsr := (ho jr (by simp)).2; rw [hΓr, htr] at hsr
          simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, hsr, true_and]
          apply hcs_all
          intro a ha
          rw [← hargs] at ha
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          have hp' := List.mem_of_mem_take hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
          have hsx := (ho x (by simp [hx])).2
          rw [hctxs (claim x) hp'] at hsx; exact hsx
    | callRest eff k u flags P =>
      simp only [ExpressionEffects.selectedOperands, Bool.and_eq_true, List.all_eq_true] at ho
      have hloc : LocalUsing G images je (.callRest eff k u flags P) (pse.map claim) codes (sums := sums) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
        · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp] at h2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf rest =>
        cases rest with
        | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
        | cons jr jas =>
          rcases je with ⟨Γ, tm, A⟩
          cases tm <;> try exact (hloc : False).elim
          obtain ⟨hΓf, htf, hΓr, htr, hctxs, _, _, hargs, _⟩ := hloc
          have hsf := ho.1 jf (by simp); rw [hΓf, htf] at hsf
          have hsr := ho.1 jr (by simp); rw [hΓr, htr] at hsr
          simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, hsr, true_and]
          apply hcs_all
          intro a ha
          rw [hargs] at ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha1
            have hp' := List.mem_of_mem_take hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
            have hsx := ho.1 x (by simp [hx])
            rw [hctxs (claim x) hp'] at hsx; exact hsx
          · obtain ⟨⟨b, p⟩, hbp, rfl⟩ := List.mem_map.mp ha2
            have hp' := List.mem_of_mem_drop (List.of_mem_zip hbp).2
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
            have hsx := ho.1 x (by simp [hx])
            rw [hctxs (claim x) hp'] at hsx
            cases b <;> simpa [spreadTerm, ProgramCertificates.checkScope] using hsx
    | construct eff =>
      simp only [ExpressionEffects.selectedOperands, List.all_eq_true, Bool.and_eq_true] at ho
      have hloc : LocalUsing G images je (.construct eff) (pse.map claim) codes (sums := sums) (allowRequires := true) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
          cases pse with
          | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
          | cons jf jas =>
            rcases je with ⟨Γ, tm, A⟩
            cases tm <;> try exact (h1.1 : False).elim
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.1
            refine ⟨a1, a2, a3, a4, a5, ?_⟩
            split at a6
            · exact ⟨a6.1, .inl (a6.2.resolve_right (fun h => Bool.noConfusion h.1))⟩
            · exact (a6 : False).elim
        · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1.1.2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf jas =>
        rcases je with ⟨Γ, tm, A⟩
        cases tm <;> try exact (hloc : False).elim
        obtain ⟨hΓf, htf, hargs, _, hctxs, _⟩ := hloc
        have hsf := (ho jf (by simp)).2; rw [hΓf, htf] at hsf
        simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, true_and]
        apply hcs_all
        intro a ha
        rw [← hargs] at ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have hp' := List.mem_of_mem_take hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
        have hsx := (ho x (by simp [hx])).2
        rw [hctxs (claim x) hp'] at hsx; exact hsx
    | _ => simp [ExpressionEffects.selectedOperands] at ho

omit [Hashable ι] in
/-- When `node.expression` mentions no slot in `S`, any `EffectSpec` produced by
`LocalConfinement.modCallSpec` mentions no slot in `S`. -/
theorem modCallSpec_mentionsNone_of_tm {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {S : List Nat} {sp : CallEffects.EffectSpec}
    (hms : LocalConfinement.modCallSpec G images codes sums c node stepK deriv = some sp)
    (hnm : ScopedCallbacks.tmMentionsAny S 0 node.expression = false) :
    ScopedCallbacks.specMentionsNone S sp = true := by
  have hact : ∀ p j, PromiseCalls.actualSlot node.expression p = some j → S.contains j = false := by
    intro p j ha
    cases hex : node.expression with
    | invoke fn r args =>
      rw [hex] at ha hnm
      simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hnm
      simp only [PromiseCalls.actualSlot] at ha
      split at ha
      · cases r with
        | var x =>
          cases ha; simpa [ScopedCallbacks.tmMentionsAny] using hnm.1.2
        | _ => cases ha
      · cases hget : args[p - 1]? with
        | none => rw [hget] at ha; cases ha
        | some a =>
          rw [hget] at ha
          cases a with
          | var x =>
            cases ha
            have hgen : ∀ ts : List Tm, ScopedCallbacks.tmMentionsAnyList S 0 ts = false →
                ∀ t ∈ ts, ScopedCallbacks.tmMentionsAny S 0 t = false := by
              intro ts; induction ts with
              | nil => intro _ _ ht; cases ht
              | cons u us ih =>
                intro h t ht; simp only [ScopedCallbacks.tmMentionsAnyList, Bool.or_eq_false_iff] at h
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact h.1
                · exact ih h.2 t ht'
            simpa [ScopedCallbacks.tmMentionsAny] using hgen args hnm.2 (.var j) (List.mem_of_getElem? hget)
          | _ => cases ha
    | _ => rw [hex] at ha; cases ha
  have hreg_rn : ∀ r : Footprints.Region,
      ScopedCallbacks.effectRegionMentionsNone S (.base (r.renameM (PromiseCalls.actualSlot node.expression))) = true := by
    intro r
    cases r with
    | cls _ | allFields | all => rfl
    | viewBuffer x _ =>
      simp only [Footprints.Region.renameM]
      cases ha : PromiseCalls.actualSlot node.expression x with
      | none => rfl
      | some y => simp only [ScopedCallbacks.effectRegionMentionsNone, hact x y ha]; rfl
    | field x _ | fields x | cells x | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
      simp only [Footprints.Region.renameM]
      cases ha : PromiseCalls.actualSlot node.expression x with
      | none => rfl
      | some y => simp only [ScopedCallbacks.effectRegionMentionsNone, Confinement.regionRootOf, hact x y ha]; rfl
  have hereg_rn : ∀ R R',
      CallEffects.EffectRegion.renameM (PromiseCalls.actualSlot node.expression) R = some R' →
      ScopedCallbacks.effectRegionMentionsNone S R' = true := by
    intro R R' hR
    cases R with
    | modState | fields => cases hR; rfl
    | reach x acc =>
      simp only [CallEffects.EffectRegion.renameM, Option.map_eq_some_iff] at hR
      obtain ⟨y, hy, rfl⟩ := hR
      simp only [ScopedCallbacks.effectRegionMentionsNone, hact x y hy]; rfl
    | base r =>
      simp only [CallEffects.EffectRegion.renameM, Option.map_eq_some_iff] at hR
      obtain ⟨r', hr', rfl⟩ := hR
      cases r with
      | cls _ | allFields | all => cases hr'; rfl
      | viewBuffer x _ =>
        simp only [CallEffects.renameBaseRegionM, Option.map_eq_some_iff] at hr'
        obtain ⟨y, hy, rfl⟩ := hr'
        simp only [ScopedCallbacks.effectRegionMentionsNone, hact x y hy]; rfl
      | field x _ | fields x | cells x | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
        simp only [CallEffects.renameBaseRegionM, Option.map_eq_some_iff] at hr'
        obtain ⟨y, hy, rfl⟩ := hr'
        simp only [ScopedCallbacks.effectRegionMentionsNone, Confinement.regionRootOf, hact x y hy]; rfl
  unfold LocalConfinement.modCallSpec at hms
  cases hder : deriv with
  | none => rw [hder] at hms; cases hms
  | some d =>
    rw [hder] at hms; dsimp only at hms
    split at hms
    · cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hms; cases hms
      | some eff =>
        rw [heff] at hms; dsimp only at hms
        cases hcs : PromiseCalls.callerSpec eff node.expression with
        | some sp0 =>
          rw [hcs] at hms; cases hms
          unfold PromiseCalls.callerSpec at hcs
          cases hsp0 : eff.spec with
          | none => rw [hsp0] at hcs; cases hcs
          | some s0 =>
            rw [hsp0] at hcs; simp only [Option.bind_some] at hcs
            split at hcs
            · cases hcs
              simp only [ScopedCallbacks.specMentionsNone, CallEffects.EffectSpec.renameM, List.all_eq_true]
              intro e he
              obtain ⟨e0, _, hfm⟩ := List.mem_filterMap.mp he
              simp only [Option.map_eq_some_iff] at hfm
              obtain ⟨R', hR', rfl⟩ := hfm
              exact hereg_rn e0.1 R' hR'
            · cases hcs
        | none =>
          rw [hcs] at hms; cases hms
          simp only [ScopedCallbacks.specMentionsNone, CallEffects.EffectSpec.ofFootprint,
            PromiseCalls.callerFrame, Footprints.Footprint.byClass, Footprints.Footprint.renameM,
            List.all_eq_true, List.mem_map]
          rintro ⟨R, c0⟩ ⟨e1, ⟨e2, ⟨e3, _, rfl⟩, rfl⟩, h1⟩
          cases h1
          dsimp only
          cases hr : e3.1.renameM (PromiseCalls.actualSlot node.expression) with
          | cls _ =>
            split
            all_goals (try split)
            all_goals (try split)
            all_goals simp [ScopedCallbacks.effectRegionMentionsNone, Confinement.regionRootOf]
          | _ => simpa [hr] using hreg_rn e3.1
    · cases hms

omit [Hashable ι] in
set_option maxHeartbeats 600000 in
/-- **Soundness of `checkOwnStep`**: when a non-callback, non-poly-call node
inside `SelfPoly` returns normally in `k < s.n` steps, `InterleavedAt` advances
via `.ownStep` and `B.Same` holds for all `B ∈ sp.pe.bounds`. -/
private theorem selfCallEnv_rootsOk {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    (receiverless : Bool) (hρ₀ : RootsOk W₀ (envOf L d)) :
    RootsOk W₀ (Target.selfCallEnv receiverless L d) := by
  intro x
  cases receiverless with
  | false => exact hρ₀ x
  | true =>
    cases x with
    | zero => intro r hr; simp [Target.selfCallEnv, refs] at hr
    | succ i => exact hρ₀ i

private theorem specKeepsEntryReach_bnd_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {ρ₀ : Env}
    {S : CallEffects.EffectSpec} {p loc : Nat} {acc : List CallEffects.AccPath}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ ρ₀)
    (hocl : ModuleOwnership.OldPublicClosed W₀ h₀ h₀)
    (hdir : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ₀ p))
    (hk : PolyCalls.specKeepsEntryReach S p acc = true)
    (hm : CallEffects.reachMem acc ρ₀ h₀ p loc = true) :
    S.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ₀ h₀ loc = .keep := by
  simp only [PolyCalls.specKeepsEntryReach, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨hwf_acc, _⟩, hcov_or_dflt⟩, hall⟩ := hk
  have hop : ModuleOwnership.OldPublic W₀ h₀ loc :=
    ModuleOwnership.oldPublic_reachMem hocl hdir hm
  have hnc : isConfined W₀ loc = false := hop.2
  have hall_keep : ∀ c ∈ S.cov (CallEffects.WorldPreds.ofWorld W₀) ρ₀ h₀ loc, c = .keep := by
    intro c hc
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with rfl | hdisj
    · rfl
    · cases R with
      | modState =>
        simp only [CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hRm
        cases hRm
      | base r =>
        exact False.elim (CallEffects.regionDisjointReach_sound hok₀ hρ₀ hρ₀ hwf_acc hdisj hRm hm)
      | fields | reach _ _ => cases hdisj
  have hmax : ∀ cs : List Change, (∀ c ∈ cs, c = .keep) → CallEffects.maxChanges cs = .keep := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h1
      change Change.max d (CallEffects.maxChanges rest) = .keep
      rw [h1 d (by simp), ih (fun c hc => h1 c (by simp [hc]))]; rfl
  unfold CallEffects.EffectSpec.bnd
  cases hcs : S.cov (CallEffects.WorldPreds.ofWorld W₀) ρ₀ h₀ loc with
  | nil =>
    rcases hcov_or_dflt with hdflt | ⟨⟨R, c⟩, hmem, rfl, rfl⟩
    · exact hdflt
    · have hmem_cov : Change.keep ∈ S.cov (CallEffects.WorldPreds.ofWorld W₀) ρ₀ h₀ loc := by
        simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter]
        exact ⟨(.reach p acc, .keep), ⟨hmem, hm⟩, rfl⟩
      rw [hcs] at hmem_cov; cases hmem_cov
  | cons c cs => exact hmax (c :: cs) (fun c' hc' => hall_keep c' (hcs ▸ hc'))

omit [DecidableEq ι] [Hashable ι] in
theorem interleaved_keptReach_oldPublic {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀}
    {inputs : List (Ty ι)} {L : List Tm} {d : Tm} {h₀ h : Heap}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {l : Nat} {ρ : Env}
    {owned : Nat → Prop} {sctx : SelfPolyCtx G W₀ h₀ inputs L d sp}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ (envOf L d))
    (hpubEntry : ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ h₀)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hinter : CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
      (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀
      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
      owned h)
    {x loc : Nat} {acc : List CallEffects.AccPath}
    (hk : PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders x acc = true)
    (hrm : CallEffects.reachMem acc ρ h x loc = true) :
    ModuleOwnership.OldPublic W₀ h₀ loc := by
  simp only [PolyCalls.isKeptPublicReach, Bool.and_eq_true] at hk
  obtain ⟨hallB, hlink⟩ := hk
  cases hmh : conf.modHolders with
  | none => rw [hmh] at hallB; cases hallB
  | some m =>
    rw [hmh] at hallB hlink hpubEntry
    obtain ⟨hocl, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok₀ hpubEntry
    have hρ₀' : RootsOk W₀ (Target.selfCallEnv sp.receiverless L d) := selfCallEnv_rootsOk sp.receiverless hρ₀
    have hself_env : ∀ p origPos, PolyCalls.selfEntryPos sp.receiverless p = some origPos →
        Target.selfCallEnv sp.receiverless L d p = envOf L d origPos := by
      intro p origPos hs
      cases hrv : sp.receiverless with
      | false =>
        rw [hrv] at hs; simp only [PolyCalls.selfEntryPos] at hs; cases hs
        simp [Target.selfCallEnv]
      | true =>
        rw [hrv] at hs
        cases p with
        | zero => simp [PolyCalls.selfEntryPos] at hs
        | succ q =>
          simp only [PolyCalls.selfEntryPos] at hs; cases hs
          simp [Target.selfCallEnv]
    let Kept (p : Nat) (ac : List CallEffects.AccPath) : Prop :=
      ∃ origPos, PolyCalls.selfEntryPos sp.receiverless p = some origPos ∧
        origPos < inputs.length ∧ origPos ∉ m ∧
        PolyCalls.specKeepsEntryReach sp.pe.own p ac = true ∧
        ∀ B' ∈ sp.pe.bounds, PolyCalls.specKeepsEntryReach B' p ac = true
    have hmain : h₀.length ≤ h.length ∧
        ∀ p ac, Kept p ac → ∀ m', CallEffects.reachMem ac (Target.selfCallEnv sp.receiverless L d) h₀ p m' = true →
          h[m']? = h₀[m']? := by
      clear hln hrm
      induction hinter with
      | refl => exact ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl⟩
      | ownStep hprev hown ih =>
        refine ⟨Nat.le_trans ih.1 hown.2.1, fun p ac hK m' hm' => ?_⟩
        have hm'_eq := ih.2 p ac hK m' hm'
        obtain ⟨origPos, hse, hlt_i, hnm, hkOwn, _⟩ := hK
        have hdir_p : ModuleOwnership.DirectOldPublic W₀ h₀ (Target.selfCallEnv sp.receiverless L d p) := by
          rw [hself_env p origPos hse]; exact hdir origPos hlt_i hnm
        have hop_m' : ModuleOwnership.OldPublic W₀ h₀ m' := ModuleOwnership.oldPublic_reachMem hocl hdir_p hm'
        have hkeep_bnd := specKeepsEntryReach_bnd_keep hok₀ hρ₀' hocl hdir_p hkOwn hm'
        obtain ⟨u, hu⟩ : ∃ u, h₀[m']? = some u := ⟨h₀[m']'hop_m'.1, List.getElem?_eq_getElem hop_m'.1⟩
        obtain ⟨u', hu', hch⟩ := hown.2.2.1 m' u hop_m'.1 (hm'_eq.trans hu)
        rw [hkeep_bnd] at hch; simp only [Change.Holds] at hch
        rw [hu', hch, hu]
      | @cbStep _ k_cb _ _ h₁_cb _ hprev hk_lt hI ih =>
        have hBk : sp.pe.bounds[k_cb]? = some sp.pe.bounds[k_cb] := List.getElem?_eq_getElem hk_lt
        have hBmem : sp.pe.bounds[k_cb] ∈ sp.pe.bounds := List.getElem_mem hk_lt
        have hBchk := List.all_eq_true.mp hallB sp.pe.bounds[k_cb] hBmem
        simp only [Bool.and_eq_true, List.all_eq_true] at hBchk
        have hSame : sp.pe.bounds[k_cb].Same (CallEffects.WorldPreds.ofWorld W₀)
            (Target.selfCallEnv sp.receiverless L d) h₀ h₁_cb := by
          refine ⟨ih.1, fun loc' hlt0 => ?_⟩
          have hcov_eq : sp.pe.bounds[k_cb].cov (CallEffects.WorldPreds.ofWorld W₀)
              (Target.selfCallEnv sp.receiverless L d) h₁_cb loc' =
              sp.pe.bounds[k_cb].cov (CallEffects.WorldPreds.ofWorld W₀)
              (Target.selfCallEnv sp.receiverless L d) h₀ loc' := by
            simp only [CallEffects.EffectSpec.cov]
            congr 1
            apply List.filter_congr
            intro ⟨R, ch⟩ hRmem
            rcases Bool.or_eq_true_iff.mp (hBchk.2 (R, ch) hRmem) with hnh | hrc
            · exact PolyCalls.regionMem_of_noHeap hnh (CallEffects.WorldPreds.ofWorld W₀)
                (Target.selfCallEnv sp.receiverless L d) h₀ h₁_cb loc'
            · cases R with
              | reach p' ac' =>
                dsimp only at hrc
                cases hse' : PolyCalls.selfEntryPos sp.receiverless p' with
                | none => rw [hse'] at hrc; cases hrc
                | some op' =>
                  rw [hse'] at hrc
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                    List.all_eq_true] at hrc
                  obtain ⟨⟨⟨hlt_op', hnm_op'⟩, hkOwn'⟩, hkBs'⟩ := hrc
                  have hK' : Kept p' ac' := ⟨op', hse', hlt_op',
                    (fun hm_in => by rw [List.contains_iff_mem.mpr hm_in] at hnm_op'; cases hnm_op'),
                    hkOwn', hkBs'⟩
                  have hwf_ac' : CallEffects.AccPath.prefixClosed ac' = true := by
                    simp only [PolyCalls.specKeepsEntryReach, Bool.and_eq_true] at hkOwn'
                    exact hkOwn'.1.1.1
                  exact CallEffects.reachMem_stable hwf_ac' (ih.2 p' ac' hK') loc'
              | _ => cases hrc
          simp [CallEffects.EffectSpec.bnd, hcov_eq]
        have hHolds := sctx.hbound _ _ hBk _ _ _ _ ⟨_, hprev⟩ hSame hI
        refine ⟨Nat.le_trans ih.1 hHolds.1, fun p ac hK m' hm' => ?_⟩
        have hm'_eq := ih.2 p ac hK m' hm'
        obtain ⟨origPos, hse, hlt_i, hnm, _, hkBs⟩ := hK
        have hdir_p : ModuleOwnership.DirectOldPublic W₀ h₀ (Target.selfCallEnv sp.receiverless L d p) := by
          rw [hself_env p origPos hse]; exact hdir origPos hlt_i hnm
        have hop_m' : ModuleOwnership.OldPublic W₀ h₀ m' := ModuleOwnership.oldPublic_reachMem hocl hdir_p hm'
        have hkeep_bnd := specKeepsEntryReach_bnd_keep hok₀ hρ₀' hocl hdir_p (hkBs _ hBmem) hm'
        obtain ⟨u, hu⟩ : ∃ u, h₀[m']? = some u := ⟨h₀[m']'hop_m'.1, List.getElem?_eq_getElem hop_m'.1⟩
        obtain ⟨u', hu', hch⟩ := hHolds.2 m' u (hm'_eq.trans hu)
        rw [hSame.2 m' hop_m'.1, hkeep_bnd] at hch; simp only [Change.Holds] at hch
        rw [hu', hch, hu]
    obtain ⟨⟨s0, origPos⟩, hmem_ln, hp_ln⟩ := List.any_eq_true.mp hlink
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at hp_ln
    obtain ⟨⟨⟨hs0_eq, hlt_op⟩, hnm_op⟩, ⟨hkOwn, hkBs⟩⟩ := hp_ln
    subst hs0_eq
    let p := if sp.receiverless then origPos + 1 else origPos
    have hse : PolyCalls.selfEntryPos sp.receiverless p = some origPos := by
      cases hrv : sp.receiverless <;> simp [p, PolyCalls.selfEntryPos, hrv]
    have hK : Kept p acc := ⟨origPos, hse, hlt_op,
      (fun hm_in => by rw [List.contains_iff_mem.mpr hm_in] at hnm_op; cases hnm_op),
      hkOwn, hkBs⟩
    have hwf_acc : CallEffects.AccPath.prefixClosed acc = true := by
      simp only [PolyCalls.specKeepsEntryReach, Bool.and_eq_true] at hkOwn
      exact hkOwn.1.1.1
    have hρx : ρ s0 = Target.selfCallEnv sp.receiverless L d p := by
      rw [hln.1 s0 origPos hmem_ln, hself_env p origPos hse]
    have hrm_eq : CallEffects.reachMem acc (Target.selfCallEnv sp.receiverless L d) h p loc =
        CallEffects.reachMem acc (Target.selfCallEnv sp.receiverless L d) h₀ p loc :=
      CallEffects.reachMem_stable hwf_acc (hmain.2 p acc hK) loc
    have hrm0 : CallEffects.reachMem acc (Target.selfCallEnv sp.receiverless L d) h₀ p loc = true := by
      rw [← hrm_eq]
      unfold CallEffects.reachMem at hrm ⊢
      rwa [hρx] at hrm
    have hdir_p : ModuleOwnership.DirectOldPublic W₀ h₀ (Target.selfCallEnv sp.receiverless L d p) := by
      rw [hself_env p origPos hse]
      exact hdir origPos hlt_op (fun hm_in => by rw [List.contains_iff_mem.mpr hm_in] at hnm_op; cases hnm_op)
    exact ModuleOwnership.oldPublic_reachMem hocl hdir_p hrm0

omit [Hashable ι] in
private theorem checkOwnStep_fallback_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {S : List Nat} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : IndexedHeap} {v : Val} {k : Nat} {Priv : Nat → Prop}
    {sctx : SelfPolyCtx G W₀ ε.heap inputs L d sp}
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : widthFn l = c.context.length)
    (hok₀ : HeapOk k₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context (ScopedCallbacks.maskScoped S ρ) s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε (ScopedCallbacks.maskScoped S ρ) s.h)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h)
    (hpubEntry : ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (hst : SelfPolyState sctx l ρ s.h Priv)
    (hconfCallKeep : LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?)
    (hv : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hnot_pure : ¬ (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true)
    (hnm : ScopedCallbacks.tmMentionsAny S 0 node.expression = false)
    (hnot_arr : ¬ LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression = true)
    (hfb :
      (if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
          (sp.pe.bounds.all fun B_j =>
            PolyCalls.specReadsNoHeap B_j ||
            match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
            | none => false
            | some B_jAt =>
              B_jAt.entries.all fun (R, _) =>
                PolyCalls.regionReadsNoHeap R ||
                match R with
                | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                | _ => false) then true
       else
         match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
               PolyCalls.mapSelfOwn sp l with
         | some callSpec, some ownAtNode =>
           let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
           let maybeOwn := PolyCalls.isMaybeOwnedCovered sp l inputs.length conf.modHolders
           let callWidened := PolyCalls.widenPublicNonKeep (conf.at l) callSpec
           (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub maybeOwn
               (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
            PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn
               (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders)) &&
           (!sp.pe.ownConfined ||
            (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub &&
              (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callWidened ownAtNode entryPub maybeOwn
                  (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
               PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callWidened) ownAtNode entryPub maybeOwn
                  (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders))) ||
            ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
             (PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression ||
              PolyCalls.invokeNoPrivLeak G images codes sums c node stepK deriv (sp.links.at l).links sp inputs.length))) &&
           (sp.pe.bounds.all fun B_j =>
             PolyCalls.specReadsNoHeap B_j ||
             match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
             | none => false
             | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x)
                 (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders))
         | _, _ => false) = true) :
    ∃ owned',
      (∀ loc, hst.owned loc → owned' loc) ∧
      (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
      (∀ loc, owned' loc → loc < s'.h.length) ∧
      (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
        owned' loc) ∧
      (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
        ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        owned' s'.h ∧
      ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h := by
  let ρm := ScopedCallbacks.maskScoped S ρ
  have hlen_step : s.h.length ≤ s'.h.length := steps_length_le_poly hsteps
  have hkeptPub_old : ∀ x acc loc,
      PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders x acc = true →
      CallEffects.reachMem acc ρ s.h x loc = true →
      ModuleOwnership.OldPublic W₀ ε.heap loc :=
    fun _ _ _ hk hrm => interleaved_keptReach_oldPublic hok₀ hρ₀ hpubEntry hst.links hst.interleaved hk hrm
  have hkeptPub_mod : ∀ x acc loc,
      PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders x acc = true →
      CallEffects.reachMem acc ρ s.h x loc = true →
      isConfined s.W loc = false :=
    fun x acc loc hk hrm => ModuleOwnership.oldPublic_not_isConfined hroles (hkeptPub_old x acc loc hk hrm)
  have hkeptPubReg_old : ∀ R loc,
      PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders R = true →
      R.mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = true →
      ModuleOwnership.OldPublic W₀ ε.heap loc := by
    intro R loc hk hRm
    cases R with
    | reach x acc => exact hkeptPub_old x acc loc hk hRm
    | modState | fields | base _ => cases hk
  have hpack_add :
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s'.h →
      (∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h) →
      ∃ owned',
        (∀ loc, hst.owned loc → owned' loc) ∧
        (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
        (∀ loc, owned' loc → loc < s'.h.length) ∧
        (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
          ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
           LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
           LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
          owned' loc) ∧
        (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
          ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
        CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
          (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
          owned' s'.h ∧
        ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h :=
    fun hint hsame =>
      ⟨fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length),
       fun _ => .inl,
       fun loc h => h.elim (hst.ownedGe loc) (fun h1 => Nat.le_trans hm₀ h1.1),
       fun loc h => h.elim (fun ho => Nat.lt_of_lt_of_le (hst.ownedLt loc ho) hlen_step) (fun h1 => h1.2),
       fun _ h1 h2 _ => .inr ⟨h1, h2⟩,
       fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩,
       hint, hsame⟩
  split at hfb
  · rename_i hcc
    simp only [Bool.and_eq_true] at hcc
    have hkeep := hconfCallKeep hcc.1
    exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
      (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hcc.2)
  · cases hms : LocalConfinement.modCallSpec G images codes sums c node stepK deriv with
    | none => rw [hms] at hfb; cases hfb
    | some callSpec =>
      cases hownMap : PolyCalls.mapSelfOwn sp l with
      | none => rw [hms, hownMap] at hfb; cases hfb
      | some ownAtNode =>
        rw [hms, hownMap] at hfb
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hfb
        obtain ⟨⟨hcoe, hleak⟩, hpres⟩ := hfb
        have hinst_m : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression :=
          instantiate_maskScoped_of_not_mentions hnm
        obtain ⟨_, hcs_holds_m⟩ := LocalConfinement.modCallSpec_sound hms hcodes hsums he hkS hv
          (hinst_m.symm ▸ href) (hinst_m.symm ▸ hsteps) hkn
        have hcs_holds : callSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h :=
          (specMentionsNone_holds_maskScoped (modCallSpec_mentionsNone_of_tm hms hnm) _ _ _).mp hcs_holds_m
        have hownAt_nh := PolyCalls.mapSelfOwn_readsNoHeap sctx.hownNh hownMap
        have hsame_out : ownAtNode.Same (CallEffects.WorldPreds.ofWorld W₀) ρ ε.heap s.h :=
          PolyCalls.effectSpec_same_of_noHeap hownAt_nh _ _ hm₀
        have ⟨hd_at_eq, hm_at_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hownMap
        have hentryPub : ∀ x,
            PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links x = true →
            ModuleOwnership.DirectOldPublic W₀ ε.heap (ρ x) := by
          intro x hx
          unfold PolyCalls.isEntryPublicSlot at hx
          cases hmh : conf.modHolders with
          | none => rw [hmh] at hx; cases hx
          | some mh =>
            rw [hmh] at hx hpubEntry
            obtain ⟨⟨s0, op⟩, hmem_ln, hp_ln⟩ := List.any_eq_true.mp hx
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hp_ln
            obtain ⟨⟨rfl, hop_lt⟩, hop_not⟩ := hp_ln
            rw [hst.links.1 s0 op hmem_ln]
            exact (ModuleOwnership.oldPublic_of_entryPublic hok₀ hpubEntry).2 op hop_lt
              (fun hm => by rw [List.contains_iff_mem.mpr hm] at hop_not; cases hop_not)
        have hdirect : ∀ mh, conf.modHolders = some mh → ∀ e, e < inputs.length → e ∉ mh →
            ModuleOwnership.DirectOldPublic W₀ ε.heap (envOf L d e) := by
          intro mh hmh e he_lt he_nm
          rw [hmh] at hpubEntry
          exact (ModuleOwnership.oldPublic_of_entryPublic hok₀ hpubEntry).2 e he_lt he_nm
        have hown_bnd_le : ∀ loc, loc < ε.heap.length →
            (ownAtNode.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ ε.heap loc).le
              (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := fun loc _ =>
          PolyCalls.mapSelfOwn_bnd_le hownMap (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc
        have hmaybe := fun R c' (hm : PolyCalls.isMaybeOwnedCovered sp l inputs.length conf.modHolders R c' = true) =>
          PolyCalls.isMaybeOwnedCovered_sound (modLoc := CallEffects.WorldPreds.ofWorld s.W) (h₁ := s.h) hst.links hst.ownedGe hdirect hm
        obtain ⟨hle_own, hkeep_own, hdflt_own⟩ := PolyCalls.checkOwnEmbed_canon_sound s.ok hρ hm₀ hroles
          hcf hst.privSub hold hst.links
          (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_at_eq.symm.trans hd) (hm_at_eq.symm.trans hm) loc hge hlt)
          hsame_out (hwl.symm ▸ Bool.or_eq_true_iff.mpr hcoe) hentryPub hown_bnd_le
          (fun R c' hm loc hlt0 hRm => by
            have h1 := (hmaybe R c' hm).1 loc hlt0 hRm
            have henv : (if sp.receiverless = true then fun pos => match pos with | 0 => Tm.undef | i + 1 => envOf L d i else envOf L d) =
                Target.selfCallEnv sp.receiverless L d := by
              funext x; cases sp.receiverless <;> cases x <;> rfl
            rw [← henv]; exact h1)
          (fun R c' hm loc hge _ hno => (hmaybe R c' hm).2 loc hge hno)
          hkeptPubReg_old
        have hsame_end := boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres hcs_holds hkeptPub_mod
        have hmod_step : ∀ loc u, loc < ε.heap.length → s.h[loc]? = some u →
            ∃ u', s'.h[loc]? = some u' ∧
              (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc).Holds ε.heap.length u u' := by
          intro loc u hlt0 hu
          obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u hu
          have hch' : (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc).Holds s.h.length u u' :=
            hch.mono (hle_own loc hlt0)
          exact ⟨u', hu', Change.Holds.trans hm₀ (Change.Holds.refl _ _ _) hch'⟩
        have hkeep_step : ∀ loc, loc < s.h.length →
            (loc < ε.heap.length → sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc = .keep) →
            sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false → ¬ hst.owned loc →
            s'.h[loc]? = s.h[loc]? := by
          intro loc hlt1 hkp hd_o hms_o hno
          obtain ⟨u, hu⟩ : ∃ u, s.h[loc]? = some u := ⟨s.h[loc], List.getElem?_eq_getElem hlt1⟩
          obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u hu
          have hcb_k : callSpec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = .keep := by
            by_cases hlt0 : loc < ε.heap.length
            · have h1 := hle_own loc hlt0
              rw [hkp hlt0] at h1
              cases hb : callSpec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at h1 ⊢
            · exact hkeep_own loc (Nat.le_of_not_lt hlt0) hlt1 hno (.inl (hm_at_eq.trans hms_o))
          rw [hcb_k] at hch; simp only [Change.Holds] at hch; rw [hu', hch, hu]
        rcases hleak with (hnc | ⟨honly, hcoe_w⟩) | ⟨hms_or, hinl⟩
        · have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
              ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
            refine ⟨heapOk_scoped s.ok, hcs_holds.1, hmod_step, hkeep_step,
              fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
            intro PrivE Extra _ _ _ hnl _
            simp only [Bool.not_eq_true'] at hnc
            rw [hnc] at hnl; cases hnl.1
          exact hpack_add (hst.interleaved.ownStep hownStep) hsame_end
        · obtain ⟨hle_own_w, _, _⟩ := PolyCalls.checkOwnEmbed_canon_sound s.ok hρ hm₀ hroles
            hcf hst.privSub hold hst.links
            (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_at_eq.symm.trans hd) (hm_at_eq.symm.trans hm) loc hge hlt)
            hsame_out (hwl.symm ▸ Bool.or_eq_true_iff.mpr hcoe_w) hentryPub hown_bnd_le
            (fun R c' hm loc hlt0 hRm => by
              have h1 := (hmaybe R c' hm).1 loc hlt0 hRm
              have henv : (if sp.receiverless = true then fun pos => match pos with | 0 => Tm.undef | i + 1 => envOf L d i else envOf L d) =
                  Target.selfCallEnv sp.receiverless L d := by
                funext x; cases sp.receiverless <;> cases x <;> rfl
              rw [← henv]; exact h1)
            (fun R c' hm loc hge _ hno => (hmaybe R c' hm).2 loc hge hno)
            hkeptPubReg_old
          have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
              ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
            refine ⟨heapOk_scoped s.ok, hcs_holds.1, hmod_step, hkeep_step,
              fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
            intro PrivE Extra _ _ hPcov _ hcl1 loc hlt2 hnot u hget
            by_cases hlt1 : loc < s.h.length
            · have hcs_k : callSpec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = .keep :=
                specOnlyPublicOrPriv_keep hcf.2.2.1 hcf.2.2.2.1 hst.privSub hold hroles honly hle_own_w
                  hPcov (.inr rfl) (fun h => hnot (.inl h)) (fun h => hnot (.inr (.inl (.inl h)))) hentryPub
              obtain ⟨u₀, hu₀⟩ : ∃ u₀, s.h[loc]? = some u₀ := ⟨s.h[loc], List.getElem?_eq_getElem hlt1⟩
              obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u₀ hu₀
              rw [hcs_k] at hch; simp only [Change.Holds] at hch
              rw [hu', hch] at hget; cases hget
              have hnp1 := hcl1 loc hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hu₀
              intro x hx m hdm hm
              rcases hm with h1 | (h2 | ⟨hge1, _⟩) | h3
              · exact hnp1 x hx m hdm (.inl h1)
              · exact hnp1 x hx m hdm (.inr (.inl h2))
              · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok loc hlt1 u hu₀ x hx m hdm)
              · exact hnp1 x hx m hdm (.inr (.inr h3))
            · exact False.elim (hnot (.inr (.inl (.inr ⟨Nat.le_of_not_lt hlt1, hlt2⟩))))
          exact hpack_add (hst.interleaved.ownStep hownStep) hsame_end
        · have hnot_dm : ¬ (sp.pe.own.dflt = .keep ∧ sp.pe.own.hasModState = false) := by
            rintro ⟨hd0, hm0⟩
            rcases hms_or with hm_t | hd_ne
            · rw [hm_at_eq, hm0] at hm_t; cases hm_t
            · simp only [bne_iff_ne] at hd_ne
              exact hd_ne (hd_at_eq.trans hd0)
          have hsc_e : ProgramCertificates.checkScope c.context.length node.expression = true := by
            unfold LocalConfinement.modCallSpec at hms
            cases hder : deriv with
            | none => rw [hder] at hms; cases hms
            | some drv =>
              rw [hder] at hms; dsimp only at hms
              split at hms
              · rename_i hdc_ops
                simp only [Bool.and_eq_true] at hdc_ops
                obtain ⟨hdc, hops⟩ := hdc_ops
                simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
                have hlen_c : (claim drv).context.length = c.context.length := by
                  have := hdc.1.2
                  simp only [PromiseCalls.intRefines, Bool.and_eq_true, beq_iff_eq] at this
                  exact this.1
                have hsc_d := selectedOperands_checkScope (G := G) (images := images) (codes := codes)
                  (sums := sums) (stepK := stepK) drv hops (Bool.or_eq_true_iff.mp hdc.2)
                rw [← hlen_c, ← hdc.1.1]; exact hsc_d
              · cases hms
          have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
              ε.heap hst.owned hst.owned s.h s'.h
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
            refine ⟨heapOk_scoped s.ok, hcs_holds.1, hmod_step, hkeep_step,
              fun _ h => h, fun _ => .inl, fun hd0 hm0 => False.elim (hnot_dm ⟨hd0, hm0⟩), ?_⟩
            intro PrivE Extra hPlt hEge _ hnl hcl1
            have hbdP : ∀ m, PrivE m ∨ hst.owned m ∨ Extra m → m < s.h.length := fun m hm => by
              rcases hm with hp | ho | he'
              · exact Nat.lt_of_lt_of_le (hPlt m hp) hm₀
              · exact hst.ownedLt m ho
              · exact (hEge m he').2
            rcases hinl with hinl | hnplc
            · have hnr := invokeNoLeak_noPrivRef_scoped hok₀ hρ₀ he hnm hst.links hst.ownedGe
                (fun loc he' => (hEge loc he').1) hnl.2 hsc_e hinl
              exact (PolyCalls.steps_anchored_of_noPrivRef (heapOk_vals s.ok) hsteps hnr hbdP hcl1).2
            · unfold PolyCalls.invokeNoPrivLeak at hnplc
              cases hex : node.expression with
              | invoke fn r args =>
                rw [hex] at hnplc
                cases fn with
                | var f =>
                  cases hd : deriv with
                  | none => rw [hd] at hnplc; cases hnplc
                  | some drv =>
                    rw [hd] at hnplc
                    simp only [Bool.and_eq_true] at hnplc
                    obtain ⟨⟨⟨hfn_link, hdc⟩, hops⟩, heffOk⟩ := hnplc
                    cases heff : ExpressionEffects.selectedAppEffect drv with
                    | none => rw [heff] at heffOk; cases heffOk
                    | some eff =>
                      rw [heff] at heffOk
                      simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
                      obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
                      have hsafe : SafePost (excOf G) (meaning G (claim drv).type)
                          (fun h' v => eff.noPrivLeakPost (ExpressionEffects.calleeOf (instantiate 0 ρm (claim drv).term)) s.h h' v)
                          s.n s.W s.h (instantiate 0 ρm (claim drv).term) := by
                        rcases Bool.or_eq_true_iff.mp htree with htree | hreq
                        · exact ExpressionEffects.selected_noPrivLeak_sound drv htree hops heff hcodes hsums
                            (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_m.symm ▸ href)
                        · exact PromiseCalls.requiresTree_noPrivLeak_sound hcodes hsums drv hreq heff
                            (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_m.symm ▸ href)
                      rw [hterm] at hsafe
                      have hpost := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn (hinst_m.symm ▸ hsteps) hv
                      have hcallee : ExpressionEffects.calleeOf (instantiate 0 ρm node.expression) = ρ f := by
                        rw [hinst_m, hex]; simp [ExpressionEffects.calleeOf, instantiate]
                      rw [hcallee] at hpost
                      obtain ⟨⟨s', origPos⟩, hmem, hpred⟩ := List.any_eq_true.mp hfn_link
                      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                      obtain ⟨rfl, hop_own⟩ := hpred
                      have hrf : ρ s' = envOf L d origPos := hst.links.1 s' origPos hmem
                      have hnoPriv_f : CallEffects.NoPrivRef (fun m => PrivE m ∨ hst.owned m ∨ Extra m) (ρ s') := by
                        rw [hrf]
                        exact noPrivRef_union (hnl.2 origPos hop_own)
                          (refsOk_noPrivRef_ge hok₀ (hρ₀ origPos) (fun m hm => hm.elim (hst.ownedGe m) (fun he' => (hEge m he').1)))
                      exact hpost heffOk (fun m => PrivE m ∨ hst.owned m ∨ Extra m) hbdP hcl1 hnoPriv_f
                | _ => cases hnplc
              | _ => rw [hex] at hnplc; cases hnplc
          by_cases hcc_t : LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true
          · exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step (hconfCallKeep hcc_t))) hsame_end
          · exact ⟨hst.owned, fun _ h => h, hst.ownedGe,
              fun loc ho => Nat.lt_of_lt_of_le (hst.ownedLt loc ho) hlen_step,
              fun _ _ _ hfl => by
                simp only [Bool.or_eq_true] at hfl
                rcases hfl with (hp | ha) | hc
                · exact absurd hp hnot_pure
                · exact absurd ha hnot_arr
                · exact absurd hc hcc_t,
              fun hd0 hm0 => False.elim (hnot_dm ⟨hd0, hm0⟩),
              hst.interleaved.ownStep hownStep, hsame_end⟩

omit [Hashable ι] in
theorem checkOwnStep_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {S : List Nat} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : IndexedHeap} {v : Val} {k : Nat} {Priv : Nat → Prop}
    {sctx : SelfPolyCtx G W₀ ε.heap inputs L d sp}
    (hchk : PolyCalls.checkOwnStep G images codes sums inputs.length sp conf l node c stepK deriv = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : widthFn l = c.context.length)
    (hok₀ : HeapOk k₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context (ScopedCallbacks.maskScoped S ρ) s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε (ScopedCallbacks.maskScoped S ρ) s.h)
    (hS : ∀ x ∈ S, isVal (ρ x) = true ∧ Scoped 0 (ρ x))
    (hdisj_own : ScopedCallbacks.tmMentionsAny S 0 node.expression = false ∨
      (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h)
    (hpubEntry : ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (hst : SelfPolyState sctx l ρ s.h Priv)
    (harrKeep : LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?)
    (hconfCallKeep : LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?)
    (hv : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∃ owned',
      (∀ loc, hst.owned loc → owned' loc) ∧
      (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
      (∀ loc, owned' loc → loc < s'.h.length) ∧
      (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
        owned' loc) ∧
      (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
        ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        owned' s'.h ∧
      ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h := by
  have hkeptPub_old : ∀ x acc loc,
      PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders x acc = true →
      CallEffects.reachMem acc ρ s.h x loc = true →
      ModuleOwnership.OldPublic W₀ ε.heap loc :=
    fun _ _ _ hk hrm => interleaved_keptReach_oldPublic hok₀ hρ₀ hpubEntry hst.links hst.interleaved hk hrm
  have hkeptPub_mod : ∀ x acc loc,
      PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders x acc = true →
      CallEffects.reachMem acc ρ s.h x loc = true →
      isConfined s.W loc = false :=
    fun x acc loc hk hrm => ModuleOwnership.oldPublic_not_isConfined hroles (hkeptPub_old x acc loc hk hrm)
  have hval_lt : ∀ i < c.context.length, isVal (ρ i) = true := fun i hi => by
    cases hsi : S.contains i with
    | true => exact (hS i (List.contains_iff_mem.mp hsi)).1
    | false =>
      have hm := he.2 i _ (List.getElem?_eq_getElem hi)
      rw [ScopedCallbacks.maskScoped_not_mem hsi] at hm
      exact ObjectMerge.meaning_isVal hm
  have hlen_step : s.h.length ≤ s'.h.length := steps_length_le_poly hsteps
  have hpack_add :
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s'.h →
      (∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h) →
      ∃ owned',
        (∀ loc, hst.owned loc → owned' loc) ∧
        (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
        (∀ loc, owned' loc → loc < s'.h.length) ∧
        (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
          ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
           LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
           LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
          owned' loc) ∧
        (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
          ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
        CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
          (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
          owned' s'.h ∧
        ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h :=
    fun hint hsame =>
      ⟨fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length),
       fun _ => .inl,
       fun loc h => h.elim (hst.ownedGe loc) (fun h1 => Nat.le_trans hm₀ h1.1),
       fun loc h => h.elim (fun ho => Nat.lt_of_lt_of_le (hst.ownedLt loc ho) hlen_step) (fun h1 => h1.2),
       fun _ h1 h2 _ => .inr ⟨h1, h2⟩,
       fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩,
       hint, hsame⟩
  unfold PolyCalls.checkOwnStep at hchk
  dsimp only at hchk
  -- Branch 1: Pure / allocating (`Purity.inspectTerm`)
  split at hchk
  · rename_i hpure
    simp only [Bool.and_eq_true] at hpure
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      LocalConfinement.inspect_instantiate_vals (d := 0) hpure.1 (by simpa using hpure.2) hval_lt
    have hpref : s.h.IsPrefix s'.h :=
      inspect_steps_prefix_poly hsteps hinst (Confinement.heapVals_of_indexed s)
    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := fun loc hlt _ => by
      obtain ⟨ts, hts⟩ := hpref; rw [← hts, List.getElem?_append_left hlt]
    exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
      (boundsSame_of_prefix hpref hle_n hwext hρ₀ hchk hst.boundsSame)
  -- Branch 2: Confined array element write (`isConfArrElemWrite`)
  · rename_i hnot_pure
    have hnm : ScopedCallbacks.tmMentionsAny S 0 node.expression = false :=
      hdisj_own.resolve_right hnot_pure
    split at hchk
    · rename_i harr
      have hkeep := harrKeep harr
      exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
        (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hchk)
    -- Remaining branches: match `node.expression`
    · rename_i hnot_arr
      -- Now match `node.expression` for Case 2 (`.writeAt f (.var x) (.var y)`) vs fallback
      by_cases h_is_wa : ∃ f x y, node.expression = .writeAt f (.var x) (.var y)
      · obtain ⟨f, x, y, hexpr⟩ := h_is_wa
        rw [hexpr] at hchk hsteps href hnm
        simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hnm
        obtain ⟨hx_ns, hy_ns⟩ := hnm
        dsimp only at hchk
        split at hchk
        · rename_i hxy
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨hx_lt, hy_lt⟩ := hxy
          have hx_v : isVal (ρ x) = true := hval_lt x hx_lt
          have hy_v : isVal (ρ y) = true := hval_lt y hy_lt
          have hty_x_real : meaning G (c.context[x]) s.n s.W (ρ x) := by
            have h1 := he.2 x _ (List.getElem?_eq_getElem hx_lt)
            simp only [Nat.sub_zero] at hx_ns
            rwa [ScopedCallbacks.maskScoped_not_mem hx_ns] at h1
          have hty_y_real : meaning G (c.context[y]) s.n s.W (ρ y) := by
            have h1 := he.2 y _ (List.getElem?_eq_getElem hy_lt)
            simp only [Nat.sub_zero] at hy_ns
            rwa [ScopedCallbacks.maskScoped_not_mem hy_ns] at h1
          have hsn_pos : 0 < s.n := Nat.lt_of_le_of_lt (Nat.zero_le k) hkn
          simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
          obtain ⟨fs, cd, oid, loc, hρx_eq, hlk, hloc_lt, hh'_eq, _⟩ := steps_writeAt_inv hx_v hy_v hv hsteps
          -- Case 2a: write to locally confined `owned` object
          split at hchk
          · rename_i h2a
            simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h2a
            obtain ⟨⟨hf_ne, hx_own⟩, hbounds_ok⟩ := h2a
            have hloc_priv : Priv loc := hcf.2.2.1 x hx_own loc (by
              simp only [Footprints.fieldLocs, hρx_eq, fieldsOf, List.mem_map, List.mem_filter, bne_iff_ne]
              exact ⟨(f, loc), ⟨lookup_mem_pair hlk, hf_ne⟩, rfl⟩)
            have hkeep : ∀ m, m < s.h.length → ¬ Priv m → s'.h[m]? = s.h[m]? := fun m _ hnpm => by
              have hne : loc ≠ m := fun heq => hnpm (heq ▸ hloc_priv)
              rw [hh'_eq, List.getElem?_set_ne hne]
            exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
              (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hbounds_ok)
          -- Case 2b: direct write to entry-linked param field covered by `sp.pe.own`
          · split at hchk
            · rename_i h2b
              simp only [Bool.and_eq_true] at h2b
              obtain ⟨hany_ln, hpres_2b⟩ := h2b
              obtain ⟨⟨sx, origPos⟩, hln_mem, hpred_ln⟩ := List.any_eq_true.mp hany_ln
              simp only [Bool.and_eq_true, beq_iff_eq] at hpred_ln
              obtain ⟨hsx, hany_own⟩ := hpred_ln
              rw [hsx] at hln_mem
              obtain ⟨⟨R_o, ch_o⟩, hRo_mem, hRo_pred⟩ := List.any_eq_true.mp hany_own
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hRo_pred
              obtain ⟨hch_cond, hRo_match⟩ := hRo_pred
              cases R_o with
              | base r_o =>
                cases r_o with
                | field p fk =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRo_match
                  obtain ⟨hsep_p, hfk⟩ := hRo_match
                  rw [hfk] at hRo_mem
                  have hρx_entry : ρ x = envOf L d origPos := hst.links.1 x origPos hln_mem
                  have hself_p : Target.selfCallEnv sp.receiverless L d p = ρ x := by
                    rw [hρx_entry]
                    unfold PolyCalls.selfEntryPos at hsep_p
                    unfold Target.selfCallEnv
                    cases hr : sp.receiverless <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hsep_p ⊢
                    · cases hsep_p; rfl
                    · cases p with
                      | zero => cases hsep_p
                      | succ i => cases hsep_p; rfl
                  have hloc_lt0 : loc < ε.heap.length :=
                    refsOk_field_lt hok₀ (hρ₀ origPos) (by rw [← hρx_entry, hρx_eq]; exact hlk)
                  have hRo_mem_loc : (EffectRegion.base (.field p f)).mem (CallEffects.WorldPreds.ofWorld W₀)
                      (Target.selfCallEnv sp.receiverless L d) ε.heap loc = true := by
                    simp [EffectRegion.mem, Region.mem, hself_p, hρx_eq, fieldsOf, hlk]
                  have hown_ge : ch_o.le (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                    have hc_in : ch_o ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc :=
                      List.mem_map.mpr ⟨(.base (.field p f), ch_o), List.mem_filter.mpr ⟨hRo_mem, hRo_mem_loc⟩, rfl⟩
                    unfold EffectSpec.bnd
                    cases hcs : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc with
                    | nil => rw [hcs] at hc_in; cases hc_in
                    | cons d0 ds => exact le_maxChanges_of_mem_poly (by rwa [← hcs])
                  have hstep_spec : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hmem_xf : (EffectRegion.base (.field x f)).mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = true := by
                        simp [EffectRegion.mem, Region.mem, hρx_eq, fieldsOf, hlk]
                      have hb_m : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = .any := by
                        simp [EffectSpec.bnd, EffectSpec.cov, hmem_xf, CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb_m]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                      ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                    refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                      fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
                    · intro m u hlt0 hu
                      by_cases hml : m = loc
                      · subst hml
                        refine ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], ?_⟩
                        rcases hch_cond with ⟨rfl, _⟩ | ⟨⟨rfl, hfi⟩, hiy⟩
                        · cases hm : sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m <;>
                            simp [hm, Change.le, Change.rank, Change.Holds] at hown_ge ⊢
                        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx_lt, Option.getD_some] at hfi
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hiy
                          have hsc : Footprints.ScalarStep u (ρ y) :=
                            PolyCalls.fieldIsInert_scalar hfi hiy hsn_pos s.ok (hρx_eq ▸ hty_x_real) hlk hu hty_y_real
                          exact Change.Holds.mono hown_ge (.inr hsc)
                      · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                    · intro m hlt1 hkp _ _ _
                      have hne : loc ≠ m := fun hml => by
                        subst hml; have hk := hkp hloc_lt0; rw [hk] at hown_ge
                        rcases hch_cond with ⟨rfl, _⟩ | ⟨⟨rfl, _⟩, _⟩ <;> cases hown_ge
                      rw [hh'_eq, List.getElem?_set_ne hne]
                    · intro PrivE Extra _ _ hPcov hnl1 hcl1 m _ hnot u hget
                      by_cases hml : m = loc
                      · subst hml
                        rw [hh'_eq, List.getElem?_set_self hloc_lt] at hget; cases hget
                        rcases hch_cond with ⟨rfl, hin_pub⟩ | ⟨⟨_, _⟩, hinert⟩
                        · rcases hin_pub with (hnc_sp | hinert) | hpubx
                          · rw [Bool.not_eq_true'] at hnc_sp; rw [hnc_sp] at hnl1; cases hnl1.1
                          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert
                            exact PolyCalls.isInertTy_noPrivRef hinert hty_y_real _
                          · have hx_mem : x ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpubx
                            have hne_pub : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
                            obtain ⟨hocl, hox⟩ := hold.1 hne_pub
                            have hop : ModuleOwnership.OldPublic W₀ ε.heap m :=
                              ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) (.field x f) rfl
                                (by simp [Region.mem, hρx_eq, fieldsOf, hlk])
                            have hnc0 : isConfined W₀ m = false := by
                              have := ModuleOwnership.oldPublic_not_isConfined hroles hop
                              rwa [isConfined_of_roles_eq hroles hop.1] at this
                            have hpe : PrivE m := Classical.byContradiction fun hnpE => by
                              have hbad := change_le_trans_poly hown_ge (hPcov m hop.1 hnpE hnc0)
                              cases hbad
                            exact False.elim (hnot (.inl hpe))
                        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert
                          exact PolyCalls.isInertTy_noPrivRef hinert hty_y_real _
                      · rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml)] at hget
                        have hlt1 : m < s.h.length := (List.getElem?_eq_some_iff.mp hget).1
                        have hnp1 := hcl1 m hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hget
                        intro z hz loc2 hdm hm2
                        rcases hm2 with h1 | (h2 | ⟨hge1, _⟩) | h3
                        · exact hnp1 z hz loc2 hdm (.inl h1)
                        · exact hnp1 z hz loc2 hdm (.inr (.inl h2))
                        · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok m hlt1 u hget z hz loc2 hdm)
                        · exact hnp1 z hz loc2 hdm (.inr (.inr h3))
                  exact hpack_add (hst.interleaved.ownStep hownStep)
                    (boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_2b hstep_spec hkeptPub_mod)
                | _ => simp at hRo_match
              | _ => simp at hRo_match
            -- Case 2c: write to module-confined `modOwned` object covered by `@state: any`
            · split at hchk
              · rename_i h2c
                simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true'] at h2c
                obtain ⟨⟨⟨⟨hx_mod, hnoCb⟩, hinert_y⟩, hms_own⟩, hpres_2c⟩ := h2c
                have hcf_x : ModuleOwnership.ConfinedOrFresh ε.heap.length W₀ (ρ x) := hst.links.2.1 x hx_mod
                have hown_ms : (EffectRegion.modState, Change.any) ∈ sp.pe.own.entries := by
                  obtain ⟨⟨R0, c0⟩, hm0, hp0⟩ := List.any_eq_true.mp hms_own
                  simp only [Bool.and_eq_true, beq_iff_eq] at hp0
                  obtain ⟨rfl, rfl⟩ := hp0; exact hm0
                have hown_bnd_ms : ∀ m, isConfined W₀ m = true →
                    sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m = .any := by
                  intro m hm
                  have hc_in : Change.any ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m :=
                    List.mem_map.mpr ⟨(.modState, .any), List.mem_filter.mpr ⟨hown_ms, hm⟩, rfl⟩
                  unfold EffectSpec.bnd
                  cases hcs : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m with
                  | nil => rw [hcs] at hc_in; cases hc_in
                  | cons d0 ds =>
                    have hle := le_maxChanges_of_mem_poly (c := .any) (cs := d0 :: ds) (by rwa [← hcs])
                    cases hmx : CallEffects.maxChanges (d0 :: ds) <;> simp [hmx, Change.le, Change.rank] at hle ⊢
                have hown_has_ms : sp.pe.own.hasModState = true := by
                  simp only [EffectSpec.hasModState]
                  exact List.any_eq_true.mpr ⟨(.modState, .any), hown_ms, by simp⟩
                have hloc_disj := hcf_x f loc (by rw [hρx_eq]; exact lookup_mem_pair hlk)
                have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                    ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                    (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                  refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                    fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
                  · intro m u hlt0 hu
                    by_cases hml : m = loc
                    · subst hml
                      rcases hloc_disj with hge0 | hconf0
                      · omega
                      · exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hown_bnd_ms m hconf0]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  · intro _ _ _ _ hms_f _
                    rw [hown_has_ms] at hms_f; cases hms_f
                  · intro PrivE Extra _ _ _ hnl1 hcl1 m _ hnot u hget
                    by_cases hml : m = loc
                    · subst hml
                      rw [hh'_eq, List.getElem?_set_self hloc_lt] at hget; cases hget
                      rcases hinert_y with hnc_sp | hinert_y
                      · rw [hnc_sp] at hnl1; cases hnl1.1
                      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert_y
                        exact PolyCalls.isInertTy_noPrivRef hinert_y hty_y_real _
                    · rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml)] at hget
                      have hlt1 : m < s.h.length := (List.getElem?_eq_some_iff.mp hget).1
                      have hnp1 := hcl1 m hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hget
                      intro z hz loc2 hdm hm2
                      rcases hm2 with h1 | (h2 | ⟨hge1, _⟩) | h3
                      · exact hnp1 z hz loc2 hdm (.inl h1)
                      · exact hnp1 z hz loc2 hdm (.inr (.inl h2))
                      · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok m hlt1 u hget z hz loc2 hdm)
                      · exact hnp1 z hz loc2 hdm (.inr (.inr h3))
                refine hpack_add (hst.interleaved.ownStep hownStep) ?_
                by_cases hlt0 : loc < ε.heap.length
                · have hconf0 : isConfined W₀ loc = true := hloc_disj.resolve_left (Nat.not_le.mpr hlt0)
                  have hms_holds : CallEffects.EffectSpec.modStateOnly.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hb : CallEffects.EffectSpec.modStateOnly.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ s.h m = .any := by
                        simp [EffectSpec.modStateOnly, EffectSpec.bnd, EffectSpec.cov, EffectRegion.mem,
                          CallEffects.WorldPreds.ofWorld, hconf0,
                          CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  exact boundsSame_of_totalSpec_mod hρ hroles hst.links hold hst.boundsSame hpres_2c
                    (fun _ _ => ⟨rfl, rfl⟩) hms_holds
                    (fun y acc m hk hrm => (hkeptPub_old y acc m hk hrm).2)
                · let wp_loc : CallEffects.WorldPreds := ⟨fun m => isConfined W₀ m || decide (m = loc), isFieldLoc W₀⟩
                  have hms_holds : CallEffects.EffectSpec.modStateOnly.Holds wp_loc ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hb : CallEffects.EffectSpec.modStateOnly.bnd wp_loc ρ s.h m = .any := by
                        simp [wp_loc, EffectSpec.modStateOnly, EffectSpec.bnd, EffectSpec.cov, EffectRegion.mem,
                          CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  exact boundsSame_of_totalSpec_mod hρ hroles hst.links hold hst.boundsSame hpres_2c
                    (fun m hm => by
                      have hne : m ≠ loc := fun heq => hlt0 (heq ▸ hm)
                      exact ⟨by simp [wp_loc, hne], rfl⟩) hms_holds
                    (fun y acc m hk hrm => by
                      have hop := hkeptPub_old y acc m hk hrm
                      have hne : m ≠ loc := fun heq => hlt0 (heq ▸ hop.1)
                      simp [wp_loc, hop.2, hne])
              -- Case 2d: write to `maybeOwned` defaulted-param field covered by `sp.pe.own`
              · split at hchk
                · rename_i h2d
                  simp only [Bool.and_eq_true, bne_iff_ne] at h2d
                  obtain ⟨⟨hf_ne_sp, hmo_any⟩, hpres_2d⟩ := h2d
                  obtain ⟨⟨s0, origPos⟩, hmo_mem, hmo_pred⟩ := List.any_eq_true.mp hmo_any
                  simp only [Bool.and_eq_true, beq_iff_eq] at hmo_pred
                  obtain ⟨hs0_eq, hown_any_f⟩ := hmo_pred
                  rw [hs0_eq] at hmo_mem
                  obtain ⟨⟨Ro, co⟩, hRo_mem, hRo_pred⟩ := List.any_eq_true.mp hown_any_f
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hRo_pred
                  obtain ⟨hco_cond, hRo_match⟩ := hRo_pred
                  cases Ro with
                  | base rb =>
                    cases rb with
                    | field p fk =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hRo_match
                      obtain ⟨hsep_p, hfk_eq⟩ := hRo_match
                      rw [hfk_eq] at hRo_mem
                      have hstep_spec : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
                        refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                        by_cases hml : m = loc
                        · subst hml
                          have hmem_xf : (EffectRegion.base (.field x f)).mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = true := by
                            simp [EffectRegion.mem, Region.mem, hρx_eq, fieldsOf, hlk]
                          have hb_m : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = .any := by
                            simp [EffectSpec.bnd, EffectSpec.cov, hmem_xf, CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                          exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb_m]; trivial⟩
                        · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                      have hcl_2d : ∀ (PrivE Extra : Nat → Prop),
                          (∀ loc', PrivE loc' → loc' < ε.heap.length) →
                          (∀ loc', Extra loc' → ε.heap.length ≤ loc' ∧ loc' < s.h.length) →
                          (∀ loc', loc' < ε.heap.length → ¬ PrivE loc' → isConfined W₀ loc' = false →
                            (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc').le .scalar = true) →
                          (sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf L d j)) →
                          CallEffects.ClosedOutRef s.h (fun loc' => PrivE loc' ∨ hst.owned loc' ∨ Extra loc') →
                          CallEffects.ClosedOutRef s'.h (fun loc' => PrivE loc' ∨ (hst.owned loc' ∨ (s.h.length ≤ loc' ∧ loc' < s'.h.length)) ∨ Extra loc') := by
                        intro PrivE Extra _ _ _ hnl1 hcl1 m _ hnot u hget
                        by_cases hml : m = loc
                        · subst hml
                          rw [hh'_eq, List.getElem?_set_self hloc_lt] at hget; cases hget
                          rcases hco_cond with ⟨_, hnc_sp | hinert⟩ | ⟨⟨_, _⟩, hinert⟩
                          · rw [Bool.not_eq_true'] at hnc_sp; rw [hnc_sp] at hnl1; cases hnl1.1
                          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert
                            exact PolyCalls.isInertTy_noPrivRef hinert hty_y_real _
                          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert
                            exact PolyCalls.isInertTy_noPrivRef hinert hty_y_real _
                        · rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml)] at hget
                          have hlt1 : m < s.h.length := (List.getElem?_eq_some_iff.mp hget).1
                          have hnp1 := hcl1 m hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hget
                          intro z hz loc2 hdm hm2
                          rcases hm2 with h1 | (h2 | ⟨hge1, _⟩) | h3
                          · exact hnp1 z hz loc2 hdm (.inl h1)
                          · exact hnp1 z hz loc2 hdm (.inr (.inl h2))
                          · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok m hlt1 u hget z hz loc2 hdm)
                          · exact hnp1 z hz loc2 hdm (.inr (.inr h3))
                      rcases hst.links.2.2 x origPos hmo_mem with hρx_entry | hρx_own
                      · -- Entry-linked branch (same as Case 2b)
                        have hself_p : Target.selfCallEnv sp.receiverless L d p = ρ x := by
                          rw [hρx_entry]; unfold Target.selfCallEnv; unfold PolyCalls.selfEntryPos at hsep_p
                          cases hr : sp.receiverless <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hsep_p ⊢
                          · cases hsep_p; rfl
                          · cases p with
                            | zero => cases hsep_p
                            | succ i => cases hsep_p; rfl
                        have hloc_lt0 : loc < ε.heap.length :=
                          refsOk_field_lt hok₀ (hρ₀ origPos) (by rw [← hρx_entry, hρx_eq]; exact hlk)
                        have hRo_mem_loc : (EffectRegion.base (.field p f)).mem (CallEffects.WorldPreds.ofWorld W₀)
                            (Target.selfCallEnv sp.receiverless L d) ε.heap loc = true := by
                          simp [EffectRegion.mem, Region.mem, hself_p, hρx_eq, fieldsOf, hlk]
                        have hown_ge : co.le (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                          have hc_in : co ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc :=
                            List.mem_map.mpr ⟨(.base (.field p f), co), List.mem_filter.mpr ⟨hRo_mem, hRo_mem_loc⟩, rfl⟩
                          unfold EffectSpec.bnd
                          cases hcs : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc with
                          | nil => rw [hcs] at hc_in; cases hc_in
                          | cons d0 ds => exact le_maxChanges_of_mem_poly (by rwa [← hcs])
                        have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                            ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                            (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                          refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                            fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, hcl_2d⟩
                          · intro m u hlt0 hu
                            by_cases hml : m = loc
                            · subst hml
                              refine ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], ?_⟩
                              rcases hco_cond with ⟨rfl, _⟩ | ⟨⟨rfl, hfi⟩, hiy⟩
                              · cases hm : sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m <;>
                                  simp [hm, Change.le, Change.rank, Change.Holds] at hown_ge ⊢
                              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx_lt, Option.getD_some] at hfi
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hiy
                                have hsc : Footprints.ScalarStep u (ρ y) :=
                                  PolyCalls.fieldIsInert_scalar hfi hiy hsn_pos s.ok (hρx_eq ▸ hty_x_real) hlk hu hty_y_real
                                exact Change.Holds.mono hown_ge (.inr hsc)
                            · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                          · intro m hlt1 hkp _ _ _
                            have hne : loc ≠ m := fun hml => by
                              subst hml; have hk := hkp hloc_lt0; rw [hk] at hown_ge
                              rcases hco_cond with ⟨rfl, _⟩ | ⟨⟨rfl, _⟩, _⟩ <;> cases hown_ge
                            rw [hh'_eq, List.getElem?_set_ne hne]
                        exact hpack_add (hst.interleaved.ownStep hownStep)
                          (boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_2d hstep_spec hkeptPub_mod)
                      · -- Fresh owned branch (same as Case 2a)
                        have hloc_own : hst.owned loc := hρx_own loc (by
                          simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter]
                          exact ⟨(f, loc), ⟨by rw [hρx_eq]; exact lookup_mem_pair hlk, by simp [hf_ne_sp]⟩, rfl⟩)
                        have hloc_ge0 : ε.heap.length ≤ loc := hst.ownedGe loc hloc_own
                        have hownStep : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                            ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                            (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                          refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                            fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, hcl_2d⟩
                          · intro m u hlt0 hu
                            have hne : loc ≠ m := by omega
                            exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne hne, hu], Change.Holds.refl _ _ _⟩
                          · intro m _ _ _ _ hno
                            have hne : loc ≠ m := fun hml => hno (hml ▸ hloc_own)
                            rw [hh'_eq, List.getElem?_set_ne hne]
                        exact hpack_add (hst.interleaved.ownStep hownStep)
                          (boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_2d hstep_spec hkeptPub_mod)
                    | _ => simp at hRo_match
                  | _ => simp at hRo_match
                · cases hchk
        · cases hchk
      · have hfb_eq : (match node.expression with
            | .writeAt f (.var x) (.var y) =>
              if x < c.context.length && y < c.context.length then
                if f != CallArguments.arraySpineField && (conf.at l).owned.contains x &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt =>
                        B_jAt.entries.all fun (R, _) =>
                          PolyCalls.regionReadsNoHeap R ||
                          match R with
                          | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                          | _ => false) then true
                else if (sp.links.at l).links.any (fun (s, origPos) =>
                    s == x &&
                    sp.pe.own.entries.any (fun (R, ch) =>
                      ((ch == .any && (!sp.pe.ownConfined || PolyCalls.isInertTy G (c.context.getD y []) || (conf.at l).publicSlots.contains x)) ||
                       (ch == .scalar && PolyCalls.fieldIsInert G (c.context.getD x []) f && PolyCalls.isInertTy G (c.context.getD y []))) &&
                      match R with
                      | .base (.field p fk) => PolyCalls.selfEntryPos sp.receiverless p == some origPos && fk == f
                      | _ => false)) &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt => PolyCalls.specPreservesSame ⟨[(.base (.field x f), .any)], .keep⟩ B_jAt (fun x => (conf.at l).publicSlots.contains x)
                          (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders)) then true
                else if (sp.links.at l).modOwned.contains x && sp.isBeforeCb l &&
                    (!sp.pe.ownConfined || PolyCalls.isInertTy G (c.context.getD y [])) &&
                    sp.pe.own.entries.any (fun (R, ch) => ch == .any && R == .modState) &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt => PolyCalls.specPreservesSame CallEffects.EffectSpec.modStateOnly B_jAt (fun x => (conf.at l).publicSlots.contains x)
                          (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders)) then true
                else if f != CallArguments.arraySpineField &&
                    (sp.links.at l).maybeOwned.any (fun (s, origPos) =>
                      s == x &&
                      sp.pe.own.entries.any (fun (R, ch) =>
                        ((ch == .any && (!sp.pe.ownConfined || PolyCalls.isInertTy G (c.context.getD y []))) ||
                         (ch == .scalar && PolyCalls.fieldIsInert G (c.context.getD x []) f && PolyCalls.isInertTy G (c.context.getD y []))) &&
                        match R with
                        | .base (.field p fk) => PolyCalls.selfEntryPos sp.receiverless p == some origPos && fk == f
                        | _ => false)) &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt => PolyCalls.specPreservesSame ⟨[(.base (.field x f), .any)], .keep⟩ B_jAt (fun x => (conf.at l).publicSlots.contains x)
                          (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders)) then true
                else false
              else false
            | _ =>
              if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
                  (sp.pe.bounds.all fun B_j =>
                    PolyCalls.specReadsNoHeap B_j ||
                    match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                    | none => false
                    | some B_jAt =>
                      B_jAt.entries.all fun (R, _) =>
                        PolyCalls.regionReadsNoHeap R ||
                        match R with
                        | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                        | _ => false) then true
              else
                match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
                      PolyCalls.mapSelfOwn sp l with
                | some callSpec, some ownAtNode =>
                  let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
                  let maybeOwn := PolyCalls.isMaybeOwnedCovered sp l inputs.length conf.modHolders
                  let callWidened := PolyCalls.widenPublicNonKeep (conf.at l) callSpec
                  (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub maybeOwn
                      (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
                   PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn
                      (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders)) &&
                  (!sp.pe.ownConfined ||
                   (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub &&
                     (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callWidened ownAtNode entryPub maybeOwn
                         (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
                      PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callWidened) ownAtNode entryPub maybeOwn
                         (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders))) ||
                   ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                    (PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression ||
                     PolyCalls.invokeNoPrivLeak G images codes sums c node stepK deriv (sp.links.at l).links sp inputs.length))) &&
                  (sp.pe.bounds.all fun B_j =>
                    PolyCalls.specReadsNoHeap B_j ||
                    match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                    | none => false
                    | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x)
                        (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders))
                | _, _ => false) =
            (if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
                (sp.pe.bounds.all fun B_j =>
                  PolyCalls.specReadsNoHeap B_j ||
                  match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                  | none => false
                  | some B_jAt =>
                    B_jAt.entries.all fun (R, _) =>
                      PolyCalls.regionReadsNoHeap R ||
                      match R with
                      | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                      | _ => false) then true
             else
               match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
                     PolyCalls.mapSelfOwn sp l with
               | some callSpec, some ownAtNode =>
                 let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
                 let maybeOwn := PolyCalls.isMaybeOwnedCovered sp l inputs.length conf.modHolders
                 let callWidened := PolyCalls.widenPublicNonKeep (conf.at l) callSpec
                 (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub maybeOwn
                     (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
                  PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn
                     (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders)) &&
                 (!sp.pe.ownConfined ||
                  (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub &&
                    (PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callWidened ownAtNode entryPub maybeOwn
                        (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders) ||
                     PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) (PolyCalls.canonEffectSpec (sp.links.at l) callWidened) ownAtNode entryPub maybeOwn
                        (PolyCalls.isKeptPublicRegion sp l inputs.length conf.modHolders))) ||
                  ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                   (PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression ||
                    PolyCalls.invokeNoPrivLeak G images codes sums c node stepK deriv (sp.links.at l).links sp inputs.length))) &&
                 (sp.pe.bounds.all fun B_j =>
                   PolyCalls.specReadsNoHeap B_j ||
                   match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                   | none => false
                   | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x)
                       (PolyCalls.isKeptPublicReach sp l inputs.length conf.modHolders))
               | _, _ => false) := by
          cases hex : node.expression with
          | writeAt f a b =>
            cases a with
            | var x =>
              cases b with
              | var y => exact absurd ⟨f, x, y, hex⟩ h_is_wa
              | _ => rfl
            | _ => rfl
          | _ => rfl
        exact checkOwnStep_fallback_sound hcodes hsums hwl hok₀ hρ₀ he hkS hρ href hm₀ hroles
          hcf hold hpubEntry hst hconfCallKeep hv hsteps hkn hnot_pure hnm hnot_arr (hfb_eq ▸ hchk)

omit [DecidableEq ι] [Hashable ι] in
/-- Masking scoped callback slots cannot add locations to `CallEffects.reachMem`. -/
theorem reachMem_maskScoped_imp {S : List Nat} {ρ : Env} {h : Heap}
    {x loc : Nat} {acc : List CallEffects.AccPath}
    (hm : CallEffects.reachMem acc (ScopedCallbacks.maskScoped S ρ) h x loc = true) :
    CallEffects.reachMem acc ρ h x loc = true := by
  by_cases hS : S.contains x = true
  · have hloop : ∀ oid, CallEffects.reachMem acc (fun y => if y == x then ScopedCallbacks.loopFnAt oid else ρ y) h x loc = false := by
      intro oid
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [CallEffects.reachMem, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at htrue
      obtain ⟨e, _, u, hu, hloc⟩ := htrue
      have hfold_nil : ∀ p : List String,
          p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h step)) [] = [] := by
        intro p; induction p with | nil => rfl | cons s ps ih => exact ih
      have hstep_loop : ∀ s, CallEffects.stepVal h s (ScopedCallbacks.loopFnAt oid) = [] := by
        intro s
        simp [CallEffects.stepVal, ScopedCallbacks.loopFnAt, Footprints.spineCells,
          Footprints.entriesAt, Footprints.fieldsOf, HeapKnowledge.descriptorSpine]
      cases hp : e.path with
      | nil =>
        simp only [CallEffects.reachVals, hp, List.foldl_nil, List.mem_singleton] at hu
        subst hu
        simp [CallEffects.accEntryLocs, ScopedCallbacks.loopFnAt, Footprints.spineCells,
          Footprints.entriesAt, Footprints.fieldsOf, HeapKnowledge.descriptorSpine] at hloc
      | cons s ps =>
        simp only [CallEffects.reachVals, hp, List.foldl_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hstep_loop s, hfold_nil ps, List.not_mem_nil] at hu
    cases hv : ρ x with
    | objAt fs cc oid =>
      cases cc with
      | absent =>
        have heq : ScopedCallbacks.maskScoped S ρ x = ρ x := by
          simp only [ScopedCallbacks.maskScoped, hS, ↓reduceIte, hv, ScopedCallbacks.maskVal]
        simpa only [CallEffects.reachMem, heq] using hm
      | _ =>
        have heq : ScopedCallbacks.maskScoped S ρ x = ScopedCallbacks.loopFnAt oid := by
          simp only [ScopedCallbacks.maskScoped, hS, ↓reduceIte, hv, ScopedCallbacks.maskVal]
        have hfalse := hloop oid
        simp only [CallEffects.reachMem, beq_self_eq_true, ↓reduceIte] at hfalse
        simp only [CallEffects.reachMem, heq] at hm
        rw [hfalse] at hm; cases hm
    | _ =>
      have heq : ScopedCallbacks.maskScoped S ρ x = ρ x := by
        simp only [ScopedCallbacks.maskScoped, hS, ↓reduceIte, hv, ScopedCallbacks.maskVal]
      simpa only [CallEffects.reachMem, heq] using hm
  · have hsf : S.contains x = false := Bool.eq_false_iff.mpr hS
    have heq := ScopedCallbacks.maskScoped_not_mem (ρ := ρ) hsf
    simpa only [CallEffects.reachMem, heq] using hm

omit [Hashable ι] in
/-- Soundness of `FrameSpec.modSpec` extended with entry-public `keptReaches` at a
`conf.modOutsideNodes` call site (even when `publicSlots` and `directPathsAt` are empty). -/
theorem checkNode_sound_directPublic_mod_kept {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : LocalConfinement.Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    {keptReaches : List (Nat × List CallEffects.AccPath)}
    (hchk : LocalConfinement.checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : LocalConfinement.DirectPublicAt conf l ρ W₀ h₀)
    (hmcl : LocalConfinement.ModClosureAt conf l ρ s.W s.h)
    (hkept : ∀ x acc loc, (x, acc) ∈ keptReaches →
      CallEffects.reachMem acc ρ s.h x loc = true → ModuleOwnership.OldPublic W₀ h₀ loc)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l) [] [] keptReaches).SupportedIn
        stepK ρ s.h s'.h := by
  let pre := conf.at l
  simp only [LocalConfinement.checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, ⟨⟨hpathsOk, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  intro sp hmem
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    have hsn2 : 2 ≤ s.n := by omega
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
    rcases hmodOk with hno | ⟨_, hall⟩
    · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hms : LocalConfinement.modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
        have h1 := List.all_eq_true.mp hall (l, sp) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      obtain ⟨hwf, hsp⟩ := LocalConfinement.modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
      have hdpaths_ok : ∀ x p, (x, p) ∈ conf.directPathsAt l → ∀ u,
          HeapKnowledge.readPath s.h (ρ x) p = some u → ModuleOwnership.DirectOldPublic W₀ h₀ u := by
        intro x p hxp u hrp
        have hne_dp : conf.directPathsAt l ≠ [] := fun h => by rw [h] at hxp; cases hxp
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hpathsOk
        rcases hpathsOk with hemp | ⟨_, hallp⟩
        · exact absurd hemp hne_dp
        · have h1 := hallp (x, p) hxp
          simp only [decide_eq_true_eq, List.contains_iff_mem] at h1
          obtain ⟨⟨⟨_, hxdir⟩, hplen⟩, hst⟩ := h1
          have hne_dir : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hxdir; cases hxdir
          obtain ⟨hcl₀, hdir⟩ := hdirAt hne_dir
          exact LocalConfinement.stablePath_directOldPublic hok₀ hle hwext he hcl₀ (hdir x hxdir) hplen (.inr hsn2) hst hrp
      intro q hq T hT
      exact Confinement.specKeepsFootprint_supported_gen_kept hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun x r loc hpx hr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
        (fun x acc loc hpx _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
        (fun x r r' loc hpx hr hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun x acc r' loc hpx hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        hq
        (fun r loc hdr _ hm =>
          ModuleOwnership.oldPublic_not_isConfined hroles (LocalConfinement.oldPublic_of_directPublicRegion hdpaths_ok hdr hm))
        (fun r r' loc hdr hlr _ hm => by
          have hlt0 := (LocalConfinement.oldPublic_of_directPublicRegion hdpaths_ok hdr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun _ _ _ h => by simp at h)
        (fun r _ h => by cases r with | spine _ p => cases p <;> simp [publicSpinesRegion] at h | path _ p _ => cases p <;> simp [publicSpinesRegion] at h | _ => simp [publicSpinesRegion] at h)
        (fun x acc loc hxk _ hm =>
          ModuleOwnership.oldPublic_not_isConfined hroles (hkept x acc loc hxk hm))
        (fun x acc r' loc hxk hlr _ hm => by
          have hlt0 := (hkept x acc loc hxk hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))

end SelfPolySteps


end Verification.TolerantFrames
