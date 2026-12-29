module

public import Verification.Verifier.Programs.EffectSpecCheck.Checker

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

section Check
variable {ι : Type} [DecidableEq ι]

/-! ## Soundness of `checkNode` -/

theorem steps_len_le : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → h.length ≤ h'.length
  | 0, _, _, _, _, .refl => Nat.le_refl _
  | _ + 1, _, _, _, _, .next hs hrest => Nat.le_trans (Footprints.step_length_le hs) (steps_len_le hrest)

theorem steps_val_eq : ∀ {k : Nat} {h h' : Heap} {u v : Tm},
    isVal u = true → Steps k h u h' v → h' = h ∧ v = u
  | 0, _, _, _, _, _, .refl => ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, hu, .next hs _ => absurd hs (value_no_step hu)

theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh =>
    let ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
    hpref.trans (inspect_steps_prefix hrest hp' (Confinement.step_heapVals hs hh))

theorem post_nil_of_prefix {ρ : Env} {h h' : Heap} (hp : h.IsPrefix h') :
    Post [] ρ h h' := by
  obtain ⟨xs, rfl⟩ := hp
  refine ⟨by simp, fun l v hv => ?_⟩
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  exact ⟨v, by rw [List.getElem?_append_left hlt]; exact hv, .inl rfl⟩

theorem throw_no_val : ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact throw_no_val hrest hv

theorem throw_inspect_prefix : ∀ {k : Nat} {h h' : Heap} {a t' : Tm},
    Steps k h (.throw a) h' t' → Purity.inspectTerm a = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh => by
    cases hs with
    | throwC hs1 =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs1 hp hh
      exact hpref.trans (throw_inspect_prefix hrest hp' (Confinement.step_heapVals hs1 hh))

private theorem val_not_raises {v e : Tm} (hv : isVal v = true) (hr : Raises v e) : False := by
  cases v <;> cases hr <;> simp [isVal] at hv

theorem writeCell_no_raises {k : Nat} {h h' : Heap} {c u t' e : Tm} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hst : Steps k h (.writeAt cellKey c u) h' t') (hraise : Raises t' e) : False := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl =>
      cases hraise with
      | writeC1 hr => exact val_not_raises hc hr
      | writeC2 _ hr => exact val_not_raises hu hr
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        cases hrest with
        | refl => cases hraise
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-- Every location in `R` at `initial` has `spec.bnd wp entry initial l = .keep`
when `specKeepsEntry spec R = true`. -/
private theorem specKeepsEntry_bnd {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry) (hwp : wp.FieldOk W₀)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {R : EffectRegion} (hwfR : R.wf = true) (hk : specKeepsEntry spec R = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : R.mem wp entry initial l = true) :
    spec.bnd wp entry initial l = .keep := by
  simp only [specKeepsEntry, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, e₀, he₀, rfl, hk₀⟩, hall⟩ := hk
  have hmem_c : Change.keep ∈ spec.cov wp entry initial l :=
    List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hm⟩, hk₀⟩
  have hall_k : ∀ c ∈ spec.cov wp entry initial l, c = .keep := by
    intro c hc
    obtain ⟨R', he', hm'⟩ : ∃ R', (R', c) ∈ spec.entries ∧ R'.mem wp entry initial l = true := by
      simpa [EffectSpec.cov] using hc
    rcases hall (R', c) he' with rfl | hdisj
    · rfl
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c) he'
      exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwp hwf' hwfR hdisj hlt₀ hm' hm)
  unfold EffectSpec.bnd
  cases hc : spec.cov wp entry initial l with
  | nil => rw [hc] at hmem_c; cases hmem_c
  | cons x xs =>
    have hle : (maxChanges (x :: xs)).le .keep = true :=
      maxChanges_le_of_all fun c hcm => by
        rw [hall_k c (by rw [hc]; exact hcm)]; rfl
    cases hm' : maxChanges (x :: xs) with
    | keep => exact hm'
    | _ => rw [hm'] at hle; cases hle

/-- Pointwise bound entailment for `specCoversHeap`. -/
private theorem covers_bnd_le {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    {s₁ s₂ : CallEffects.EffectSpec} (hwf₁ : s₁.wf = true) (hwf₂ : s₂.wf = true)
    (hcov : specCoversHeap s₁ s₂ = true) {l : Nat} (hlt₀ : l < initial.length) :
    (s₁.bnd wp entry initial l).le (s₂.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  simp only [specCoversHeap, Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with rfl | hcov
  · cases s₁.bnd wp entry initial l <;> rfl
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hcov
  have bnd2_ge_of_all : ∀ (c : Change), c.le s₂.dflt = true →
      (∀ e₂ ∈ s₂.entries, e₂.1.mem wp entry initial l = true → c.le e₂.2 = true) →
      c.le (s₂.bnd wp entry initial l) = true := by
    intro c hcd hall
    unfold EffectSpec.bnd
    cases hc2 : s₂.cov wp entry initial l with
    | nil => exact hcd
    | cons d ds =>
      have hdMem : d ∈ s₂.cov wp entry initial l := by rw [hc2]; exact .head _
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hdMem
      obtain ⟨he₂s, hm₂⟩ := List.mem_filter.mp he₂
      exact change_le_trans_local (hall e₂ he₂s hm₂) (maxChanges_ge_mem (.head _))
  unfold EffectSpec.bnd
  cases hc1 : s₁.cov wp entry initial l with
  | nil =>
    refine bnd2_ge_of_all s₁.dflt hdflt fun e₂ he₂ hm₂ => ?_
    have h2e := List.all_eq_true.mp h2 e₂ he₂
    simp only [Bool.or_eq_true, List.any_eq_true] at h2e
    rcases h2e with hdle | ⟨e₁, he₁, hsub⟩
    · exact hdle
    · have hm₁ := effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub hlt₀ hm₂
      have hmem₁ : e₁.2 ∈ s₁.cov wp entry initial l :=
        List.mem_map.mpr ⟨e₁, List.mem_filter.mpr ⟨he₁, hm₁⟩, rfl⟩
      rw [hc1] at hmem₁; cases hmem₁
  | cons c cs =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hdMem : d ∈ s₁.cov wp entry initial l := by rw [hc1]; exact hd
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hdMem
    obtain ⟨he₁s, hm₁⟩ := List.mem_filter.mp he₁
    have h1e := List.all_eq_true.mp h1 e₁ he₁s
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h1e
    rcases h1e with ⟨e₂, he₂, hsub, hle⟩ | ⟨hdle, hall⟩
    · have hm₂ := effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub hlt₀ hm₁
      have hmem₂ : e₂.2 ∈ s₂.cov wp entry initial l :=
        List.mem_map.mpr ⟨e₂, List.mem_filter.mpr ⟨he₂, hm₂⟩, rfl⟩
      cases hc2 : s₂.cov wp entry initial l with
      | nil => rw [hc2] at hmem₂; cases hmem₂
      | cons x xs =>
        rw [hc2] at hmem₂
        exact change_le_trans_local hle (maxChanges_ge_mem hmem₂)
    · refine bnd2_ge_of_all e₁.2 hdle fun e₂ he₂ hm₂ => ?_
      rcases hall e₂ he₂ with hle | hdisj
      · exact hle
      · have hwf₁' : e₁.1.wf = true := List.all_eq_true.mp hwf₁ e₁ he₁s
        have hwf₂' : e₂.1.wf = true := List.all_eq_true.mp hwf₂ e₂ he₂
        exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwp hwf₁' hwf₂' hdisj hlt₀ hm₁ hm₂)

/-- Composing `spec.Holds (WorldPreds.ofWorld W₀) entry initial h` with a callee's renamed
`rsp.Holds wp₂ entry h h'` when `specCoversHeap rsp spec = true`, every entry of `rsp`
satisfies `specStableEntry`, and `modLoc₂` agrees with `isConfined W₀` on `initial`. -/
private theorem readPath_eq_of_purePrefix {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap}
    (hok₀ : HeapOk n₀ W₀ initial)
    (hpp : ∀ loc < initial.length, ∀ role, roleAt W₀ loc = some role →
      (role.kind = .field ∨ role.kind = .cell) → h[loc]? = initial[loc]?) :
    ∀ {p : List String}, p.all (fun f => PropKey.str f != arraySpineKey) = true →
    ∀ {v : Val}, RefsOk W₀ v → HeapKnowledge.readPath h v p = HeapKnowledge.readPath initial v p
  | [], _, _, _ => rfl
  | f :: rest, hnsp, v, hv => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hnsp
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hsr : SlotRole (.str f) (roleAt W₀ loc) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        cases hrl : roleAt W₀ loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hlt : loc < initial.length := by
            have := roleAt_lt hrl
            have hlen : initial.length = (entries W₀).length := by simpa using hok₀.1.1
            omega
          have hk : role.kind = .field ∨ role.kind = .cell := by
            cases role with
            | mk base o =>
              cases base with
              | field _ => exact .inl rfl
              | cell _ => exact .inr rfl
              | spine sf =>
                cases sf with
                | array => exact absurd hsr hnsp.1
                | view _ _ _ => cases hsr
              | elem | identity => cases hsr
          obtain ⟨u, hu, -, hru⟩ := hok₀.2 loc role hrl
          simp only [hpp loc hlt role hrl hk, hu]
          exact readPath_eq_of_purePrefix hok₀ hpp hnsp.2 hru
    | _ => rfl

private theorem readPath_eq_of_specStablePath {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat}
    {purePref : Bool} {p : List String} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true) (hprior : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hpure : purePref = true → ∀ loc < initial.length, ∀ role, roleAt W₀ loc = some role →
      (role.kind = .field ∨ role.kind = .cell) → h[loc]? = initial[loc]?)
    (hst : specStablePath spec pub inWidth purePref x p = true) :
    HeapKnowledge.readPath h (entry x) p = HeapKnowledge.readPath initial (entry x) p := by
  simp only [specStablePath, Bool.or_eq_true, Bool.and_eq_true] at hst
  rcases hst with ⟨hpp, hnsp⟩ | hkp
  · exact readPath_eq_of_purePrefix hok₀ (hpure hpp) hnsp (hρ₀ x)
  · exact readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hkp

theorem spec_compose_spec {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {initial h h' : Heap}
    {wp₂ : WorldPreds} {entry : Env} {pub : Option (List Nat)} {inWidth : Nat}
    {spinesExt : Bool} {purePref : Bool}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hmod : ∀ l < initial.length, wp₂.modLoc l = isConfined W₀ l ∧ wp₂.fieldLoc l = isFieldLoc W₀ l)
    (hsep : spinesExt = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true)
    (hpure : purePref = true → ∀ loc < initial.length, ∀ role, roleAt W₀ loc = some role →
      (role.kind = .field ∨ role.kind = .cell) → h[loc]? = initial[loc]?)
    {spec rsp : CallEffects.EffectSpec} (hwf : spec.wf = true) (hwfR : rsp.wf = true)
    (hcov : specCoversHeap rsp spec = true)
    (hstable : rsp.entries.all (fun (r, _) => specStableEntry spec pub inWidth rsp.dflt spinesExt purePref r) = true)
    (hprior : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hstepLen : h.length ≤ h'.length)
    (hstep : ∀ l < initial.length, ∀ u, h[l]? = some u →
      ∃ w, h'[l]? = some w ∧ (rsp.bnd wp₂ entry h l).Holds h.length u w) :
    spec.Holds (WorldPreds.ofWorld W₀) entry initial h' := by
  have hmem_rel : ∀ e ∈ rsp.entries, ∀ l < initial.length,
      (e.1.mem wp₂ entry h l = e.1.mem (WorldPreds.ofWorld W₀) entry initial l) ∨
      (rsp.dflt = .keep ∧ (e.1.mem wp₂ entry h l = true → e.1.mem (WorldPreds.ofWorld W₀) entry initial l = true)) := by
    intro ⟨R, δ⟩ hmem l hlt₀
    have hs := List.all_eq_true.mp hstable (R, δ) hmem
    have hwfE : R.wf = true := List.all_eq_true.mp hwfR (R, δ) hmem
    have hltH : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
    cases R with
    | modState =>
      exact .inl (by simp [EffectRegion.mem, WorldPreds.ofWorld, (hmod l hlt₀).1])
    | fields =>
      exact .inl (by simp [EffectRegion.mem, WorldPreds.ofWorld, (hmod l hlt₀).2])
    | reach x acc =>
      simp only [specStableEntry] at hs
      exact .inl (EffectSpec.reach_stable hok₀ hρ₀ hwfE
        (fun l' hlt' hm' => specKeepsEntry_bnd hok₀ hρ₀ (WorldPreds.fieldOk_ofWorld W₀) hwf hwfE hs hlt' hm') hprior l)
    | base r =>
      cases r with
      | field _ _ | fields _ => exact .inl rfl
      | all => exact .inl (by simp [EffectRegion.mem, Region.mem, hlt₀, hltH])
      | cls c =>
        left
        obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
        obtain ⟨v1, hv1⟩ : ∃ v1, h[l]? = some v1 := ⟨h[l]'hltH, List.getElem?_eq_getElem hltH⟩
        have hlenW : initial.length = (entries W₀).length := by simpa using hok₀.1.1
        have hr0_ex : ∃ r0, roleAt W₀ l = some r0 :=
          ⟨(roles W₀)[l]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
        obtain ⟨r0, hr0⟩ := hr0_ex
        have hr1 : roleAt W l = some r0 := hroles l r0 hr0
        obtain ⟨u0, hu0, hsh0, -⟩ := hok₀.2 l r0 hr0
        rw [hv0] at hu0; cases hu0
        obtain ⟨u1, hu1, hsh1, -⟩ := hok.2 l r0 hr1
        rw [hv1] at hu1; cases hu1
        have hcat_eq : contentsCategory v1 = contentsCategory v0 := by
          cases hb : r0.base with
          | spine sf =>
            cases sf with
            | array =>
              rw [Cat, hb] at hsh0 hsh1
              obtain ⟨_, rfl⟩ := hsh0; obtain ⟨_, rfl⟩ := hsh1; rfl
            | view _ _ _ =>
              rw [Cat, hb] at hsh0 hsh1
              obtain ⟨_, rfl, -⟩ := hsh0; obtain ⟨_, rfl, -⟩ := hsh1; rfl
          | field _ | cell _ | elem =>
            rw [Cat, hb] at hsh0 hsh1
            cases v0 <;> cases v1 <;> simp [isSourceVal, contentsCategory] at hsh0 hsh1 ⊢
          | identity =>
            rw [Cat, hb] at hsh0 hsh1
            subst hsh0; subst hsh1; rfl
        simp [EffectRegion.mem, Region.mem, Selector.selects, hv0, hv1, hcat_eq]
      | allFields =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨hd, hse⟩ := hs
        right
        refine ⟨hd, fun hm => ?_⟩
        obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
        obtain ⟨v1, hv1⟩ : ∃ v1, h[l]? = some v1 := ⟨h[l]'hltH, List.getElem?_eq_getElem hltH⟩
        simp only [EffectRegion.mem, Region.mem, hv0, hv1,
          Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
        obtain ⟨hna1, hnsp1⟩ := hm
        have hlenW : initial.length = (entries W₀).length := by simpa using hok₀.1.1
        have hr0_ex : ∃ r0, roleAt W₀ l = some r0 :=
          ⟨(roles W₀)[l]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
        obtain ⟨r0, hr0⟩ := hr0_ex
        have hr1 : roleAt W l = some r0 := hroles l r0 hr0
        obtain ⟨u0, hu0, hsh0, -⟩ := hok₀.2 l r0 hr0
        rw [hv0] at hu0; cases hu0
        obtain ⟨u1, hu1, hsh1, -⟩ := hok.2 l r0 hr1
        rw [hv1] at hu1; cases hu1
        refine ⟨?_, ?_⟩
        · cases hb : r0.base with
          | spine sf =>
            rw [Cat, hb] at hsh1
            cases sf with
            | array => obtain ⟨ls, rfl⟩ := hsh1; simp [isArr] at hna1
            | view _ _ _ => obtain ⟨cs, rfl, -⟩ := hsh1; simp [isArr] at hna1
          | field _ | cell _ | elem =>
            rw [Cat, hb] at hsh0; cases v0 <;> simp [isSourceVal, isArr] at hsh0 ⊢
          | identity =>
            rw [Cat, hb] at hsh0; subst hsh0; rfl
        · cases hs0 : isSpineCell initial l with
          | false => rfl
          | true =>
            have := hsep hse l hlt₀ hs0
            rw [this] at hnsp1; cases hnsp1
      | spine x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hprior hpure hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | viewBuffer x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hprior hpure hs
        left
        simp only [EffectRegion.mem, Region.mem, hrp]
        cases hrv : HeapKnowledge.readPath initial (entry x) p with
        | none => rfl
        | some v =>
          simp only [Option.bind_some]
          have hrv_ok : RefsOk W₀ v := readPath_refsOk_local hok₀ (hρ₀ x) hrv
          rw [viewBufferOf_of_rolesPreserved hok₀ hok hroles hrv_ok]
          cases hvb : HeapKnowledge.viewBufferOf initial v with
          | none => rfl
          | some b =>
            simp only []
            cases hgl : h[l]? with
            | none =>
              exfalso
              have := (List.getElem?_eq_none_iff.mp hgl); omega
            | some w1 =>
              cases hgl0 : initial[l]? with
              | none =>
                exfalso
                have := (List.getElem?_eq_none_iff.mp hgl0); omega
              | some w0 =>
                cases w1 with
                | viewSpine f1 b1 cs1 =>
                  obtain ⟨cs0, h0⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt₀ hgl
                  rw [hgl0] at h0; cases h0; rfl
                | _ =>
                  cases w0 with
                  | viewSpine f0 b0 cs0 =>
                    obtain ⟨cs1, h1⟩ := viewSpine_buf_to_ext hok₀ hok hroles hlt₀ hgl0
                    rw [hgl] at h1; cases h1
                  | _ => rfl
      | path x p k =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hprior hpure hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | pathFields x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hprior hpure hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | cells x =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨hd, hsg⟩ := hs
        right
        refine ⟨hd, fun hm => ?_⟩
        have hcf := cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hprior hsg (p := []) rfl
        simp only [EffectRegion.mem, Region.mem, List.contains_iff_mem] at hm ⊢
        exact hcf l hm hlt₀
      | pathCells x p =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨⟨hd, hkp⟩, hsg⟩ := hs
        have hrp := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hprior hpure hkp
        right
        refine ⟨hd, fun hm => ?_⟩
        simp only [EffectRegion.mem, Region.mem, hrp] at hm ⊢
        cases hrv : HeapKnowledge.readPath initial (entry x) p with
        | none => rw [hrv] at hm; cases hm
        | some v =>
          simp only [hrv] at hm ⊢
          have hcf := cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hprior hsg hrv
          simp only [List.contains_iff_mem] at hm ⊢
          exact hcf l hm hlt₀
      | _ =>
        simp only [specStableEntry, specKeepsEntry, Bool.and_eq_true] at hs
        cases hs.1.1
  have hbnd_le : ∀ l < initial.length,
      (rsp.bnd wp₂ entry h l).le (rsp.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
    intro l hlt₀
    have hcov_sub : ∀ c ∈ rsp.cov wp₂ entry h l, c ∈ rsp.cov (WorldPreds.ofWorld W₀) entry initial l := by
      intro c hc
      obtain ⟨e, he, hme, rfl⟩ : ∃ e ∈ rsp.entries, e.1.mem wp₂ entry h l = true ∧ e.2 = c := by
        simpa [EffectSpec.cov] using hc
      have hme0 : e.1.mem (WorldPreds.ofWorld W₀) entry initial l = true := by
        rcases hmem_rel e he l hlt₀ with heq | ⟨_, himp⟩
        · rwa [← heq]
        · exact himp hme
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hme0⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc1 : rsp.cov wp₂ entry h l with
    | nil =>
      by_cases hdk : rsp.dflt = .keep
      · rw [hdk]; cases (match rsp.cov (WorldPreds.ofWorld W₀) entry initial l with | [] => Change.keep | c :: cs => maxChanges (c :: cs)) <;> rfl
      · have hcov_eq : rsp.cov (WorldPreds.ofWorld W₀) entry initial l = [] := by
          have : rsp.cov wp₂ entry h l = rsp.cov (WorldPreds.ofWorld W₀) entry initial l := by
            unfold EffectSpec.cov; congr 1
            refine List.filter_congr fun e he => ?_
            rcases hmem_rel e he l hlt₀ with heq | ⟨hk, _⟩
            · exact heq
            · exact absurd hk hdk
          rw [← this, hc1]
        rw [hcov_eq]
        cases rsp.dflt <;> rfl
    | cons c1 cs1 =>
      have hc1_mem : c1 ∈ rsp.cov (WorldPreds.ofWorld W₀) entry initial l := hcov_sub c1 (by rw [hc1]; exact .head _)
      cases hc2 : rsp.cov (WorldPreds.ofWorld W₀) entry initial l with
      | nil => rw [hc2] at hc1_mem; cases hc1_mem
      | cons c2 cs2 =>
        refine maxChanges_le_of_all fun d hd => ?_
        have hd2 : d ∈ c2 :: cs2 := by rw [← hc2]; exact hcov_sub d (by rw [hc1]; exact hd)
        exact maxChanges_ge_mem hd2
  refine ⟨Nat.le_trans hprior.1 hstepLen, fun l v hv => ?_⟩
  have hlt₀ : l < initial.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨u, hu, h1⟩ := hprior.2 l v hv
  obtain ⟨w, hw, h2⟩ := hstep l hlt₀ u hu
  have hle := change_le_trans_local (hbnd_le l hlt₀) (covers_bnd_le hok₀ hρ₀ (fun _ => rfl) hwfR hwf hcov (wp := WorldPreds.ofWorld W₀) hlt₀)
  exact ⟨w, hw, h1.trans hprior.1 (h2.mono hle)⟩

theorem callPosSlot_sound {t : Tm} {ρ : Env} {p s : Nat}
    (hs : callPosSlot t p = some s) :
    CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) p = ρ s := by
  cases t with
  | invoke f recv args =>
    cases p with
    | zero =>
      cases recv with
      | var r =>
        simp only [callPosSlot, Option.some.injEq] at hs; subst hs
        simp [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate]
      | _ => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | construct f args =>
    cases p with
    | zero => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | _ => cases p <;> simp [callPosSlot] at hs

private theorem isInertLit_inert {t : Tm} {ρ : Env} (hi : isInertLit t = true) :
    fieldsOf (instantiate 0 ρ t) = [] ∧ HeapKnowledge.descriptorSpine (instantiate 0 ρ t) = none := by
  cases t <;> simp [isInertLit] at hi <;> simp [instantiate, fieldsOf, HeapKnowledge.descriptorSpine]

private theorem callPosInertLit_sound {t : Tm} {ρ : Env} {p : Nat}
    (hs : callPosInertLit t p = true) :
    let v := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) p
    fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := by
  cases t with
  | invoke f recv args =>
    cases p with
    | zero =>
      simpa [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate] using isInertLit_inert (ρ := ρ) hs
    | succ p =>
      simp only [callPosInertLit] at hs
      cases ha : args[p]? with
      | none =>
        simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha, fieldsOf, HeapKnowledge.descriptorSpine]
      | some a =>
        rw [ha] at hs
        simpa [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha] using isInertLit_inert (ρ := ρ) hs
  | construct f args =>
    cases p with
    | zero => simp [callPosInertLit] at hs
    | succ p =>
      simp only [callPosInertLit] at hs
      cases ha : args[p]? with
      | none =>
        simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha, fieldsOf, HeapKnowledge.descriptorSpine]
      | some a =>
        rw [ha] at hs
        simpa [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha] using isInertLit_inert (ρ := ρ) hs
  | _ => cases p <;> simp [callPosInertLit] at hs

theorem callEnv_refsOk {n : Nat} {W : WorldT n} {t : Tm}
    (hr : RefsOk W t) :
    RootsOk W (CallEffects.callEnv (ExpressionEffects.receiverOf t) (ExpressionEffects.actualsOf t)) := by
  intro p
  cases p with
  | zero =>
    simp only [CallEffects.callEnv, ↓reduceIte]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.receiverOf]
      intro ref hmem
      exact hr ref (by simp [refs, hmem])
    | _ => simp [ExpressionEffects.receiverOf, RefsOk, refs]
  | succ p =>
    simp only [CallEffects.callEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | construct f args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | _ => simp [ExpressionEffects.actualsOf, RefsOk, refs]

theorem call_deriv_safePost {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

theorem call_deriv_safePostExc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound_exc d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_exc hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

theorem shift_links_ok {pre : SpecNode} {entry ρ : Env} {v : Val} {initial : Heap}
    (hl : ∀ p ∈ pre.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)) :
    ∀ p ∈ pre.shift.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1) := by
  intro p hp
  obtain ⟨⟨j, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hl (j, x, q) hm

theorem shift_linkOrInert_ok {pre : SpecNode} {entry ρ : Env} {v : Val}
    (hl : ∀ p ∈ pre.linkOrInert, ρ p.1 = entry p.2 ∨ (fieldsOf (ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (ρ p.1) = none)) :
    ∀ p ∈ pre.shift.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none) := by
  intro p hp
  obtain ⟨⟨j, x⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hl (j, x) hm

theorem shift_freshSpines_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hf : ∀ j ∈ pre.freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c) :
    ∀ j ∈ pre.shift.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hf j₀ hm

theorem shift_freshArr_of_post {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArr, FreshRegionAt initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact freshRegionAt_of_stepSpinesExtend hse hlen hok hσ hp (hfa j₀ hm)

theorem shift_freshArr_of_post_within {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArr, FreshRegionAt initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact freshRegionAt_of_stepSpinesWithin hsw_check hlen hok hσ hp hsw (hfa j₀ hm)

theorem shift_freshArrNull_of_post {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact (hfan j₀ hm).of_stepSpinesExtend hse hlen hok hσ hp

theorem shift_freshArrNull_of_post_within {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact (hfan j₀ hm).of_stepSpinesWithin hsw_check hlen hok hσ hp hsw

theorem shift_freshObjExact_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hfoe : ∀ j ∈ pre.freshObjExact, FreshObjectAt initial.length (ρ j)) :
    ∀ j ∈ pre.shift.freshObjExact, FreshObjectAt initial.length (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hfoe j₀ hm

private theorem isFreshObjArg_holds {width b : Nat} {pre : SpecNode} {isInert : Nat → Bool} {ρ : Env}
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert b (ρ j))
    (hin : ∀ j, isInert j = true → fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    {e : Tm} (ha : isFreshObjArg width pre.freshObj isInert e = true) :
    isVal (instantiate 0 ρ e) = true ∧ FreshObjOrInert b (instantiate 0 ρ e) := by
  cases e with
  | var j =>
    simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at ha
    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    refine ⟨hval j ha.1, ?_⟩
    rcases ha.2 with hf | hi
    · exact hfo j hf
    · exact .inr (hin j hi)
  | nul => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | undef => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | tru => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | fls => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | num _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | str _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | bigint _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | sym _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | _ => simp [isFreshObjArg, isInertLit] at ha

theorem freshObjArrAt_of_keep_ge {n b : Nat} {W : WorldT n} {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hrv : RefsOk W v)
    (hkeep : ∀ l, b ≤ l → l < h.length → h'[l]? = h[l]?) (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hlt_sp : sp < h.length := (List.getElem?_eq_some_iff.mp hls).1
  have hls' : h'[sp]? = some (.arr ls) := (hkeep sp hge hlt_sp).trans hls
  refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    have hlt_c : c < h.length := by
      obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
      have := roleAt_lt hrc_r
      have hlenW : h.length = (entries W).length := by simpa using hok.1.1
      omega
    rw [hkeep c (hcs c hc).1 hlt_c] at hu
    exact (hcs c hc).2 u hu

theorem freshObjArrAt_of_keep_all {n b : Nat} {W : WorldT n} {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hrv : RefsOk W v)
    (hkeep : ∀ l < h.length, h'[l]? = h[l]?) (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v :=
  freshObjArrAt_of_keep_ge hok hrv (fun l _ hlt => hkeep l hlt) hf

theorem freshObjArrAt_of_fields_only {n b : Nat} {W : WorldT n} {σ : Env} {Φ : Footprint}
    {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hrv : RefsOk W v)
    (hfields : ∀ e ∈ Φ, e.2 = .keep ∨
      (match e.1 with | .field _ k => k ≠ arraySpineKey | _ => false))
    (hp : Post Φ σ h h') (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  have hkeep_role : ∀ l u, h[l]? = some u →
      (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u := by
    intro l u hlu ⟨r, hr, hkind⟩
    obtain ⟨u', hu', hch⟩ := hp.2 l u hlu
    rcases hch with rfl | ⟨⟨R, δ⟩, hm, hrm, hcw⟩
    · exact hu'
    · rcases hfields (R, δ) hm with hkeep | hfld
      · rw [hkeep] at hcw; simp only [Change.Holds] at hcw; rw [hu', hcw]
      · cases R with
        | field x k =>
          simp only at hfld
          have hlk : (fieldsOf (σ x)).lookup k = some l := by
            simpa [Region.mem, beq_iff_eq] using hrm
          have hsr : SlotRole k (roleAt W l) := by
            cases hrx : σ x with
            | objAt fs cd oid =>
              rw [hrx] at hlk; simp only [fieldsOf] at hlk
              exact (hσ x) (.slot k l) (by rw [hrx]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
            | _ => rw [hrx] at hlk; simp [fieldsOf] at hlk
          rw [hr] at hsr
          have hkn : k ≠ arraySpineKey := hfld
          cases r with
          | mk base o =>
            cases base with
            | field _ | cell _ =>
              rcases hkind with h1 | h2
              · simp [Role.kind, BaseRole.kind] at h1
              · simp [Role.kind, BaseRole.kind] at h2
            | spine sf =>
              cases sf with
              | array => exact absurd (by simpa [SlotRole] using hsr) hkn
              | view _ _ _ => simp [SlotRole] at hsr
            | elem | identity => simp [SlotRole] at hsr
        | _ => simp at hfld
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    rw [hrsp] at hsr_sp
    have hk_sp : rsp.kind = .arraySpine := by
      cases rsp with
      | mk base o =>
        cases base with
        | field _ | cell _ | elem | identity => simp [SlotRole] at hsr_sp
        | spine sf => cases sf with | array => rfl | view _ _ _ => simp [SlotRole] at hsr_sp
    have hls' : h'[sp]? = some (.arr ls) := hkeep_role sp (.arr ls) hls ⟨rsp, hrsp, .inl hk_sp⟩
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
    obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
    obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
    have hu0' := hkeep_role c u0 hu0 ⟨⟨.elem, o⟩, hrc_r, .inr rfl⟩
    rw [hu0'] at hu; cases hu
    exact (hcs c hc).2 u hu0

theorem freshObjArrAt_of_keep_nonfield {n b : Nat} {W : WorldT n} {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hrv : RefsOk W v)
    (hkeep : ∀ l u, h[l]? = some u →
      (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u)
    (hf : FreshObjArrAt b h v) : FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    rw [hrsp] at hsr_sp
    have hk_sp : rsp.kind = .arraySpine := by
      cases rsp with
      | mk base o =>
        cases base with
        | field _ | cell _ | elem | identity => simp [SlotRole] at hsr_sp
        | spine sf => cases sf with | array => rfl | view _ _ _ => simp [SlotRole] at hsr_sp
    have hls' : h'[sp]? = some (.arr ls) := hkeep sp (.arr ls) hls ⟨rsp, hrsp, .inl hk_sp⟩
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
    obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
    obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
    have hu0' := hkeep c u0 hu0 ⟨⟨.elem, o⟩, hrc_r, .inr rfl⟩
    rw [hu0'] at hu; cases hu
    exact (hcs c hc).2 u hu0

private theorem freshObjArrAt_of_append {n b : Nat} {W : WorldT n} {r : Val} {args : List Val}
    {h h' : Heap} {v : Val}
    (hlen : b ≤ h.length) (hok : HeapOk n W h) (hrr : RefsOk W r) (hrv : RefsOk W v)
    (hvals : ∀ a ∈ args, isVal a = true)
    (hargs : ∀ a ∈ args, FreshObjOrInert b a)
    (hg : CallEffects.ReceiverGrows r h h')
    (ha : CallEffects.ReceiverAppends r args h h')
    (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    have hkeep_old : ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h'[c]? = some u → FreshObjOrInert b u := by
      intro c hc
      refine ⟨(hcs c hc).1, fun u hu => ?_⟩
      obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
      obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
      rcases hg c u0 hu0 with hk | ⟨hsr_r, _, _, _, -, -, -⟩
      · rw [hk] at hu; cases hu; exact (hcs c hc).2 u hu0
      · have hsr_c : SlotRole arraySpineKey (roleAt W c) := by
          cases r with
          | objAt fs cd oid =>
            simp only [spineOf, fieldsOf] at hsr_r
            exact hrr (.slot arraySpineKey c) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsr_r))
          | _ => simp [spineOf, fieldsOf] at hsr_r
        rw [hrc_r] at hsr_c
        simp [SlotRole] at hsr_c
    rcases hg sp (.arr ls) hls with hk | ⟨hsr_r, ls1, ls', heq1, hls', hpre, -⟩
    · exact ⟨sp, ls, hsp, hge, hk, hkeep_old⟩
    · cases heq1
      obtain ⟨ls'', hls'', hlen_app, hnew⟩ := ha hvals sp ls hsr_r hls
      rw [hls'] at hls''; cases hls''
      obtain ⟨t, rfl⟩ := hpre
      refine ⟨sp, ls ++ t, hsp, hge, hls', fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc_old | hc_new
      · exact hkeep_old c hc_old
      · obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hc_new
        have hj_lt : j < args.length := by simp at hlen_app; omega
        obtain ⟨c1, hc1_get, hc1_val, hc1_ge⟩ := hnew j args[j] (List.getElem?_eq_getElem hj_lt)
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, hjt, Option.some.injEq, Option.some.injEq] at hc1_get
        subst hc1_get
        exact ⟨Nat.le_trans hlen hc1_ge, fun u hu => by
          rw [hc1_val] at hu; cases hu; exact hargs args[j] (List.getElem_mem hj_lt)⟩

private theorem steps_arrLit_freshObj : ∀ {k b : Nat} {h h' : Heap} {args : List Tm} {v : Val},
    b ≤ h.length → (∀ a ∈ args, isVal a = true ∧ FreshObjOrInert b a) →
    Steps k h (.arrLit args) h' v → isVal v = true →
    ∃ ls, v = .arr ls ∧ ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h'[c]? = some u → FreshObjOrInert b u
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | k + 1, b, h, h', args, v, hlen, hargs, hst, hv => by
    cases hst with
    | next hs hrest =>
      cases hs with
      | arrArg ha _ hs' =>
        exact absurd hs' (value_no_step (hargs _ (List.mem_of_getElem? ha)).1)
      | arrSpread hEq _ _ =>
        have hv_sp := (hargs _ (hEq ▸ List.mem_append_right _ (.head _))).1
        simp [isVal] at hv_sp
      | arrAllocThrow _ _ =>
        exact absurd hv (fun hv' => throw_no_val hrest hv')
      | arrAlloc _ _ =>
        cases hrest with
        | refl =>
          refine ⟨elemSlots h.length args.length, rfl, fun c hc => ?_⟩
          simp only [elemSlots, List.mem_map, Option.some.injEq, List.mem_range] at hc
          obtain ⟨j, hj, rfl⟩ := hc
          refine ⟨by omega, fun u hu => ?_⟩
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hj, Option.some.injEq] at hu
          subst hu
          exact (hargs args[j] (List.getElem_mem hj)).2
        | next hs2 _ => exact absurd hs2 (value_no_step rfl)

theorem steps_freshObjArrLit {k w : Nat} {ρ : Env} {initial h h' : Heap} {v : Val}
    {pre : SpecNode} {isInert : Nat → Bool} {t : Tm}
    (hlen : initial.length ≤ h.length)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hin : ∀ j, isInert j = true → fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hfa : isFreshObjArrLitTerm w pre.freshObj isInert t = true)
    (hst : Steps k h (instantiate 0 ρ t) h' v) (hv : isVal v = true) :
    FreshObjArrAt initial.length h' v := by
  cases t with
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt c ks es =>
        cases c with
        | absent =>
          cases ks with
          | nil => simp [isFreshObjArrLitTerm] at hfa
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp [isFreshObjArrLitTerm] at hfa
            | cons k2 ks2 =>
              cases ks2 with
              | cons _ _ => simp [isFreshObjArrLitTerm] at hfa
              | nil =>
                cases es with
                | nil => simp [isFreshObjArrLitTerm] at hfa
                | cons e1 es1 =>
                  cases es1 with
                  | nil => simp [isFreshObjArrLitTerm] at hfa
                  | cons e2 es2 =>
                    cases es2 with
                    | cons _ _ => simp [isFreshObjArrLitTerm] at hfa
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | succ _ => simp [isFreshObjArrLitTerm] at hfa
                        | zero =>
                          cases e2 with
                          | var pi =>
                            simp only [isFreshObjArrLitTerm, Bool.and_eq_true, beq_iff_eq,
                              decide_eq_true_eq, List.all_eq_true] at hfa
                            obtain ⟨⟨⟨⟨rfl, rfl⟩, hpi_pos⟩, hpi_lt⟩, hall⟩ := hfa
                            have hargs_ok : ∀ a ∈ instantiateArgs 0 ρ args,
                                isVal a = true ∧ FreshObjOrInert initial.length a := by
                              intro a ha
                              rw [instantiateArgs_eq_map] at ha
                              obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                              exact isFreshObjArg_holds hval_lt hfo hin (hall e he)
                            have hpi_not_lt : ¬ pi < 1 := by omega
                            have hst' : Steps k h (.letE (.arrLit (instantiateArgs 0 ρ args))
                                (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ (pi - 1)])) h' v := by
                              simpa [instantiate, hpi_not_lt] using hst
                            obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst'
                            obtain ⟨ls, rfl, hls⟩ := steps_arrLit_freshObj hlen hargs_ok h1 hu
                            have hlen1 : h.length ≤ h₁.length := steps_length_le_local h1
                            simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
                              subst_above (hscoped (pi - 1)) (Nat.zero_le 0)] at h2
                            cases h2 with
                            | refl => simp [isVal] at hv
                            | next hs2 hrest2 =>
                              cases hs2 with
                              | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
                                cases idx with
                                | zero => simp at ha; subst ha; exact absurd hs' (value_no_step rfl)
                                | succ idx' =>
                                  cases idx' with
                                  | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (hval_lt (pi - 1) hpi_lt))
                                  | succ _ => simp at ha
                              | makeFields _ _ =>
                                cases hrest2 with
                                | refl =>
                                  refine ⟨h₁.length, ls, ?_, by omega, ?_, fun c hc => ?_⟩
                                  · simp [spineOf, fieldsOf, slots]
                                  · simp
                                  · obtain ⟨hc_ge, hc_val⟩ := hls c hc
                                    refine ⟨hc_ge, fun u hu => ?_⟩
                                    have hlt1 : c < h₁.length := by
                                      obtain ⟨ls0, heq0, hls0⟩ := Confinement.steps_arrLit_fresh h1 rfl
                                      cases heq0; exact (hls0 c hc).2
                                    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt1] at hu
                                    exact hc_val u hu
                                | next hs3 _ => exact absurd hs3 (value_no_step rfl)
                          | _ => simp [isFreshObjArrLitTerm] at hfa
                      | _ => simp [isFreshObjArrLitTerm] at hfa
        | _ => simp [isFreshObjArrLitTerm] at hfa
      | _ => simp [isFreshObjArrLitTerm] at hfa
    | _ => simp [isFreshObjArrLitTerm] at hfa
  | _ => simp [isFreshObjArrLitTerm] at hfa

theorem steps_elemAt_freshObjArr {n k w b : Nat} {W : WorldT n} {ρ : Env} {h h' : Heap} {v : Val}
    {freshObjArr : List Nat} {t : Tm}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hhvals : Confinement.HeapVals h)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hfoa : ∀ j ∈ freshObjArr, FreshObjArrAt b h (ρ j))
    (helem : isFreshObjElemRead w freshObjArr t = true)
    (hpure : Purity.inspectTerm t = true)
    (hscope : ProgramCertificates.checkScope w t = true)
    (hst : Steps k h (instantiate 0 ρ t) h' v) (hv : isVal v = true) :
    FreshObjOrInert b v := by
  cases t with
  | elemAt a idx =>
    cases a with
    | readAt fk obj =>
      cases obj with
      | var j =>
        simp only [isFreshObjElemRead, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.contains_iff_mem] at helem
        obtain ⟨⟨rfl, hjlt⟩, hjmem⟩ := helem
        obtain ⟨sp, ls, hsp, -, hls, hcs⟩ := hfoa j hjmem
        have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
          cases hrj : ρ j with
          | objAt fs cd oid =>
            rw [hrj] at hsp; simp only [spineOf, fieldsOf] at hsp
            exact (hρ j) (.slot arraySpineKey sp) (by rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
          | _ => rw [hrj] at hsp; simp [spineOf, fieldsOf] at hsp
        have hls_lt : ∀ c, some c ∈ ls → c < h.length := by
          intro c hc
          cases hrsp : roleAt W sp with
          | none => rw [hrsp] at hsr_sp; cases hsr_sp
          | some rsp =>
            obtain ⟨w0, hw0, -, hrw⟩ := hok.2 sp rsp hrsp
            rw [hls] at hw0; cases hw0
            obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
            have := roleAt_lt hrc_r
            have hlenW : h.length = (entries W).length := by simpa using hok.1.1
            omega
        have hpidx0 : Purity.inspectTerm (instantiate 0 ρ idx) = true := by
          simp only [Purity.inspectTerm, Bool.and_eq_true] at hpure
          simp only [ProgramCertificates.checkScope, Bool.and_eq_true] at hscope
          exact LocalConfinement.inspect_instantiate_vals (d := 0) hpure.2 (by simpa using hscope.2) hval_lt
        have go : ∀ {k1 h1 idx1}, h.length ≤ h1.length → (∀ l < h.length, h1[l]? = h[l]?) →
            Confinement.HeapVals h1 →
            Steps k1 h1 (.elemAt (.arr ls) idx1) h' v →
            Purity.inspectTerm idx1 = true → FreshObjOrInert b v := by
          intro k1
          induction k1 with
          | zero => intro h1 idx1 _ _ _ hs _; cases hs; simp [isVal] at hv
          | succ k1 ih =>
            intro h1 idx1 hlen1 hkeep hh1 hs hpidx
            cases hs with
            | next hs1 hrest =>
              cases hs1 with
              | elemC1 hs_a => exact absurd hs_a (value_no_step rfl)
              | elemC2 _ hs_i =>
                obtain ⟨⟨rest, hpref_eq⟩, hp'⟩ := Purity.inspect_step hs_i hpidx hh1
                have hlen2 := Footprints.step_length_le hs_i
                have hh2 := Confinement.step_heapVals hs_i hh1
                exact ih (Nat.le_trans hlen1 hlen2)
                  (fun l hl => by
                    rw [← hpref_eq, List.getElem?_append_left (Nat.lt_of_lt_of_le hl hlen1)]
                    exact hkeep l hl) hh2 hrest hp'
              | @elemRead _ _ l _ v0 hloc hget =>
                cases hrest with
                | refl =>
                  have hmem_l : some l ∈ ls := by
                    simp only [elemLoc, Option.bind_eq_some_iff, id_eq] at hloc
                    obtain ⟨idx0, -, _, hgetl, rfl⟩ := hloc
                    exact List.mem_of_getElem? hgetl
                  rw [hkeep l (hls_lt l hmem_l)] at hget
                  exact (hcs l hmem_l).2 v hget
                | next hs2 _ => exact absurd hs2 (value_no_step (hh1 l _ hget))
              | elemAbsent _ =>
                cases hrest with
                | refl => exact .inr ⟨rfl, rfl⟩
                | next hs2 _ => exact absurd hs2 (value_no_step rfl)
        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hst
        cases hrj : ρ j with
        | objAt fs cd oid =>
          rw [hrj] at hsp hst
          simp only [spineOf, fieldsOf] at hsp
          cases hst with
          | refl => simp [isVal] at hv
          | next hs0 hrest0 =>
            cases hs0 with
            | elemC1 hs_r =>
              cases hs_r with
              | readC hs_o => exact absurd hs_o (value_no_step rfl)
              | readField hlk hget =>
                rw [hsp] at hlk; cases hlk
                rw [hls] at hget; cases hget
                exact go (Nat.le_refl _) (fun _ _ => rfl) hhvals hrest0 hpidx0
              | readProto hnone _ _ => rw [hsp] at hnone; cases hnone
              | readMissing hnone _ => rw [hsp] at hnone; cases hnone
            | elemC2 hva _ => simp [isVal] at hva
        | _ => rw [hrj] at hsp; simp [spineOf, fieldsOf] at hsp
      | _ => simp [isFreshObjElemRead] at helem
    | _ => simp [isFreshObjElemRead] at helem
  | _ => simp [isFreshObjElemRead] at helem

theorem shift_orFresh_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hof (j₀, x, q) hm)

theorem shift_orFresh_of_post_within {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hof (j₀, x, q) hm)

theorem shift_orFreshCell_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hofc : ∀ p ∈ pre.orFreshCell,
      FreshObjectAt initial.length (ρ p.1) ∧
      ∃ loc u, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u) :
    ∀ p ∈ pre.shift.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h'[loc]? = some u ∧ OrFreshPath initial h' (entry p.2.1) p.2.2 u := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨hfo, loc, u, hlk, hget, hofu⟩ := hofc (j₀, x, q) hm
  have hu_refs : RefsOk W u := by
    cases hrj : ρ j₀ with
    | objAt fs cd oid =>
      rw [hrj] at hlk; simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
        rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hrl : roleAt W loc with
      | none => rw [hrl] at hsr; cases hsr
      | some role =>
        obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
        rw [hget] at hw; cases hw; exact hwr
    | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk
  have hget' : h'[loc]? = some u :=
    cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) hlk hget hp
  exact ⟨hfo, loc, u, hlk, hget', orFreshPath_of_stepSpinesExtend hse hlen hok hσ hu_refs hp hofu⟩

theorem shift_freshObj_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j)) :
    ∀ j ∈ pre.shift.freshObj, FreshObjOrInert initial.length (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hfo j₀ hm

theorem shift_modOwned_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmo j₀ hm

theorem shift_modNested_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmn : ∀ j ∈ pre.modNested, ConfinedNested initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modNested, ConfinedNested initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmn j₀ hm

theorem shift_modGetFn_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmg : ∀ p ∈ pre.modGetFn, ConfinedGetPair initial.length W₀ (ρ p.1) (ρ p.2)) :
    ∀ p ∈ pre.shift.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2) := by
  intro p hp
  obtain ⟨⟨f, r⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hmg (f, r) hm

theorem shift_modOwnedView_of_ext {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {v : Val} {initial h h' : Heap} {pre : SpecNode}
    (hlen : initial.length ≤ h.length) (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ)
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' (hρ j₀) (hmv j₀ hm)

theorem shift_modClosure_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmc : ∀ j ∈ pre.modClosure, ConfinedClosure initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modClosure, ConfinedClosure initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmc j₀ hm

theorem shift_freshView_nil_of_ext {n m : Nat} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {v : Val} {initial h h' : Heap} {pre : SpecNode}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ)
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u) :
    ∀ p ∈ pre.shift.freshView.filter (·.2.isEmpty), ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshViewOrInert initial.length h' u := by
  intro p hp u hu
  obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
  simp only [List.isEmpty_iff] at hnil; subst hnil
  simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
  exact (hfv (j₀, []) hm (ρ j₀) rfl).of_ext hle hx hok hok' (hρ j₀)

theorem shift_freshView_of_keepsFields {n m : Nat} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hkf : stepKeepsFields Φ = true)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ)
    (hp : Post Φ σ h h')
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u) :
    ∀ p ∈ pre.shift.freshView, ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshViewOrInert initial.length h' u := by
  intro p hp' u hu
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  simp only [push] at hu
  rw [readPath_eq_of_stepKeepsFields hkf hok hσ hp (hρ j₀)] at hu
  exact (hfv (j₀, q) hm u hu).of_ext hle hx hok hok' (readPath_refsOk_local hok (hρ j₀) hu)

theorem shift_freshViewCells_nil_of_within {n : Nat} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u) :
    ∀ p ∈ pre.shift.freshViewCells.filter (·.2.isEmpty), ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshCells initial.length h' u := by
  intro p hp' u hu
  obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp'
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
  simp only [List.isEmpty_iff] at hnil; subst hnil
  simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
  exact freshCells_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hfvc (j₀, []) hm (ρ j₀) rfl)

theorem shift_freshViewCells_of_within_keepsFields {n : Nat} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hkf : stepKeepsFields Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u) :
    ∀ p ∈ pre.shift.freshViewCells, ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshCells initial.length h' u := by
  intro p hp' u hu
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  simp only [push] at hu
  rw [readPath_eq_of_stepKeepsFields hkf hok hσ hp (hρ j₀)] at hu
  have hru : RefsOk W u := readPath_refsOk_local hok (hρ j₀) hu
  exact freshCells_of_stepSpinesWithin hsw_check hlen hok hσ hru hp hsw (hfvc (j₀, q) hm u hu)

theorem shift_modOwnedArr_of_post_within {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact confinedOrFreshArr_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hma j₀ hm)

theorem shift_modOwnedArr_of_post {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hma j₀ hm)

theorem shift_modLazy_of_post_within {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  cases hrj : ρ j₀ with
  | objAt fs cd oid =>
    rw [hrj] at hlk
    have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
      have hw' : h'[loc]? = some w :=
        cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) (by rw [hrj]; exact hlk) hw hp
      rw [hget'] at hw'; cases hw'
      exact ⟨confinedOrFreshArr_of_stepSpinesWithin hsw_check hlen hok hσ hwr hp hsw (hcell u hw).1,
        ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hw).2⟩
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

theorem shift_modLazy_of_post {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  cases hrj : ρ j₀ with
  | objAt fs cd oid =>
    rw [hrj] at hlk
    have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
      have hw' : h'[loc]? = some w :=
        cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) (by rw [hrj]; exact hlk) hw hp
      rw [hget'] at hw'; cases hw'
      exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hσ hwr hp (hcell u hw).1,
        ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hw).2⟩
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

theorem shift_modLazy_of_writeArr {n₀ n m k : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {obj val v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ) (hval_obj : isVal obj = true) (hval_u : isVal val = true)
    (href_u : RefsOk W val) (hv : isVal v = true)
    (hp : Post Φ ρ h h')
    (hst : Steps k h (.writeAt cellKey obj val) h' v)
    (hu_arr : ConfinedOrFreshArr initial.length W₀ h val)
    (hu_buf : ConfinedOrFreshBuffer initial.length W₀ h val)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  have hheap : ∃ loc', loc' < h.length ∧ h' = h.set loc' val := by
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hval_obj)
      | writeC2 _ hs1 => exact absurd hs1 (value_no_step hval_u)
      | writeField _ _ hlt =>
        cases hrest with
        | refl => exact ⟨_, hlt, rfl⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (by simp [isVal]))
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  obtain ⟨loc', hlt', hset⟩ := hheap
  subst hset
  by_cases heq : loc = loc'
  · subst heq
    rw [List.getElem?_set_self hlt'] at hget'
    cases hget'
    exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ href_u hp hu_arr,
      ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' href_u hu_buf⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hget'
    cases hrj : ρ j₀ with
    | objAt fs cd oid =>
      rw [hrj] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
        rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hrl : roleAt W loc with
      | none => rw [hrl] at hsr; cases hsr
      | some role =>
        obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
        rw [hget'] at hw; cases hw
        exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ hwr hp (hcell u hget').1,
          ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hget').2⟩
    | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

theorem steps_freshArrObj_confinedOrFreshArr {n₀ k : Nat} {W₀ : WorldT n₀} {w : Nat}
    {ρ : Env} {initial h h' : Heap} {v : Val} {freshSpines : List Nat} {t : Tm}
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true) (hscoped : ∀ i, Scoped 0 (ρ i))
    (hlen : initial.length ≤ h.length)
    (hfs : ∀ j ∈ freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ loc, some loc ∈ ls → initial.length ≤ loc)
    (hfa : LocalConfinement.isFreshArrObjTerm w freshSpines t = true)
    (hv : isVal v = true) (hst : Steps k h (instantiate 0 ρ t) h' v) :
    ConfinedOrFreshArr initial.length W₀ h' v := by
  cases t with
  | makeAt pr ks es =>
    cases pr with
    | absent =>
      cases ks with
      | cons k1 ks1 =>
        cases ks1 with
        | cons k2 ks2 =>
          cases ks2 with
          | nil =>
            cases es with
            | cons e1 es1 =>
              cases es1 with
              | cons e2 es2 =>
                cases es2 with
                | nil =>
                  cases e1 with
                  | var si =>
                    cases e2 with
                    | var pi =>
                      simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, List.contains_iff_mem] at hfa
                      obtain ⟨⟨⟨rfl, rfl⟩, hsmem⟩, hpi⟩ := hfa
                      obtain ⟨ls, hls_eq, hls_ge⟩ := hfs si hsmem
                      have hst' : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, ρ pi]) h' v := by
                        simpa [instantiate, hls_eq] using hst
                      exact steps_makeArrObj_confinedOrFreshArr hlen hls_ge (hval_lt pi hpi) hv hst'
                    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt pr ks es =>
        cases pr with
        | absent =>
          cases ks with
          | cons k1 ks1 =>
            cases ks1 with
            | cons k2 ks2 =>
              cases ks2 with
              | nil =>
                cases es with
                | cons e1 es1 =>
                  cases es1 with
                  | cons e2 es2 =>
                    cases es2 with
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases e2 with
                          | var pi =>
                            cases pi with
                            | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | succ pi =>
                              simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                beq_iff_eq, decide_eq_true_eq] at hfa
                              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                              have hpi' : pi < w := by simpa using hpi
                              have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                              have hst' : Steps k h
                                  (.letE (.arrLit (instantiateArgs 0 ρ args))
                                    (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                simpa [instantiate, Nat.add_comm] using hst
                              exact steps_letArrObj_confinedOrFreshArr hlen (hval_lt pi hpi') hsc_pi hv hst'
                          | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa

private theorem steps_letArrObj_freshObject {k : Nat} {h h' : Heap}
    {args : List Tm} {pval : Tm} {v : Val} {m₀ : Nat}
    (hle : m₀ ≤ h.length) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args) (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    FreshObjectAt m₀ v ∧ HeapKnowledge.descriptorSpine v = none := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  have hlen1 := steps_length_le_local h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact ⟨steps_makeAt_freshObject (Nat.le_trans hle hlen1) h2 hv, steps_makeAt_noDescriptor h2 hv⟩

theorem steps_freshArrObj_freshObject {w k : Nat} {ρ : Env} {initial h h' : Heap}
    {v : Val} {freshSpines : List Nat} {t : Tm}
    (hscoped : ∀ i, Scoped 0 (ρ i)) (hlen : initial.length ≤ h.length)
    (hfa : LocalConfinement.isFreshArrObjTerm w freshSpines t = true)
    (hv : isVal v = true) (hst : Steps k h (instantiate 0 ρ t) h' v) :
    FreshObjectAt initial.length v ∧ HeapKnowledge.descriptorSpine v = none := by
  cases t with
  | makeAt pr ks es =>
    cases pr with
    | absent =>
      simp only [instantiate] at hst
      exact ⟨steps_makeAt_freshObject hlen hst hv, steps_makeAt_noDescriptor hst hv⟩
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt pr ks es =>
        cases pr with
        | absent =>
          cases ks with
          | cons k1 ks1 =>
            cases ks1 with
            | cons k2 ks2 =>
              cases ks2 with
              | nil =>
                cases es with
                | cons e1 es1 =>
                  cases es1 with
                  | cons e2 es2 =>
                    cases es2 with
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases e2 with
                          | var pi =>
                            cases pi with
                            | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | succ pi =>
                              simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                beq_iff_eq, decide_eq_true_eq] at hfa
                              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                              have hpi' : pi < w := by simpa using hpi
                              have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                              have hst' : Steps k h
                                  (.letE (.arrLit (instantiateArgs 0 ρ args))
                                    (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                simpa [instantiate, Nat.add_comm] using hst
                              exact steps_letArrObj_freshObject hlen hsc_pi hv hst'
                          | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa

private theorem rewriteSpecEntry_props {dflt : Change} {pre : SpecNode} {slotOf : Nat → Option Nat}
    {isInertPos : Nat → Bool}
    {e e' : CallEffects.EffectRegion × Change}
    (h : rewriteSpecEntry dflt pre slotOf isInertPos e = some e') :
    e'.2 = e.2 ∧ (e' ≠ e → dflt.le e'.2 = true) := by
  obtain ⟨R, δ⟩ := e
  cases R with
  | base r =>
    simp only [rewriteSpecEntry] at h
    split at h
    · cases h
    · cases r with
      | spine p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | viewBuffer p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | pathCells p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | cells p =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | field p _ =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | path p q _ =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hc; cases h
              exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
            · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | fields p =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | pathFields p q =>
        cases q with
        | nil =>
          dsimp only at h
          split at h
          · cases h
          · split at h
            · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
            · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
        | cons _ _ => dsimp only at h; cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | _ => dsimp only at h; cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | reach p acc =>
    simp only [rewriteSpecEntry] at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | modState | fields => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩

private theorem spineOf_elements_of_refsOk {n : Nat} {W : WorldT n} {v : Tm} {sp : Nat}
    (hv : RefsOk W v) (hsp : Footprints.spineOf v = some sp) :
    HeapKnowledge.descriptorSpine v = none ∧ HeapKnowledge.elementsOf v = some sp := by
  cases v with
  | objAt fs cd oid =>
    simp only [Footprints.spineOf, fieldsOf] at hsp
    cases cd with
    | view sp' f m =>
      have hsr := hv (.view sp' f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
      simp [hsp, RefOk] at hsr
    | _ => simp [HeapKnowledge.descriptorSpine, HeapKnowledge.elementsOf, hsp]
  | _ => simp [Footprints.spineOf, fieldsOf] at hsp

/-- An inert value (no own fields, no descriptor spine) has no locations in any
concrete `Region` rooted at it. -/
private theorem inert_no_regionMem {σ : Env} {h : Heap} {p l : Nat} {r : Region}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hrt : ModuleOwnership.rootOf r = some p) :
    r.mem σ h l = false := by
  have hfl : fieldLocs (σ p) = [] := by simp [fieldLocs, hin.1]
  have hel : HeapKnowledge.elementsOf (σ p) = none := by
    cases hv : σ p with
    | objAt fs cd oid =>
      rw [hv] at hin
      simp only [fieldsOf] at hin
      have hfs : fs = [] := hin.1
      subst hfs
      cases cd with
      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hin
      | absent | bound _ _ _ | graph _ _ _ _ _ _ _ _ => simp [HeapKnowledge.elementsOf]
    | _ => simp [HeapKnowledge.elementsOf]
  have hsc : spineCells h (σ p) = [] := by
    simp [spineCells, hin.1, hin.2, entriesAt]
  have hrp_cons : ∀ f q, HeapKnowledge.readPath h (σ p) (f :: q) = none := by
    intro f q
    cases hv : σ p with
    | objAt fs cd oid =>
      rw [hv] at hin; simp only [fieldsOf] at hin; rw [hin.1]
      simp [HeapKnowledge.readPath]
    | _ => simp [HeapKnowledge.readPath]
  cases r with
  | all | allFields | cls _ | viewBuffer _ _ => simp [ModuleOwnership.rootOf] at hrt
  | field x k =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hin.1]
  | fields x =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hfl]
  | cells x =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hsc]
  | path x q k =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hin.1]
    | cons f rest => simp [Region.mem, hrp_cons]
  | pathFields x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hfl]
    | cons f rest => simp [Region.mem, hrp_cons]
  | pathCells x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hsc]
    | cons f rest => simp [Region.mem, hrp_cons]
  | spine x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hel]
    | cons f rest => simp [Region.mem, hrp_cons]
  | elemSpines x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hsc]
    | cons f rest => simp [Region.mem, hrp_cons]

private theorem inert_no_viewBufferMem {σ : Env} {h : Heap} {p l : Nat} {q : List String}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) :
    (Region.viewBuffer p q).mem σ h l = false := by
  cases q with
  | nil => simp [Region.mem, HeapKnowledge.readPath, HeapKnowledge.viewBufferOf, hin.2]
  | cons f rest =>
    have hrp : HeapKnowledge.readPath h (σ p) (f :: rest) = none := by
      cases hv : σ p with
      | objAt fs cd oid =>
        rw [hv] at hin; simp only [fieldsOf] at hin; rw [hin.1]; simp [HeapKnowledge.readPath]
      | _ => simp [HeapKnowledge.readPath]
    simp [Region.mem, hrp]

/-- An inert value has no locations in any `.reach p acc` region. -/
private theorem inert_no_reachMem {σ : Env} {h : Heap} {p l : Nat} {acc : List CallEffects.AccPath}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) :
    CallEffects.reachMem acc σ h p l = false := by
  have hsc : spineCells h (σ p) = [] := by simp [spineCells, hin.1, hin.2, entriesAt]
  have hstep : ∀ step, CallEffects.stepVal h step (σ p) = [] := by
    intro step; unfold CallEffects.stepVal
    split
    · simp [hsc]
    · simp [hin.1]
  have hfold_nil : ∀ ps : List String,
      ps.foldl (fun (vs : List Val) step => vs.flatMap (CallEffects.stepVal h step)) [] = [] := by
    intro ps; induction ps with | nil => rfl | cons s rest ih => simpa using ih
  unfold CallEffects.reachMem
  refine List.any_eq_false.mpr fun e _ => ?_
  cases hp : e.path with
  | nil =>
    simp only [CallEffects.reachVals, List.foldl_nil, List.any_cons, List.any_nil, Bool.or_false]
    simp [CallEffects.accEntryLocs, hin.1, hin.2, hsc]
  | cons s rest =>
    simp only [CallEffects.reachVals, List.foldl_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hstep s, hfold_nil rest, List.any_nil, Bool.false_eq_true, not_false_eq_true]

private theorem renameBaseRegionM_mem_orInert {sub : Nat → Option Nat} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {r r' : Region} (hr : CallEffects.renameBaseRegionM sub r = some r') {h : Heap} {l : Nat}
    (hmem : r.mem ρ₁ h l = true) : r'.mem ρ₂ h l = true := by
  cases r with
  | cls c | all | allFields => cases hr; exact hmem
  | viewBuffer x p =>
    simp only [CallEffects.renameBaseRegionM] at hr
    cases hx : sub x with
    | none => simp [hx] at hr
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hr
      subst hr
      rcases hsub x y hx with heq | hin
      · simpa [Region.mem, heq] using hmem
      · rw [inert_no_viewBufferMem hin] at hmem; cases hmem
  | field x k | fields x | cells x | path x p k | pathFields x p | pathCells x p | spine x p | elemSpines x p =>
    simp only [CallEffects.renameBaseRegionM] at hr
    cases hx : sub x with
    | none => simp [hx] at hr
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hr
      subst hr
      rcases hsub x y hx with heq | hin
      · simpa [Region.mem, heq] using hmem
      · rw [inert_no_regionMem hin rfl] at hmem; cases hmem

private theorem effectRegion_renameM_mem_orInert {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {R R' : CallEffects.EffectRegion} (hR : R.renameM sub = some R') {h : Heap} {l : Nat}
    (hmem : R.mem wp ρ₁ h l = true) : R'.mem wp ρ₂ h l = true := by
  cases R with
  | base r =>
    simp only [CallEffects.EffectRegion.renameM] at hR
    cases hr : CallEffects.renameBaseRegionM sub r with
    | none => simp [hr] at hR
    | some r' =>
      simp only [hr, Option.map_some, Option.some.injEq] at hR
      subst hR
      exact renameBaseRegionM_mem_orInert hsub hr hmem
  | reach x acc =>
    simp only [CallEffects.EffectRegion.renameM] at hR
    cases hx : sub x with
    | none => simp [hx] at hR
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hR
      subst hR
      rcases hsub x y hx with heq | hin
      · simpa [CallEffects.EffectRegion.mem, CallEffects.reachMem, heq] using hmem
      · have hfalse := inert_no_reachMem (acc := acc) (h := h) (l := l) hin
        simp [CallEffects.EffectRegion.mem, hfalse] at hmem
  | modState | fields =>
    cases hR; exact hmem

private theorem foldr_droppedMax_ge_local {sub : Nat → Option Nat} :
    ∀ (es : List (CallEffects.EffectRegion × Change)) {e : CallEffects.EffectRegion × Change},
      e ∈ es → e.1.renameM sub = none →
      e.2.le (es.foldr (fun p acc => match p.1.renameM sub with | some _ => acc | none => p.2.max acc) .keep) = true
  | [], _, hm, _ => by cases hm
  | p :: es, e, hm, hnone => by
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with rfl | hm
    · rw [hnone]; exact Change.le_max_left e.2 _
    · have ih := foldr_droppedMax_ge_local es hm hnone
      cases p.1.renameM sub with
      | some _ => exact ih
      | none => exact change_le_trans_local ih (Change.le_max_right p.2 _)

theorem bnd_renameM_orInert_le {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {spec : CallEffects.EffectSpec} (hdflt : spec.dflt = .keep) (h : Heap) (l : Nat) :
    (spec.bnd wp ρ₁ h l).le ((spec.renameM sub).bnd wp ρ₂ h l) = true := by
  let droppedMax := spec.entries.foldr (fun e acc =>
    match e.1.renameM sub with | some _ => acc | none => e.2.max acc) .keep
  have hcov2 : (spec.renameM sub).cov wp ρ₂ h l =
      ((spec.entries.filterMap fun (e : CallEffects.EffectRegion × Change) =>
        (e.1.renameM sub).map fun r' => (r', e.2.max droppedMax)).filter
        (fun e => e.1.mem wp ρ₂ h l)).map Prod.snd := rfl
  unfold CallEffects.EffectSpec.bnd
  cases h2 : (spec.renameM sub).cov wp ρ₂ h l with
  | nil =>
    have hnoKept : ∀ e ∈ spec.entries, e.1.mem wp ρ₁ h l = true → e.1.renameM sub = none := by
      intro e he hm
      cases hr : e.1.renameM sub with
      | none => rfl
      | some r' =>
        have hmem2 : e.2.max droppedMax ∈ (spec.renameM sub).cov wp ρ₂ h l := by
          rw [hcov2]
          refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_filterMap.mpr ⟨e, he, by simp [hr]⟩
          · exact effectRegion_renameM_mem_orInert hsub hr hm
        rw [h2] at hmem2; cases hmem2
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => exact Change.le_max_left spec.dflt droppedMax
    | cons c cs =>
      refine CallEffects.maxChanges_le_of_all fun d hd => ?_
      rw [← h1] at hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨heS, hm⟩ := List.mem_filter.mp he
      exact change_le_trans_local (foldr_droppedMax_ge_local spec.entries heS (hnoKept e heS hm))
        (Change.le_max_right spec.dflt droppedMax)
  | cons c₂ cs₂ =>
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => simp [hdflt, Change.le, Change.rank]
    | cons c₁ cs₁ =>
      have hc₂Mem : c₂ ∈ (spec.renameM sub).cov wp ρ₂ h l := by rw [h2]; exact List.mem_cons_self ..
      rw [hcov2] at hc₂Mem
      obtain ⟨⟨r₂, c₂'⟩, hflt, rfl⟩ := List.mem_map.mp hc₂Mem
      obtain ⟨hfm, _⟩ := List.mem_filter.mp hflt
      obtain ⟨e₂, _, hmap₂⟩ := List.mem_filterMap.mp hfm
      cases hr₂ : e₂.1.renameM sub with
      | none => simp [hr₂] at hmap₂
      | some r₂' =>
        simp only [hr₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap₂
        obtain ⟨rfl, rfl⟩ := hmap₂
        refine CallEffects.maxChanges_le_of_all fun d hd => ?_
        rw [← h1] at hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        obtain ⟨heS, hm⟩ := List.mem_filter.mp he
        cases hr : e.1.renameM sub with
        | some r' =>
          have hmem2 : e.2.max droppedMax ∈ e₂.2.max droppedMax :: cs₂ := by
            rw [← h2, hcov2]
            refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_filterMap.mpr ⟨e, heS, by simp [hr]⟩
            · exact effectRegion_renameM_mem_orInert hsub hr hm
          exact change_le_trans_local (Change.le_max_left e.2 droppedMax) (CallEffects.maxChanges_ge_mem hmem2)
        | none =>
          have hdm := foldr_droppedMax_ge_local spec.entries heS hr
          have hle2 : droppedMax.le (e₂.2.max droppedMax) = true := Change.le_max_right _ _
          exact change_le_trans_local hdm (change_le_trans_local hle2 (CallEffects.maxChanges_ge_mem (List.mem_cons_self ..)))

private theorem rebaseBaseRegionPath_mem {sub : Nat → Option (Nat × List String)} {ρ₁ ρ₂ : Env} {h : Heap}
    (hsub : ∀ x y q, sub x = some (y, q) →
      HeapKnowledge.readPath h (ρ₂ y) q = some (ρ₁ x) ∨
      (q = [] ∧ fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {r r' : Region} (hr : rebaseBaseRegionPath sub r = some r') {l : Nat}
    (hmem : r.mem ρ₁ h l = true) : r'.mem ρ₂ h l = true := by
  cases r with
  | cls c | all | allFields => cases hr; exact hmem
  | field x k =>
    simp only [rebaseBaseRegionPath, Option.map_eq_some_iff] at hr
    obtain ⟨⟨y, q⟩, hx, rfl⟩ := hr
    rcases hsub x y q hx with hrp | ⟨rfl, hin⟩
    · cases q with
      | nil =>
        simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
        simpa [Region.mem, hrp] using hmem
      | cons f qs =>
        simpa [Region.mem, hrp] using hmem
    · rw [inert_no_regionMem hin rfl] at hmem; cases hmem
  | fields x =>
    simp only [rebaseBaseRegionPath, Option.map_eq_some_iff] at hr
    obtain ⟨⟨y, q⟩, hx, rfl⟩ := hr
    rcases hsub x y q hx with hrp | ⟨rfl, hin⟩
    · cases q with
      | nil =>
        simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
        simpa [Region.mem, hrp] using hmem
      | cons f qs =>
        simpa [Region.mem, hrp] using hmem
    · rw [inert_no_regionMem hin rfl] at hmem; cases hmem
  | cells x =>
    simp only [rebaseBaseRegionPath, Option.map_eq_some_iff] at hr
    obtain ⟨⟨y, q⟩, hx, rfl⟩ := hr
    rcases hsub x y q hx with hrp | ⟨rfl, hin⟩
    · cases q with
      | nil =>
        simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
        simpa [Region.mem, hrp] using hmem
      | cons f qs =>
        simpa [Region.mem, hrp] using hmem
    · rw [inert_no_regionMem hin rfl] at hmem; cases hmem
  | viewBuffer x p =>
    simp only [rebaseBaseRegionPath, Option.map_eq_some_iff] at hr
    obtain ⟨⟨y, q⟩, hx, rfl⟩ := hr
    rcases hsub x y q hx with hrp | ⟨rfl, hin⟩
    · simpa [Region.mem, Footprints.readPath_append, hrp] using hmem
    · rw [inert_no_viewBufferMem hin] at hmem; cases hmem
  | path x p k | pathFields x p | pathCells x p | spine x p | elemSpines x p =>
    simp only [rebaseBaseRegionPath, Option.map_eq_some_iff] at hr
    obtain ⟨⟨y, q⟩, hx, rfl⟩ := hr
    rcases hsub x y q hx with hrp | ⟨rfl, hin⟩
    · simpa [Region.mem, Footprints.readPath_append, hrp] using hmem
    · rw [inert_no_regionMem hin rfl] at hmem; cases hmem

private theorem rebaseRegionPath_mem {sub : Nat → Option (Nat × List String)} {wp : WorldPreds} {ρ₁ ρ₂ : Env} {h : Heap}
    (hsub : ∀ x y q, sub x = some (y, q) →
      HeapKnowledge.readPath h (ρ₂ y) q = some (ρ₁ x) ∨
      (q = [] ∧ fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {R R' : CallEffects.EffectRegion} (hR : rebaseRegionPath sub R = some R') {l : Nat}
    (hmem : R.mem wp ρ₁ h l = true) : R'.mem wp ρ₂ h l = true := by
  cases R with
  | base r =>
    simp only [rebaseRegionPath, Option.map_eq_some_iff] at hR
    obtain ⟨r', hr, rfl⟩ := hR
    exact rebaseBaseRegionPath_mem hsub hr hmem
  | reach x acc =>
    simp only [rebaseRegionPath] at hR
    cases hx : sub x with
    | none => simp [hx] at hR
    | some p =>
      rcases p with ⟨y, q⟩
      cases q with
      | nil =>
        simp only [hx, Option.some.injEq] at hR; subst hR
        rcases hsub x y [] hx with hrp | ⟨-, hin⟩
        · simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
          simpa [CallEffects.EffectRegion.mem, CallEffects.reachMem, hrp] using hmem
        · have hfalse := inert_no_reachMem (acc := acc) (h := h) (l := l) hin
          simp [CallEffects.EffectRegion.mem, hfalse] at hmem
      | cons _ _ => simp [hx] at hR
  | modState | fields =>
    cases hR; exact hmem

private theorem foldr_droppedMax_ge_path {sub : Nat → Option (Nat × List String)} :
    ∀ (es : List (CallEffects.EffectRegion × Change)) {e : CallEffects.EffectRegion × Change},
      e ∈ es → rebaseRegionPath sub e.1 = none →
      e.2.le (es.foldr (fun p acc => match rebaseRegionPath sub p.1 with | some _ => acc | none => p.2.max acc) .keep) = true
  | [], _, hm, _ => by cases hm
  | p :: es, e, hm, hnone => by
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with rfl | hm
    · rw [hnone]; exact Change.le_max_left e.2 _
    · have ih := foldr_droppedMax_ge_path es hm hnone
      cases rebaseRegionPath sub p.1 with
      | some _ => exact ih
      | none => exact change_le_trans_local ih (Change.le_max_right p.2 _)

private theorem bnd_rebaseSpecPath_le {sub : Nat → Option (Nat × List String)} {wp : WorldPreds} {ρ₁ ρ₂ : Env} {h : Heap}
    (hsub : ∀ x y q, sub x = some (y, q) →
      HeapKnowledge.readPath h (ρ₂ y) q = some (ρ₁ x) ∨
      (q = [] ∧ fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {spec : CallEffects.EffectSpec} (hdflt : spec.dflt = .keep) (l : Nat) :
    (spec.bnd wp ρ₁ h l).le ((rebaseSpecPath sub spec).bnd wp ρ₂ h l) = true := by
  let droppedMax := spec.entries.foldr (fun e acc =>
    match rebaseRegionPath sub e.1 with | some _ => acc | none => e.2.max acc) .keep
  have hcov2 : (rebaseSpecPath sub spec).cov wp ρ₂ h l =
      ((spec.entries.filterMap fun (e : CallEffects.EffectRegion × Change) =>
        (rebaseRegionPath sub e.1).map fun r' => (r', e.2.max droppedMax)).filter
        (fun e => e.1.mem wp ρ₂ h l)).map Prod.snd := rfl
  unfold CallEffects.EffectSpec.bnd
  cases h2 : (rebaseSpecPath sub spec).cov wp ρ₂ h l with
  | nil =>
    have hnoKept : ∀ e ∈ spec.entries, e.1.mem wp ρ₁ h l = true → rebaseRegionPath sub e.1 = none := by
      intro e he hm
      cases hr : rebaseRegionPath sub e.1 with
      | none => rfl
      | some r' =>
        have hmem2 : e.2.max droppedMax ∈ (rebaseSpecPath sub spec).cov wp ρ₂ h l := by
          rw [hcov2]
          refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_filterMap.mpr ⟨e, he, by simp [hr]⟩
          · exact rebaseRegionPath_mem hsub hr hm
        rw [h2] at hmem2; cases hmem2
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => exact Change.le_max_left spec.dflt droppedMax
    | cons c cs =>
      refine CallEffects.maxChanges_le_of_all fun d hd => ?_
      rw [← h1] at hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨heS, hm⟩ := List.mem_filter.mp he
      exact change_le_trans_local (foldr_droppedMax_ge_path spec.entries heS (hnoKept e heS hm))
        (Change.le_max_right spec.dflt droppedMax)
  | cons c₂ cs₂ =>
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => simp [hdflt, Change.le, Change.rank]
    | cons c₁ cs₁ =>
      have hc₂Mem : c₂ ∈ (rebaseSpecPath sub spec).cov wp ρ₂ h l := by rw [h2]; exact List.mem_cons_self ..
      rw [hcov2] at hc₂Mem
      obtain ⟨⟨r₂, c₂'⟩, hflt, rfl⟩ := List.mem_map.mp hc₂Mem
      obtain ⟨hfm, _⟩ := List.mem_filter.mp hflt
      obtain ⟨e₂, _, hmap₂⟩ := List.mem_filterMap.mp hfm
      cases hr₂ : rebaseRegionPath sub e₂.1 with
      | none => simp [hr₂] at hmap₂
      | some r₂' =>
        simp only [hr₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap₂
        obtain ⟨rfl, rfl⟩ := hmap₂
        refine CallEffects.maxChanges_le_of_all fun d hd => ?_
        rw [← h1] at hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        obtain ⟨heS, hm⟩ := List.mem_filter.mp he
        cases hr : rebaseRegionPath sub e.1 with
        | some r' =>
          have hmem2 : e.2.max droppedMax ∈ e₂.2.max droppedMax :: cs₂ := by
            rw [← h2, hcov2]
            refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_filterMap.mpr ⟨e, heS, by simp [hr]⟩
            · exact rebaseRegionPath_mem hsub hr hm
          exact change_le_trans_local (Change.le_max_left e.2 droppedMax) (CallEffects.maxChanges_ge_mem hmem2)
        | none =>
          have hdm := foldr_droppedMax_ge_path spec.entries heS hr
          have hle2 : droppedMax.le (e₂.2.max droppedMax) = true := Change.le_max_right _ _
          exact change_le_trans_local hdm (change_le_trans_local hle2 (CallEffects.maxChanges_ge_mem (List.mem_cons_self ..)))

/-- Pointwise bound entailment for `rewriteSpecWith` on all `l < initial.length`. -/
theorem rewriteSpecWith_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {slotOf : Nat → Option Nat}
    {isInertPos : Nat → Bool} {csp : CallEffects.EffectSpec}
    (hpos : 0 < n) (hW : WorldAdm W)
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W)
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hinPos : ∀ p, isInertPos p = true → fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hff : ∀ p ∈ pre.freshFields, FieldFresh initial.length h (ρ p.1) p.2)
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (WorldPreds.ofWorld W) σ h l).le ((rewriteSpecWith pre slotOf csp isInertPos).bnd (WorldPreds.ofWorld W) σ h l) = true := by
  have hmem_pres : ∀ e ∈ csp.entries, e.1.mem (WorldPreds.ofWorld W) σ h l = true →
      ∃ e' ∈ (rewriteSpecWith pre slotOf csp isInertPos).entries, e'.1.mem (WorldPreds.ofWorld W) σ h l = true ∧ e'.2 = e.2 := by
    intro ⟨R, δ⟩ he hm
    cases hre : rewriteSpecEntry csp.dflt pre slotOf isInertPos (R, δ) with
    | some e' =>
      refine ⟨e', List.mem_filterMap.mpr ⟨(R, δ), he, hre⟩, ?_, (rewriteSpecEntry_props hre).1⟩
      cases R with
      | base r =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · cases hre
        · cases r with
          | spine p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
                  List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hma_s⟩ := hcond
                have hcf := hma s hma_s; rw [← hslot p s hs] at hcf
                have hc0 := hcf.spine_mem_confined hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | viewBuffer p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
                  List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hmv_s⟩ := hcond
                have hcb := hmv s hmv_s; rw [← hslot p s hs] at hcb
                have hc0 := hcb.viewBuffer_mem_confined hok₀ hok hroles hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | cells p =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.cells_mem_confined hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | pathCells p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.cells_mem_confined hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | field p k =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.field_mem_confined (h := h) hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | path p q k =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · cases hre
              · split at hre
                · rename_i hcond; cases hre
                  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true, List.contains_iff_mem] at hcond
                  obtain ⟨⟨rfl, -⟩, s, hs, hms⟩ := hcond
                  have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                  have hc0 := hcf.field_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                  simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
                · cases hre; exact hm
          | fields p =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.fields_mem_confined (h := h) hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | pathFields p q =>
            cases q with
            | nil =>
              dsimp only at hre
              split at hre
              · cases hre
              · split at hre
                · rename_i hcond; cases hre
                  simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                  obtain ⟨-, s, hs, hms⟩ := hcond
                  have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                  have hc0 := hcf.fields_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                  simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
                · cases hre; exact hm
            | cons _ _ => dsimp only at hre; cases hre; exact hm
          | _ => dsimp only at hre; cases hre; exact hm
      | reach p acc =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · cases hre
        · cases hre; exact hm
      | modState | fields => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
    | none =>
      exfalso
      cases R with
      | base r =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · rename_i hin_cond
          obtain ⟨p, hp, hin_s⟩ := option_any_eq_true hin_cond
          have hfalse := inert_no_regionMem (h := h) (l := l) (hinPos p hin_s) hp
          simp only [EffectRegion.mem, hfalse] at hm; cases hm
        · cases r with
          | spine p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hms
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => simp [hrp] at hm
              | some u =>
                rw [hrp] at hm; dsimp only at hm
                rcases hms with hfv_s | ⟨rfl, hfa_or_n⟩
                · have hfv_u := hfv (s, q) hfv_s u (by rwa [← hslot p s hs])
                  have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                  have hfalse := hfv_u.no_old_spine hok₀ hok hroles hru hlt₀
                  rw [hfalse] at hm; cases hm
                · simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp
                  have hfr_or : FreshArrOrInert initial.length h (ρ s) := by
                    rcases hfa_or_n with hfa_s | hfan_s
                    · exact .inl (hfa s hfa_s)
                    · exact hfan s hfan_s
                  rcases hfr_or with ⟨⟨sp0, ls, hsp, hge, -, -⟩, -⟩ | ⟨hfs_u, hds_u⟩
                  · rw [← hslot p s hs] at hsp
                    have ⟨_, hsp_el⟩ := spineOf_elements_of_refsOk (hσ p) hsp
                    rw [hsp_el] at hm
                    have hspl : sp0 = l := Option.some.inj (beq_iff_eq.mp hm)
                    omega
                  · rw [← hslot p s hs] at hfs_u hds_u
                    cases hu : σ p with
                    | objAt fs cd oid =>
                      rw [hu] at hfs_u hds_u hm
                      simp only [fieldsOf] at hfs_u
                      cases cd with
                      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds_u
                      | _ => simp [HeapKnowledge.elementsOf, hfs_u] at hm
                    | _ => rw [hu] at hm; simp [HeapKnowledge.elementsOf] at hm
            · split at hre <;> cases hre
          | viewBuffer p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              rcases Bool.or_eq_true_iff.mp hfr with hip | hopt
              · have hfalse := inert_no_viewBufferMem (h := h) (l := l) (q := q) (hinPos p hip)
                simp only [EffectRegion.mem, hfalse] at hm; cases hm
              · obtain ⟨s, hs, hfvs⟩ := option_any_eq_true hopt
                simp only [EffectRegion.mem, Region.mem] at hm
                cases hrp : HeapKnowledge.readPath h (σ p) q with
                  | none => simp [hrp] at hm
                  | some u =>
                    rw [hrp, Option.bind_some] at hm
                    have hfv_u := hfv (s, q) (List.contains_iff_mem.mp hfvs) u (by rwa [← hslot p s hs])
                    have hfalse := FreshViewOrInert.no_old_viewBuffer hok₀ hok hroles (σ := fun _ => u) (p := 0) hfv_u hlt₀
                    simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some] at hfalse
                    rw [hfalse] at hm; cases hm
            · split at hre <;> cases hre
          | cells p =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, List.contains_iff_mem] at hms
              have hmemc : some l ∈ spineCells h (σ p) := by simpa [EffectRegion.mem, Region.mem] using hm
              rcases hms with ((hfa_s | hfan_s) | hfv_s) | hfvc_s
              · have hfr := hfa s hfa_s; rw [← hslot p s hs] at hfr
                have := hfr.freshCells (hfr.noDescriptorSpine (hσ p)) l hmemc; omega
              · have hfn := hfan s hfan_s; rw [← hslot p s hs] at hfn
                have := hfn.freshCells (hσ p) l hmemc; omega
              · have hfv_u := hfv (s, []) hfv_s (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                have := hfv_u.freshCells hpos hW hok (hσ p) l hmemc; omega
              · have hfc := hfvc (s, []) hfvc_s (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                have := hfc l hmemc; omega
            · split at hre <;> cases hre
          | pathCells p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hms
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => rw [hrp] at hm; cases hm
              | some u =>
                rw [hrp] at hm
                have hmemc : some l ∈ spineCells h u := by simpa using hm
                rcases hms with (⟨rfl, hfa_or_n⟩ | hfv_s) | hfvc_s
                · simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp
                  rcases hfa_or_n with hfa_s | hfan_s
                  · have hfr := hfa s hfa_s; rw [← hslot p s hs] at hfr
                    have := hfr.freshCells (hfr.noDescriptorSpine (hσ p)) l hmemc; omega
                  · have hfn := hfan s hfan_s; rw [← hslot p s hs] at hfn
                    have := hfn.freshCells (hσ p) l hmemc; omega
                · have hfv_u := hfv (s, q) hfv_s u (by rwa [← hslot p s hs])
                  have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                  have := hfv_u.freshCells hpos hW hok hru l hmemc; omega
                · have hfc := hfvc (s, q) hfvc_s u (by rwa [← hslot p s hs])
                  have := hfc l hmemc; omega
            · split at hre <;> cases hre
          | field p k =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              rcases Bool.or_eq_true_iff.mp hfr with hfo_s | hfa_s
              · obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                exact freshObjectAt_not_old_field h hlt₀ (by simpa [EffectRegion.mem, Region.mem] using hm)
              · simp only [Bool.and_eq_true, beq_iff_eq] at hfa_s
                obtain ⟨rfl, hfr'⟩ := hfa_s
                obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr'
                rcases Bool.or_eq_true_iff.mp hms with hfa_or_n | hfv_s
                · have hif : FreshIfSpine initial.length (σ p) := by
                    rw [hslot p s hs]
                    rcases Bool.or_eq_true_iff.mp hfa_or_n with h1 | h2
                    · exact (hfa s (List.contains_iff_mem.mp h1)).freshAt.ifSpine
                    · exact (hfan s (List.contains_iff_mem.mp h2)).freshIfSpine
                  simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
                  have hsp : spineOf (σ p) = some l := by
                    cases hu : σ p with
                    | objAt fs cd oid => rw [hu] at hm; simpa [spineOf, fieldsOf] using hm
                    | _ => rw [hu] at hm; simp [fieldsOf] at hm
                  have := hif l hsp; omega
                · have hfv_u := hfv (s, []) (List.contains_iff_mem.mp hfv_s) (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                  have hnone := hfv_u.no_arraySpineKey (hσ p)
                  simp [EffectRegion.mem, Region.mem, hnone] at hm
            · split at hre <;> cases hre
          | path p q k =>
            dsimp only at hre
            split at hre
            · rename_i hfv_cond
              simp only [Bool.and_eq_true, beq_iff_eq] at hfv_cond
              obtain ⟨rfl, hfv_opt⟩ := hfv_cond
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfv_opt
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => simp [hrp] at hm
              | some u =>
                rw [hrp] at hm
                rcases Bool.or_eq_true_iff.mp hms with hfv_b | hff_b
                · have hfv_u := hfv (s, q) (List.contains_iff_mem.mp hfv_b) u (by rwa [← hslot p s hs])
                  have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                  have hnone := hfv_u.no_arraySpineKey hru
                  simp [hnone] at hm
                · cases q with
                  | nil => simp [hasFreshFieldPath] at hff_b
                  | cons f rest =>
                    cases rest with
                    | nil =>
                      simp only [hasFreshFieldPath] at hff_b
                      have hff_u := hff (s, f) (List.contains_iff_mem.mp hff_b) u (by rwa [← hslot p s hs])
                      simp only [beq_iff_eq] at hm
                      have hsp : spineOf u = some l := by
                        cases hu : u with
                        | objAt fs cd oid => rw [hu] at hm; simpa [spineOf, fieldsOf] using hm
                        | _ => rw [hu] at hm; simp [fieldsOf] at hm
                      have := hff_u l hsp; omega
                    | cons _ _ => simp [hasFreshFieldPath] at hff_b
            · split at hre
              · rename_i hfr
                simp only [Bool.and_eq_true, List.isEmpty_iff] at hfr
                obtain ⟨rfl, hfr'⟩ := hfr
                rcases Bool.or_eq_true_iff.mp hfr' with hfo_s | hfa_s
                · obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                  have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                  exact freshObjectAt_not_old_field h hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                · simp only [Bool.and_eq_true, beq_iff_eq] at hfa_s
                  obtain ⟨rfl, hfr''⟩ := hfa_s
                  obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr''
                  have hif : FreshIfSpine initial.length (σ p) := by
                    rw [hslot p s hs]
                    rcases Bool.or_eq_true_iff.mp hms with h1 | h2
                    · exact (hfa s (List.contains_iff_mem.mp h1)).freshAt.ifSpine
                    · exact (hfan s (List.contains_iff_mem.mp h2)).freshIfSpine
                  simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  have hsp : spineOf (σ p) = some l := by
                    cases hu : σ p with
                    | objAt fs cd oid => rw [hu] at hm; simpa [spineOf, fieldsOf] using hm
                    | _ => rw [hu] at hm; simp [fieldsOf] at hm
                  have := hif l hsp; omega
              · split at hre <;> cases hre
          | fields p =>
            dsimp only at hre
            split at hre
            · rename_i hfo_s
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
              have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
              exact freshObjectAt_not_old_fields h hlt₀ (by simpa [EffectRegion.mem, Region.mem] using hm)
            · split at hre <;> cases hre
          | pathFields p q =>
            cases q with
            | nil =>
              dsimp only at hre
              split at hre
              · rename_i hfo_s
                obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                exact freshObjectAt_not_old_fields h hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
              · split at hre <;> cases hre
            | cons _ _ => dsimp only at hre; cases hre
          | _ => dsimp only at hre; cases hre
      | reach p acc =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · rename_i hin_cond
          have hfalse := inert_no_reachMem (acc := acc) (h := h) (l := l) (hinPos p hin_cond)
          simp only [EffectRegion.mem, hfalse] at hm; cases hm
        · cases hre
      | modState | fields => simp [rewriteSpecEntry] at hre
  unfold EffectSpec.bnd
  cases hc1 : csp.cov (WorldPreds.ofWorld W) σ h l with
  | nil =>
    cases hc2 : (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l with
    | nil => simp only [rewriteSpecWith]; cases csp.dflt <;> rfl
    | cons c2 cs2 =>
      have hc2_mem : c2 ∈ (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l := by rw [hc2]; exact .head _
      obtain ⟨e', he', hce'⟩ := List.mem_map.mp hc2_mem
      obtain ⟨he'm, hm'⟩ := List.mem_filter.mp he'
      obtain ⟨⟨R, δ⟩, heS, hre⟩ := List.mem_filterMap.mp he'm
      have hge_dflt : csp.dflt.le e'.2 = true := by
        cases hEq : (e' == (R, δ)) with
        | true =>
          have := eq_of_beq hEq; subst this
          have hmem1 : δ ∈ csp.cov (WorldPreds.ofWorld W) σ h l :=
            List.mem_map.mpr ⟨(R, δ), List.mem_filter.mpr ⟨heS, hm'⟩, rfl⟩
          rw [hc1] at hmem1; cases hmem1
        | false =>
          exact (rewriteSpecEntry_props hre).2 (fun heq => by simp [heq] at hEq)
      rw [hce'] at hge_dflt
      exact change_le_trans_local hge_dflt (maxChanges_ge_mem (cs := c2 :: cs2) (.head _))
  | cons c1 cs1 =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hd_mem : d ∈ csp.cov (WorldPreds.ofWorld W) σ h l := by rw [hc1]; exact hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd_mem
    obtain ⟨heS, hme⟩ := List.mem_filter.mp he
    obtain ⟨e', he'm, hme', hdeq⟩ := hmem_pres e heS hme
    have hmem2 : e.2 ∈ (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l :=
      List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he'm, hme'⟩, hdeq⟩
    cases hc2 : (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l with
    | nil => rw [hc2] at hmem2; cases hmem2
    | cons x xs => rw [hc2] at hmem2; exact maxChanges_ge_mem hmem2

theorem widenNonSpineSpec_bnd_le {n : Nat} {W : WorldT n} {h : Heap}
    {wp : WorldPreds} {σ : Env} {allowAllFields allowFields allowViews : Change → Bool} {csp : CallEffects.EffectSpec}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W l) {l : Nat} (hlt : l < h.length) :
    (csp.bnd wp σ h l).le ((widenNonSpineSpec allowAllFields allowFields allowViews csp).bnd wp σ h l) = true := by
  have hmem : ∀ e ∈ csp.entries, e.1.mem wp σ h l = true →
      ∃ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries, e'.1.mem wp σ h l = true ∧ e'.2 = e.2 := by
    intro ⟨R, δ⟩ he hm
    refine ⟨widenNonSpineEntry csp.dflt allowAllFields allowFields allowViews (R, δ), List.mem_map.mpr ⟨(R, δ), he, rfl⟩, ?_, ?_⟩
    · cases R with
      | base r =>
        have hrm : r.mem σ h l = true := by simpa [EffectRegion.mem] using hm
        cases r with
        | viewBuffer x p =>
          simp only [widenNonSpineEntry]
          split
          · simp only [Footprints.Region.mem] at hrm
            simp only [EffectRegion.mem, Footprints.Region.mem]
            split at hrm
            · split at hrm
              · rename_i hget; rw [hget]; rfl
              · cases hrm
            · cases hrm
          · exact hm
        | _ =>
          simp only [widenNonSpineEntry]
          split
          · rename_i hcond
            have hnf := (Bool.and_eq_true_iff.mp hcond).2
            split
            · simp [EffectRegion.mem, hwpEq l, nonSpineField_isFieldLoc hok hσ hnf hlt hrm]
            · split
              · simpa [EffectRegion.mem] using nonSpineField_mem_allFields hok hσ hnf hlt hrm
              · exact hm
          · exact hm
      | reach _ _ | modState | fields => exact hm
    · cases R with
      | base r =>
        cases r with
        | viewBuffer _ _ => simp only [widenNonSpineEntry]; split <;> rfl
        | _ => simp only [widenNonSpineEntry]; split <;> (try split) <;> (try split) <;> rfl
      | reach _ _ | modState | fields => rfl
  have hdflt_le : ∀ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries,
      e' ∉ csp.entries → csp.dflt.le e'.2 = true := by
    intro e' he' hnot
    obtain ⟨⟨R, δ⟩, he, rfl⟩ := List.mem_map.mp he'
    cases R with
    | base r =>
      cases r with
      | viewBuffer x p =>
        simp only [widenNonSpineEntry] at hnot ⊢
        by_cases hcond : (csp.dflt.le δ && allowViews δ) = true
        · simp only [hcond, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
        · simp only [hcond] at hnot; exact False.elim (hnot he)
      | _ =>
        simp only [widenNonSpineEntry] at hnot ⊢
        split at hnot
        · rename_i hcond
          simp only [hcond, ↓reduceIte]
          split at hnot
          · rename_i h1; simp only [h1, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
          · rename_i h1; simp only [h1]
            split at hnot
            · rename_i h2; simp only [h2, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
            · exact False.elim (hnot he)
        · exact False.elim (hnot he)
    | reach _ _ | modState | fields => exact False.elim (hnot he)
  unfold EffectSpec.bnd
  cases hc1 : csp.cov wp σ h l with
  | nil =>
    cases hc2 : (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l with
    | nil => simp only [widenNonSpineSpec]; cases csp.dflt <;> rfl
    | cons c2 cs2 =>
      have hc2_mem : c2 ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l := by rw [hc2]; exact .head _
      obtain ⟨e', he', hm', rfl⟩ : ∃ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries, e'.1.mem wp σ h l = true ∧ e'.2 = c2 := by
        simpa [EffectSpec.cov] using hc2_mem
      have hle_c2 : csp.dflt.le e'.2 = true := by
        by_cases hin : e' ∈ csp.entries
        · have : e'.2 ∈ csp.cov wp σ h l := List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨hin, hm'⟩, rfl⟩
          rw [hc1] at this; cases this
        · exact hdflt_le e' he' hin
      exact change_le_trans_local hle_c2 (maxChanges_ge_mem (cs := e'.2 :: cs2) (.head _))
  | cons c1 cs1 =>
    refine maxChanges_le_of_all fun c hc => ?_
    have hc_mem : c ∈ csp.cov wp σ h l := by rw [hc1]; exact hc
    obtain ⟨e, he, hm, rfl⟩ : ∃ e ∈ csp.entries, e.1.mem wp σ h l = true ∧ e.2 = c := by
      simpa [EffectSpec.cov] using hc_mem
    obtain ⟨e', he', hm', heq⟩ := hmem e he hm
    have hmem2 : e.2 ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l :=
      List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he', hm'⟩, heq⟩
    cases hc2 : (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l with
    | nil => rw [hc2] at hmem2; cases hmem2
    | cons c2 cs2 => rw [hc2] at hmem2; exact maxChanges_ge_mem hmem2

private theorem rewriteCalleeSpec_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {isInert : Nat → Bool} {t : Tm} {csp : CallEffects.EffectSpec}
    (hpos : 0 < n) (hW : WorldAdm W)
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W)
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, callPosSlot t p = some s → σ p = ρ s)
    (hinPos : ∀ p, callPosInertLit t p = true → fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hin : ∀ j, isInert j = true → fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hff : ∀ p ∈ pre.freshFields, FieldFresh initial.length h (ρ p.1) p.2)
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (WorldPreds.ofWorld W) σ h l).le ((rewriteCalleeSpec pre isInert t csp).bnd (WorldPreds.ofWorld W) σ h l) = true :=
  rewriteSpecWith_bnd_le hpos hW hok₀ hok hroles hmod hσ hslot
    (fun p hp => by
      rcases Bool.or_eq_true_iff.mp hp with hlit | hopt
      · exact hinPos p hlit
      · obtain ⟨s, hs, his⟩ := option_any_eq_true hopt
        rw [hslot p s hs]; exact hin s his)
    hfa hfan hfo hfv hfvc hmo hma hmv hff hlt₀

/-- Lookup in `slots base ks` for a duplicate-free key list `ks` returns `base + idx`. -/
private theorem slots_lookup_of_nodup : ∀ (ks : List PropKey) (base idx : Nat) (k : PropKey),
    noDupKeys ks = true → ks[idx]? = some k →
    (slots base ks).lookup k = some (base + idx)
  | [], _, _, _, _, hget => by simp at hget
  | k0 :: rest, base, idx, k, hnd, hget => by
    simp only [noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [slots]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      have hne : (k == k0) = false := by
        cases h : (k == k0) with
        | false => rfl
        | true =>
          have := beq_iff_eq.mp h; subst this
          have hmem : rest.contains k = true := List.contains_iff_mem.mpr (List.mem_of_getElem? hget)
          rw [hnd.1] at hmem; cases hmem
      simp only [slots, List.lookup, hne]
      have ih := slots_lookup_of_nodup rest (base + 1) idx' k hnd.2 hget
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Evaluating `.makeAt .absent ks (es.map ...)` where every `e ∈ es` is `.var u`
produces an object whose `f`-field reads `ρ u` in `h'`. -/
theorem steps_makeObj_field_read {k : Nat} {h h' : Heap} {ρ : Env} {ks : List PropKey}
    {es : List Tm} {v : Val} {width : Nat}
    (hlen_eq : ks.length = es.length)
    (hnd : noDupKeys ks = true)
    (hvars : ∀ e ∈ es, ∃ u, e = .var u ∧ u < width)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent ks (instantiateArgs 0 ρ es)) h' v) :
    ∀ {f : String} {u : Nat}, (.str f, .var u) ∈ ks.zip es →
      HeapKnowledge.readPath h' v [f] = some (ρ u) := by
  have hvals : ∀ a ∈ instantiateArgs 0 ρ es, isVal a = true := by
    intro a ha
    have : a ∈ es.map (instantiate 0 ρ) := by simpa [instantiateArgs_eq_map] using ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
    obtain ⟨u, rfl, hult⟩ := hvars e he
    exact hval_lt u hult
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | makeArg ha _ hs1 =>
      intro _ _ _
      exact False.elim (value_no_step (hvals _ (List.mem_of_getElem? ha)) hs1)
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length ks) .absent (h.length + (instantiateArgs 0 ρ es).length)) = true := rfl
      cases hrest with
      | refl =>
        intro f u hmem
        obtain ⟨idx, hidx, hpair⟩ := List.mem_iff_getElem.mp hmem
        have hidx_ks : idx < ks.length := by rw [List.length_zip] at hidx; omega
        have hidx_es : idx < es.length := by omega
        have hks_get : ks[idx]? = some (.str f) := by
          rw [List.getElem?_eq_getElem hidx_ks]
          have := congrArg Prod.fst hpair; simpa [List.getElem_zip] using this
        have hes_get : es[idx]? = some (.var u) := by
          rw [List.getElem?_eq_getElem hidx_es]
          have := congrArg Prod.snd hpair; simpa [List.getElem_zip] using this
        have hlk := slots_lookup_of_nodup ks h.length idx (.str f) hnd hks_get
        have hget : ((h ++ instantiateArgs 0 ρ es) ++ [.nul])[h.length + idx]? = some (ρ u) := by
          have hlen_inst : (instantiateArgs 0 ρ es).length = es.length := by
            simp [instantiateArgs_eq_map]
          have hlt1 : h.length + idx < (h ++ instantiateArgs 0 ρ es).length := by
            rw [List.length_append, hlen_inst]; omega
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, instantiateArgs_eq_map, List.getElem?_map, hes_get,
            Option.map_some, instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        simp only [HeapKnowledge.readPath, hlk, hget]
      | next hs2 _ => intro _ _ _; exact False.elim (value_no_step hv0 hs2)

/-- Reading own field `.str f` on a typed slot `j` satisfying `fieldOperand (expand G A) (.str f)`
evaluates via `readField` and returns `HeapKnowledge.readPath h (ρ j) [f] = some v`. -/
theorem steps_readField_of_fieldOperand {G : NormalGraph ι} {Γ : List (Ty ι)}
    {n k : Nat} {W : WorldT n} {h h' : Heap} {ρ : Env} {j : Nat} {A : Ty ι} {f : String} {v : Val}
    (he : EnvOk G Γ ρ n W) (hhv : Confinement.HeapVals h)
    (hA : Γ[j]? = some A) (hplain : G.plainTy A = true)
    (hop : HeapExpressionRules.fieldOperand (expand G A) (.str f) = true)
    (hv : isVal v = true) (hst : Steps k h (.readAt (.str f) (ρ j)) h' v) :
    h' = h ∧ ∃ fs cd oid loc, ρ j = .objAt fs cd oid ∧ fs.lookup (.str f) = some loc ∧ h[loc]? = some v := by
  have hj_sem := he.2 j A hA
  obtain ⟨cl, hcl, hsem, -⟩ := (PositiveRules.expand_sem G A hplain n W (ρ j)).mp hj_sem
  simp only [HeapExpressionRules.fieldOperand, Bool.and_eq_true, List.all_eq_true] at hop
  have hcf := hop.2 cl hcl
  obtain ⟨_, fs, cd, oid, loc, _, hobj, hlk, -, -, -⟩ := HeapExpressionRules.clauseField_typed hcl hcf hsem
  rw [hobj] at hst
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | readC hs1 => exact absurd hs1 (value_no_step rfl)
    | readField hfd hlu =>
      rw [hlk] at hfd; cases hfd
      cases hrest with
      | refl => exact ⟨rfl, fs, cd, oid, loc, hobj, hlk, hlu⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (hhv loc _ hlu))
    | readProto hnone _ _ => rw [hlk] at hnone; cases hnone
    | readMissing hnone _ => rw [hlk] at hnone; cases hnone

theorem isPureValArg_isVal {width : Nat} {ρ : Env}
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true) :
    ∀ {a : Tm}, isPureValArg width a = true → isVal (instantiate 0 ρ a) = true
  | .var j, h => by simp only [isPureValArg, decide_eq_true_eq] at h; exact hval_lt j h
  | .nul, _ | .undef, _ | .tru, _ | .fls, _ | .num _, _ | .str _, _ | .bigint _, _ | .sym _, _ => rfl
  | .objAt .., h | .arr _, h | .viewSpine .., h | .readAt .., h | .writeAt .., h
  | .makeAt .., h | .invoke .., h | .construct .., h | .letE .., h | .arith .., h
  | .arrLit _, h | .elemAt .., h | .setElem .., h | .truncSpine .., h | .lenOf _, h | .spread _, h
  | .throw _, h | .merge .., h | .makeKey .., h | .goto .., h | .frame .., h => by
    simp [isPureValArg, isInertLit] at h

/-- Post-step satisfaction of all `SpecNode` invariants on `push v ρ` in `h'`. -/
structure PostHolds (spec : CallEffects.EffectSpec) {n₀ : Nat} (W₀ : WorldT n₀)
    (entry ρ : Env) (v : Val) (initial h' : Heap) (post : SpecNode) : Prop where
  holds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h'
  links : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1)
  freshSpines : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c', some c' ∈ ls → initial.length ≤ c'
  freshArr : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h' (push v ρ j)
  freshArrNull : ∀ j ∈ post.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j)
  freshObj : ∀ j ∈ post.freshObj, FreshObjOrInert initial.length (push v ρ j)
  freshObjExact : ∀ j ∈ post.freshObjExact, FreshObjectAt initial.length (push v ρ j)
  freshArrFields : ∀ j ∈ post.freshArrFields, FreshArrFieldsAt initial.length h' (push v ρ j)
  freshObjArr : ∀ j ∈ post.freshObjArr, FreshObjArrAt initial.length h' (push v ρ j)
  freshView : ∀ p ∈ post.freshView, ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
    FreshViewOrInert initial.length h' u
  freshViewCells : ∀ p ∈ post.freshViewCells, ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
    FreshCells initial.length h' u
  orFresh : ∀ p ∈ post.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1)
  orFreshCell : ∀ p ∈ post.orFreshCell,
    FreshObjectAt initial.length (push v ρ p.1) ∧
    ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
      h'[loc]? = some u ∧ OrFreshPath initial h' (entry p.2.1) p.2.2 u
  modOwned : ∀ j ∈ post.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j)
  modOwnedArr : ∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j)
  modOwnedView : ∀ j ∈ post.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h' (push v ρ j)
  modNested : ∀ j ∈ post.modNested, ConfinedNested initial.length W₀ (push v ρ j)
  modLazy : ∀ j ∈ post.modLazy,
    ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
    ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
      ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
        ConfinedOrFreshBuffer initial.length W₀ h' u
  modClosure : ∀ j ∈ post.modClosure, ConfinedClosure initial.length W₀ (push v ρ j)
  modGetFn : ∀ p ∈ post.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2)
  purePrefix : post.purePrefix = true → ∀ loc < initial.length, ∀ role,
    roleAt W₀ loc = some role → (role.kind = .field ∨ role.kind = .cell) → h'[loc]? = initial[loc]?
  spinesExtendPrefix : post.spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h' loc = true
  linkOrInert : ∀ p ∈ post.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none)
  freshFields : ∀ p ∈ post.freshFields, FieldFresh initial.length h' (push v ρ p.1) p.2

/-- Variant of `safe_steps_world` also exposing `0 < m` (since `k < n`). -/
private theorem safe_steps_world_pos {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m),
      0 < m ∧ WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h'
  | 0, 0, _, _, _, _, _, hlt, _, _, _, _ => by omega
  | 0, n + 1, W, _, _, _, _, _, hadm, hok, .refl, _ =>
    ⟨n + 1, Nat.le_refl _, W, Nat.zero_lt_succ n, by rw [trunc_id]; exact WExt_refl _, hadm, hok⟩
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hpos, hU, hadmU, hokU⟩ :=
        safe_steps_world_pos (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs'
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, hpos, WExt_trans htr1 hU, hadmU, hokU⟩

omit [DecidableEq ι] in
/-- A `FieldFresh` pair `(j, f)` kept by `stableFirst` or `nullishSlot`
survives any safe step (normal return or throw) via `HeapOk.stable_value`. -/
theorem keptFF_of_steps {G : NormalGraph ι} {Γ : List (Ty ι)} {t t' : Tm}
    {m k : Nat} {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {T : Fam}
    (he : EnvOk G Γ ρm s.n s.W)
    (hsafe : Safe (excOf G) T s.n s.W s.h t)
    (hsteps : Steps k s.h t h' t') (hkn : k < s.n)
    {j : Nat} {f : String}
    (hρeq : ρm j = ρ j)
    (hff : FieldFresh m s.h (ρ j) f)
    (hk : (HeapExpressionRules.stableFirst G Γ j f || ArgumentRegionFresh.nullishSlot G Γ j) = true) :
    FieldFresh m h' (ρ j) f := by
  obtain ⟨mU, hmU, U, hmU_pos, hWext, _, hokU⟩ := safe_steps_world_pos hkn s.adm s.ok hsteps hsafe
  rcases Bool.or_eq_true_iff.mp hk with hsf | hnl
  · unfold HeapExpressionRules.stableFirst at hsf
    cases hA : Γ[j]? with
    | none => rw [hA] at hsf; cases hsf
    | some A =>
      rw [hA] at hsf
      obtain hv0 | hv0 | ⟨flds, oid, hv0, hst⟩ :=
        HeapExpressionRules.stableFieldPresent_at hsf (he.2 j A hA)
      · rw [hρeq] at hv0; rw [hv0]; exact fieldFresh_of_fields rfl
      · rw [hρeq] at hv0; rw [hv0]; exact fieldFresh_of_fields rfl
      · rw [hρeq] at hv0
        intro u hu
        rw [hv0] at hu
        simp only [HeapKnowledge.readPath] at hu
        cases hlk : flds.lookup (.str f) with
        | none => rw [hlk] at hu; cases hu
        | some loc =>
          rw [hlk] at hu; dsimp only at hu
          obtain ⟨ctr, val, hwc, hcs⟩ := hst.present hlk
          have h0 : s.h[loc]? = some val := s.ok.stable_value s.pos hwc hcs
          have h1 : h'[loc]? = some val :=
            hokU.stable_value hmU_pos (WExt_lookup hWext (lookup_trunc hmU s.W loc ctr hwc)) (hcs.restrict hmU)
          rw [h1] at hu; simp only [Option.some.injEq] at hu; subst hu
          apply hff
          rw [hv0]; simp [HeapKnowledge.readPath, hlk, h0]
  · rcases ArgumentRegionFresh.nullishSlot_at hnl he with h0 | h0 <;>
      (rw [hρeq] at h0; rw [h0]; exact fieldFresh_of_fields rfl)

private theorem postHolds_copyReceiver {spec : CallEffects.EffectSpec} {n₀ : Nat} {W₀ : WorldT n₀}
    {entry ρ : Env} {v : Val} {initial h' : Heap} {post : SpecNode} {r : Nat}
    (hvr : v = ρ r) (hp : PostHolds spec W₀ entry ρ v initial h' post) :
    PostHolds spec W₀ entry ρ v initial h' (copyReceiverToResult r post) := by
  have h0r : push v ρ 0 = push v ρ (r + 1) := hvr
  refine ⟨hp.holds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.purePrefix, hp.spinesExtendPrefix, ?_, ?_⟩
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.links (r + 1, x, q) hm
    · exact hp.links p h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshSpines (r + 1) hm
    · exact hp.freshSpines j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshArr (r + 1) hm
    · exact hp.freshArr j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshArrNull (r + 1) hm
    · exact hp.freshArrNull j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObj (r + 1) hm
    · exact hp.freshObj j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObjExact (r + 1) hm
    · exact hp.freshObjExact j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshArrFields (r + 1) hm
    · exact hp.freshArrFields j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObjArr (r + 1) hm
    · exact hp.freshObjArr j h
  · intro p h u hu; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      exact hp.freshView (r + 1, q) hm u (by simpa [h0r] using hu)
    · exact hp.freshView p h u hu
  · intro p h u hu; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      exact hp.freshViewCells (r + 1, q) hm u (by simpa [h0r] using hu)
    · exact hp.freshViewCells p h u hu
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.orFresh (r + 1, x, q) hm
    · exact hp.orFresh p h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.orFreshCell (r + 1, x, q) hm
    · exact hp.orFreshCell p h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwned (r + 1) hm
    · exact hp.modOwned j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwnedArr (r + 1) hm
    · exact hp.modOwnedArr j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwnedView (r + 1) hm
    · exact hp.modOwnedView j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modNested (r + 1) hm
    · exact hp.modNested j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modLazy (r + 1) hm
    · exact hp.modLazy j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modClosure (r + 1) hm
    · exact hp.modClosure j h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, rs⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.modGetFn (r + 1, rs) hm
    · exact hp.modGetFn p h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.linkOrInert (r + 1, x) hm
    · exact hp.linkOrInert p h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, f⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.freshFields (r + 1, f) hm
    · exact hp.freshFields p h

theorem stepCheck_call_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {d : ProgramCertificates.Evidence ι} {eff : CallEffects.Effect}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat} {usePlainFresh : Bool} {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀}
    {ε : HeapKnowledge.EntryState} {ρ ρm : Env} {s : TolerantFrames.IndexedHeap}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {h' : Heap} {v : Val} {k : Nat}
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : ce.modOwnedArr ≠ [] → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hpf : usePlainFresh = true → PlainFreshAt s.W tbl l ρ s.h)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hinst_eq : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (_hadmU : WorldAdm U) (hokU : HeapOk mU U h')
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcf : callFitsSpec spec pub inWidth needExc (tbl.at l) (isInertSlot G c.context stepK extraInert) node.expression eff = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let pre := tbl.at l
    let sh := pre.shift
    let isInert := isInertSlot G c.context stepK extraInert
    let extOk := stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend
    let withinOk := stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin
    let keepNonConf := usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined
    let withinNonConf := withinOk || keepNonConf
    let keepsCK := stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey
    let keepsLazy := withinOk && keepsCK
    let keepsF := stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields
    let keepsOwnF := stepKeepsOwnFields eff.schema.normal.frame || eff.spec.any specStepKeepsOwnFields
    let keepsAll := eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll
    let keepsObjArr := keepsAll || isFreshObjAppendCall c.context.length pre.freshObj isInert node.expression eff
    let isFreshView := eff.poly.isNone && eff.schema.normal.freshBufferResult
    let isNestedGet := match node.expression with | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri) | _ => false
    let keptOFC := if withinOk then
        if keepsCK then sh.orFreshCell
        else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      else []
    let keptMA := if withinOk then sh.modOwnedArr
      else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
    let keptFF := (pre.freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
    let basePost : SpecNode := {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := (if eff.poly.isNone && eff.schema.normal.freshRegionResult then [0] else []) ++ (if withinNonConf then sh.freshArr else [])
      freshArrNull := if withinNonConf then sh.freshArrNull else []
      freshObj := (if eff.schema.normal.freshObjectResult ||
        (keepsAll && isFreshObjElemReadCall c.context.length pre.freshObjArr node.expression eff)
        then [0] else []) ++ sh.freshObj
      freshObjExact := (if eff.poly.isNone && eff.schema.normal.freshObjectResult then [0] else []) ++ sh.freshObjExact
      freshArrFields := (if eff.poly.isNone && eff.schema.normal.freshArrFieldsResult then [0] else []) ++ (if withinOk && keepsOwnF then sh.freshArrFields else [])
      freshObjArr := if keepsObjArr then sh.freshObjArr else []
      freshView := (if isFreshView then [(0, [])] else []) ++ (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
      freshViewCells := (if isFreshView then [(0, [])] else []) ++
        (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
         else if keepNonConf then sh.freshViewCells.filter (·.2.isEmpty) else [])
      orFresh := if withinOk then sh.orFresh else []
      orFreshCell := keptOFC
      modOwned := (if eff.schema.normal.freshObjectResult || isNestedGet then [0] else []) ++ sh.modOwned
      modOwnedArr := (if isFreshView && eff.schema.normal.freshObjectResult then [0] else []) ++ keptMA
      modOwnedView := (if isFreshView then [0] else []) ++ sh.modOwnedView
      modNested := sh.modNested
      modLazy := if keepsLazy then sh.modLazy else []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix && keepsOwnF
      spinesExtendPrefix := pre.spinesExtendPrefix && extOk
      linkOrInert := sh.linkOrInert
      freshFields := keptFF }
    PostHolds spec W₀ ε.env ρ v ε.heap h'
      (if eff.schema.normal.returnsReceiver then
        match callPosSlot node.expression 0 with
        | some r => copyReceiverToResult r basePost
        | none => basePost
      else basePost) := by
  dsimp only
  have hsp_call := call_deriv_safePost hdc hops heff hcodes hsums he hkS (hinst_eq.symm ▸ href)
  rw [hinst_eq] at hsp_call
  have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn hsteps hval
  let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
    (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
  have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
  have hpost : Post eff.schema.normal.frame σ s.h h' :=
    CallEffects.Effect.callPost_within hcp
  simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true] at hcf
  have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
    rcases hcf.1 with hsm | hsf
    · cases hcsp : eff.spec with
      | none => rw [hcsp] at hsm; cases hsm
      | some csp =>
        rw [hcsp] at hsm
        simp only [Bool.and_eq_true] at hsm
        obtain ⟨⟨⟨⟨_, _⟩, hwfR⟩, hcov⟩, hkeeps⟩ := hsm
        have hsub : ∀ p x, calleeSub (tbl.at l) node.expression p = some x → ε.env x = σ p := by
          intro p x hsub
          simp only [calleeSub, slotSub, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
          obtain ⟨sl, hsl, ⟨sl', x', q'⟩, hfind, hxeq⟩ := hsub
          subst hxeq
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
          obtain ⟨rfl, rfl⟩ := hpred
          have hrp := hsat.links (sl', x', []) (List.mem_of_find?_eq_some hfind)
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
          rw [hrp]; exact (callPosSlot_sound hsl).symm
        have hcall_sp := CallEffects.Effect.callPost_spec hcsp hcp
        have hmod := rolesPreserved_isConfined hok₀ hroles
        have hfld := rolesPreserved_isFieldLoc hok₀ hroles
        refine spec_compose_spec (wp₂ := WorldPreds.ofWorld s.W) hok₀ hρ₀ s.ok hroles hpub (fun m hm => ⟨hmod m hm, hfld m hm⟩) hsat.spinesExtendPrefix hsat.purePrefix hwf hwfR hcov hkeeps hsat.holds hcall_sp.1 fun m hmlt u hu => ?_
        obtain ⟨w, hw, hch⟩ := hcall_sp.2 m u hu
        have hle1 := rewriteCalleeSpec_bnd_le (isInert := isInertSlot G c.context stepK extraInert) (csp := csp) s.pos s.adm hok₀ s.ok hroles hmod hσ_ok
          (fun p sl hsl => callPosSlot_sound hsl)
          (fun p hp => callPosInertLit_sound hp)
          hsat.freshArr hsat.freshArrNull hsat.freshObj hsat.freshView hsat.freshViewCells
          hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hρm_inert hsat.freshFields hmlt
        have hle1w := widenNonSpineSpec_bnd_le (wp := WorldPreds.ofWorld s.W)
          (allowAllFields := fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
          (allowFields := specAllowsFields spec)
          (allowViews := specAllowsViews spec)
          (csp := rewriteCalleeSpec (tbl.at l) (isInertSlot G c.context stepK extraInert) node.expression csp) s.ok hσ_ok (fun _ => rfl) (Nat.lt_of_lt_of_le hmlt hsat.holds.1)
        let rwSp := widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
          (specAllowsFields spec) (specAllowsViews spec) (rewriteCalleeSpec (tbl.at l) (isInertSlot G c.context stepK extraInert) node.expression csp)
        have hle2 : (rwSp.bnd (WorldPreds.ofWorld s.W) σ s.h m).le
            ((if csp.dflt == .keep then rebaseSpecPath (calleePathSub spec pub inWidth (tbl.at l) node.expression) rwSp
              else rwSp.renameM (calleeSub (tbl.at l) node.expression)).bnd (WorldPreds.ofWorld s.W) ε.env s.h m) = true := by
          by_cases hd : csp.dflt == .keep
          · simp only [hd, ↓reduceIte]
            have hsub_path : ∀ p x q, calleePathSub spec pub inWidth (tbl.at l) node.expression p = some (x, q) →
                HeapKnowledge.readPath s.h (ε.env x) q = some (σ p) ∨
                (q = [] ∧ fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) := by
              intro p x q hs
              simp only [calleePathSub, slotPathSub, Option.bind_eq_some_iff] at hs
              obtain ⟨sl, hsl, hor⟩ := hs
              have hsp : σ p = ρ sl := callPosSlot_sound hsl
              cases hf1 : (tbl.at l).links.find? (fun e => e.1 == sl && e.2.2.isEmpty) with
              | some e =>
                simp only [hf1, Option.map_some, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at hor
                obtain ⟨rfl, rfl⟩ := hor
                have hpred := List.find?_some hf1
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
                obtain ⟨rfl, hnil⟩ := hpred
                have hrp := hsat.links e (List.mem_of_find?_eq_some hf1)
                rw [hnil] at hrp; simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
                exact .inl (by simp [HeapKnowledge.readPath, hrp, hsp])
              | none =>
                simp only [hf1, Option.map_none, Option.orElse_none] at hor
                cases hf2 : (tbl.at l).links.find? (fun e => e.1 == sl && specStablePath spec pub inWidth (tbl.at l).purePrefix e.2.1 e.2.2) with
                | some e =>
                  simp only [hf2, Option.map_some, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at hor
                  obtain ⟨rfl, rfl⟩ := hor
                  have hpred := List.find?_some hf2
                  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
                  obtain ⟨rfl, hst⟩ := hpred
                  have hrp0 := hsat.links e (List.mem_of_find?_eq_some hf2)
                  have hrpeq := readPath_eq_of_specStablePath hok₀ hρ₀ hpub hwf hsat.holds hsat.purePrefix hst
                  exact .inl (by rw [hrpeq, hrp0, hsp])
                | none =>
                  simp only [hf2, Option.map_none, Option.orElse_none, Option.map_eq_some_iff] at hor
                  obtain ⟨⟨sl', x'⟩, hf3, hpair⟩ := hor
                  simp only [Prod.mk.injEq] at hpair
                  obtain ⟨rfl, rfl⟩ := hpair
                  have hpred := List.find?_some hf3
                  simp only [beq_iff_eq] at hpred; subst hpred
                  rcases hsat.linkOrInert (sl', x') (List.mem_of_find?_eq_some hf3) with heq | hin
                  · exact .inl (by simp [HeapKnowledge.readPath, hsp, heq])
                  · exact .inr ⟨rfl, by rwa [hsp]⟩
            exact bnd_rebaseSpecPath_le (spec := rwSp) hsub_path (beq_iff_eq.mp hd) m
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact EffectSpec.bnd_renameM_le (wp := WorldPreds.ofWorld s.W) hsub _ s.h m
        exact ⟨w, hw, hch.mono (change_le_trans_local (change_le_trans_local hle1 hle1w) hle2)⟩
    · have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hroles hpub hwf hsat
        (fun p sl hsl => callPosSlot_sound hsl)
      exact stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
        (fun p sl hsl => callPosSlot_sound hsl) hsat.freshObj
        (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
        hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hsf
  have hreadPath_of_kf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true →
      ∀ {q : List String} {u0 : Val}, RefsOk s.W u0 →
        HeapKnowledge.readPath h' u0 q = HeapKnowledge.readPath s.h u0 q := by
    intro hkf q u0 hru
    rcases Bool.or_eq_true_iff.mp hkf with h1 | h2
    · exact readPath_eq_of_stepKeepsFields h1 s.ok hσ_ok hpost hru
    · obtain ⟨csp, hcsp, hkf2⟩ := option_any_eq_true h2
      exact readPath_eq_of_specStepKeepsFields hkf2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp) hru
  have hcellKey_of_kc : (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) = true →
      ∀ {u0 : Val} {loc : Nat}, RefsOk s.W u0 → (fieldsOf u0).lookup cellKey = some loc → h'[loc]? = s.h[loc]? := by
    intro hkc u0 loc hru hlk
    rcases Bool.or_eq_true_iff.mp hkc with h1 | h2
    · cases hget : s.h[loc]? with
      | none =>
        have hsr : SlotRole cellKey (roleAt s.W loc) := by
          cases hu : u0 with
          | objAt fs cd oid =>
            rw [hu] at hru hlk; simp only [fieldsOf] at hlk
            exact hru (.slot cellKey loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          | _ => rw [hu] at hlk; simp [fieldsOf] at hlk
        cases hrl : roleAt s.W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          have := roleAt_lt hrl
          have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
          have hlt : loc < s.h.length := by omega
          rw [List.getElem?_eq_getElem hlt] at hget; cases hget
      | some v0 =>
        exact cellKey_kept_of_stepKeepsCellKey h1 s.ok hσ_ok hru hlk hget hpost
    · obtain ⟨csp, hcsp, hkc2⟩ := option_any_eq_true h2
      exact cellKey_kept_of_specStepKeepsCellKey hkc2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp) hru hlk
  have hrefs_of_cell : ∀ {u0 : Val} {loc : Nat} {u : Val}, RefsOk s.W u0 →
      (fieldsOf u0).lookup cellKey = some loc → s.h[loc]? = some u → RefsOk s.W u := by
    intro u0 loc u hru0 hlk hget
    have hsr : SlotRole cellKey (roleAt s.W loc) := by
      cases hu : u0 with
      | objAt fs cd oid =>
        rw [hu] at hru0 hlk; simp only [fieldsOf] at hlk
        exact hru0 (.slot cellKey loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      | _ => rw [hu] at hlk; simp [fieldsOf] at hlk
    cases hrl : roleAt s.W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hrw⟩ := s.ok.2 loc role hrl
      rw [hget] at hw; cases hw; exact hrw
  have hbase : PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := (tbl.at l).shift.links
      freshSpines := (tbl.at l).shift.freshSpines
      freshArr := (if eff.poly.isNone && eff.schema.normal.freshRegionResult then [0] else []) ++
        (if (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) || (usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined) then (tbl.at l).shift.freshArr else [])
      freshArrNull := if (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) || (usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined) then (tbl.at l).shift.freshArrNull else []
      freshObj := (if eff.schema.normal.freshObjectResult ||
        ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) &&
          isFreshObjElemReadCall c.context.length (tbl.at l).freshObjArr node.expression eff)
        then [0] else []) ++ (tbl.at l).shift.freshObj
      freshObjExact := (if eff.poly.isNone && eff.schema.normal.freshObjectResult then [0] else []) ++ (tbl.at l).shift.freshObjExact
      freshArrFields := (if eff.poly.isNone && eff.schema.normal.freshArrFieldsResult then [0] else []) ++
        (if (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
            (stepKeepsOwnFields eff.schema.normal.frame || eff.spec.any specStepKeepsOwnFields) then (tbl.at l).shift.freshArrFields else [])
      freshObjArr := if (eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) ||
          isFreshObjAppendCall c.context.length (tbl.at l).freshObj (isInertSlot G c.context stepK extraInert) node.expression eff then (tbl.at l).shift.freshObjArr else []
      freshView := (if eff.poly.isNone && eff.schema.normal.freshBufferResult then [(0, [])] else []) ++
        (if stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields then (tbl.at l).shift.freshView else (tbl.at l).shift.freshView.filter (·.2.isEmpty))
      freshViewCells := (if eff.poly.isNone && eff.schema.normal.freshBufferResult then [(0, [])] else []) ++
        (if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then
          (if stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields then (tbl.at l).shift.freshViewCells else (tbl.at l).shift.freshViewCells.filter (·.2.isEmpty))
         else if usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined then (tbl.at l).shift.freshViewCells.filter (·.2.isEmpty) else [])
      orFresh := if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.orFresh else []
      orFreshCell := if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then
          if stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey then (tbl.at l).shift.orFreshCell
          else ((tbl.at l).orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        else []
      modOwned := (if eff.schema.normal.freshObjectResult ||
          (match node.expression with | .invoke (.var fi) (.var ri) _ => (tbl.at l).modGetFn.contains (fi, ri) | _ => false)
        then [0] else []) ++ (tbl.at l).shift.modOwned
      modOwnedArr := (if (eff.poly.isNone && eff.schema.normal.freshBufferResult) && eff.schema.normal.freshObjectResult then [0] else []) ++
        (if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.modOwnedArr
         else ((tbl.at l).links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1))
      modOwnedView := (if eff.poly.isNone && eff.schema.normal.freshBufferResult then [0] else []) ++ (tbl.at l).shift.modOwnedView
      modNested := (tbl.at l).shift.modNested
      modLazy := if (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
          (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) then (tbl.at l).shift.modLazy else []
      modClosure := (tbl.at l).shift.modClosure
      modGetFn := (tbl.at l).shift.modGetFn
      freshClosures := (tbl.at l).shift.freshClosures
      purePrefix := (tbl.at l).purePrefix && (stepKeepsOwnFields eff.schema.normal.frame || eff.spec.any specStepKeepsOwnFields)
      spinesExtendPrefix := (tbl.at l).spinesExtendPrefix && (stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend)
      linkOrInert := (tbl.at l).shift.linkOrInert
      freshFields := ((tbl.at l).freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f) } := by
    refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
      shift_modGetFn_ok hsat.modGetFn, ?_, ?_, shift_linkOrInert_ok hsat.linkOrInert,
      fun p hp => by
        obtain ⟨⟨j, f⟩, hf, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hm, hk⟩ := List.mem_filter.mp hf
        exact hff_kept (j, f) hm hk⟩
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfr_res : (eff.poly.isNone && eff.schema.normal.freshRegionResult) = true
        · simp only [hfr_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          obtain ⟨⟨sp, ls, hsp, hge, hls, hcs⟩, hcl⟩ := CallEffects.Effect.callPost_freshRegion (Bool.and_eq_true_iff.mp hfr_res).2 hcp
          exact ⟨⟨sp, ls, hsp, Nat.le_trans hsat.len hge, hls, fun c' hc' => Nat.le_trans hsat.len (hcs c' hc')⟩, hcl⟩
        · simp only [hfr_res] at hj; cases hj
      · by_cases hsw_ok : ((stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) || (usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined)) = true
        · simp only [hsw_ok, ↓reduceIte] at hj
          rcases Bool.or_eq_true_iff.mp hsw_ok with hwin | hknc
          · rcases Bool.or_eq_true_iff.mp hwin with h1 | h2
            · exact shift_freshArr_of_post_within h1 hsat.len s.ok hσ_ok hpost
                (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.freshArr j hj
            · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
              have hpost2 := post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)
              exact shift_freshArr_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hpost2
                (fun _ h => by cases h) hsat.freshArr j hj
          · obtain ⟨hupf, hknc'⟩ := Bool.and_eq_true_iff.mp hknc
            obtain ⟨csp, hcsp, hsk⟩ := option_any_eq_true hknc'
            obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
            obtain ⟨⟨sp, ls, hsp, hge, hls, hcs⟩, hcl⟩ := hsat.freshArr j₀ hm
            have hnc := (hpf hupf).freshArr j₀ hm sp hsp
            have hls' := specStepSpinesKeepNonConfined_sound hsk s.ok hσ_ok
              (CallEffects.Effect.callPost_spec hcsp hcp) hls rfl hnc
            exact ⟨⟨sp, ls, hsp, hge, hls', hcs⟩, hcl⟩
        · simp only [hsw_ok] at hj; cases hj
    · intro j hj
      by_cases hsw_ok : ((stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) || (usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined)) = true
      · simp only [hsw_ok, ↓reduceIte] at hj
        rcases Bool.or_eq_true_iff.mp hsw_ok with hwin | hknc
        · rcases Bool.or_eq_true_iff.mp hwin with h1 | h2
          · exact shift_freshArrNull_of_post_within h1 hsat.len s.ok hσ_ok hpost
              (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.freshArrNull j hj
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            have hpost2 := post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)
            exact shift_freshArrNull_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hpost2
              (fun _ h => by cases h) hsat.freshArrNull j hj
        · obtain ⟨hupf, hknc'⟩ := Bool.and_eq_true_iff.mp hknc
          obtain ⟨csp, hcsp, hsk⟩ := option_any_eq_true hknc'
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          rcases hsat.freshArrNull j₀ hm with ⟨⟨sp, ls, hsp, hge, hls, hcs⟩, hcl⟩ | hin
          · have hnc := (hpf hupf).freshArrNull j₀ hm sp hsp
            have hls' := specStepSpinesKeepNonConfined_sound hsk s.ok hσ_ok
              (CallEffects.Effect.callPost_spec hcsp hcp) hls rfl hnc
            exact .inl ⟨⟨sp, ls, hsp, hge, hls', hcs⟩, hcl⟩
          · exact .inr hin
      · simp only [hsw_ok] at hj; cases hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfo_res : (eff.schema.normal.freshObjectResult ||
            ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) &&
              isFreshObjElemReadCall c.context.length (tbl.at l).freshObjArr node.expression eff)) = true
        · simp only [hfo_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          rcases Bool.or_eq_true_iff.mp hfo_res with hfo_r | hel_r
          · obtain ⟨hobj, hown⟩ := CallEffects.Effect.callPost_freshObject hfo_r hcp
            exact .inl ⟨hobj, fun l hl => Nat.le_trans hsat.len (hown l hl)⟩
          · obtain ⟨hka, hel⟩ := Bool.and_eq_true_iff.mp hel_r
            obtain ⟨F, hFm, hFcond⟩ := List.any_eq_true.mp hel
            cases F with
            | element rpos apos kIdx =>
              cases rpos with
              | zero =>
                cases apos with
                | zero => simp at hFcond
                | succ p =>
                  simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel] at hFcond
                  cases hcps : callPosSlot node.expression p with
                  | none => rw [hcps] at hFcond; cases hFcond
                  | some a =>
                    rw [hcps] at hFcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hFcond
                    obtain ⟨_, ha_mem⟩ := hFcond
                    have hfa' : FreshObjArrAt ε.heap.length h' (ρ a) := by
                      refine freshObjArrAt_of_keep_all s.ok (hρ a) ?_ (hsat.freshObjArr a ha_mem)
                      intro loc hlt_s
                      rcases Bool.or_eq_true_iff.mp hka with h1 | h2
                      · simp only [List.all_eq_true, beq_iff_eq] at h1
                        have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
                        obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
                        have hweq : w = s.h[loc]'hlt_s := by
                          rcases hch with rfl | ⟨e, he, -, hδ⟩
                          · rfl
                          · have heq := h1 e he; rw [heq] at hδ; exact hδ
                        rw [hw, hweq, ← hu]
                      · obtain ⟨csp, hcsp, hka2⟩ := option_any_eq_true h2
                        exact all_kept_of_specStepKeepsAll hka2 (CallEffects.Effect.callPost_spec hcsp hcp) hlt_s
                    have hens := CallEffects.Effect.callPost_ensures hFm hcp
                    simp only [HeapKnowledge.IndexFact.HoldsAt] at hens
                    obtain ⟨sto, ls, idx, hsto, hls, _, hlt_i, hpres, hhole⟩ := hens
                    have hpos_eq : CallEffects.ensuresEnv v
                        (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) (p + 1) = ρ a := by
                      simpa [CallEffects.ensuresEnv] using callPosSlot_sound (ρ := ρ) hcps
                    rw [hpos_eq] at hsto
                    obtain ⟨sp, ls', hsp', _, hls', hcs'⟩ := hfa'
                    have hel_eq : HeapKnowledge.elementsOf (ρ a) = some sp := by
                      cases hρa : ρ a with
                      | objAt fs c _ =>
                        rw [hρa] at hsp'
                        simp only [Footprints.spineOf, fieldsOf] at hsp'
                        simp [HeapKnowledge.elementsOf, hsp']
                      | _ => rw [hρa] at hsp'; simp [Footprints.spineOf, fieldsOf] at hsp'
                    rw [hel_eq] at hsto; cases hsto
                    rw [hls'] at hls
                    simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
                    subst hls
                    cases ho : ls'[idx]? with
                    | none => exact absurd ho (by simp; omega)
                    | some opt =>
                      cases opt with
                      | none =>
                        have hv_u : v = .undef := by simpa [CallEffects.ensuresEnv] using hhole ho
                        simp only [push, hv_u]
                        exact .inr ⟨rfl, rfl⟩
                      | some c =>
                        have hc_mem : some c ∈ ls' := List.mem_of_getElem? ho
                        have hv_eq : h'[c]? = some v := by simpa [CallEffects.ensuresEnv] using hpres c ho
                        simp only [push]
                        exact (hcs' c hc_mem).2 v hv_eq
              | succ _ => simp at hFcond
            | _ => simp at hFcond
        · simp only [hfo_res] at hj; cases hj
      · exact shift_freshObj_ok hsat.freshObj j hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfo_res : (eff.poly.isNone && eff.schema.normal.freshObjectResult) = true
        · simp only [hfo_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          obtain ⟨hobj, hown⟩ := CallEffects.Effect.callPost_freshObject (Bool.and_eq_true_iff.mp hfo_res).2 hcp
          exact ⟨hobj, fun l hl => Nat.le_trans hsat.len (hown l hl)⟩
        · simp only [hfo_res] at hj; cases hj
      · exact shift_freshObjExact_ok hsat.freshObjExact j hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfaf_res : (eff.poly.isNone && eff.schema.normal.freshArrFieldsResult) = true
        · simp only [hfaf_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          obtain ⟨⟨hobj, hown⟩, hflds⟩ := CallEffects.Effect.callPost_freshArrFields (Bool.and_eq_true_iff.mp hfaf_res).2 hcp
          refine ⟨⟨hobj, fun loc hl => Nat.le_trans hsat.len (hown loc hl)⟩, fun k0 loc u hlk hget => ?_⟩
          rcases hflds k0 loc u hlk hget with ⟨⟨sp, ls, hsp, hge, hls, hcs⟩, hcl⟩ | hin
          · exact .inl ⟨⟨sp, ls, hsp, Nat.le_trans hsat.len hge, hls, fun c' hc' => Nat.le_trans hsat.len (hcs c' hc')⟩, hcl⟩
          · exact .inr hin
        · simp only [hfaf_res] at hj; cases hj
      · by_cases hcond : ((stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
            (stepKeepsOwnFields eff.schema.normal.frame || eff.spec.any specStepKeepsOwnFields)) = true
        · simp only [hcond, ↓reduceIte] at hj
          obtain ⟨hsw_ok, hkf_ok⟩ := Bool.and_eq_true_iff.mp hcond
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          refine ⟨(hsat.freshArrFields j₀ hm).1, fun k0 loc u hlk hget' => ?_⟩
          by_cases hk_eq : k0 = arraySpineKey
          · subst hk_eq
            obtain ⟨ls, rfl⟩ := arraySpine_slot_isArr (hρ j₀) hWext hokU (mem_of_lookup_some hlk) hget'
            exact .inr ⟨rfl, rfl⟩
          · have heq : h'[loc]? = s.h[loc]? := by
              rcases Bool.or_eq_true_iff.mp hkf_ok with h1 | h2
              · exact nonSpine_field_mem_kept_of_stepKeepsOwnFields h1 hk_eq s.ok hσ_ok (hρ j₀) hpost (mem_of_lookup_some hlk)
              · obtain ⟨csp, hcsp, hkf2⟩ := option_any_eq_true h2
                exact nonSpine_field_mem_kept_of_specStepKeepsOwnFields hkf2 hk_eq s.ok hσ_ok (hρ j₀)
                  (CallEffects.Effect.callPost_spec hcsp hcp) (mem_of_lookup_some hlk)
            refine ((hsat.freshArrFields j₀ hm).2 k0 loc u hlk (by rwa [← heq])).imp (fun hfr => ?_) id
            rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
            · exact freshRegionAt_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hpost
                (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hfr
            · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
              have hpost2 := post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)
              exact freshRegionAt_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hpost2
                (fun _ h => by cases h) hfr
        · simp only [hcond] at hj; cases hj
    · intro j hj
      by_cases hkoa : ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) ||
          isFreshObjAppendCall c.context.length (tbl.at l).freshObj (isInertSlot G c.context stepK extraInert) node.expression eff) = true
      · simp only [hkoa, ↓reduceIte] at hj
        obtain ⟨j₀, hm_fa, rfl⟩ := List.mem_map.mp hj
        rcases Bool.or_eq_true_iff.mp hkoa with hka | happ
        · refine freshObjArrAt_of_keep_all s.ok (hρ j₀) ?_ (hsat.freshObjArr j₀ hm_fa)
          intro loc hlt_s
          rcases Bool.or_eq_true_iff.mp hka with h1 | h2
          · simp only [List.all_eq_true, beq_iff_eq] at h1
            have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
            obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
            have hweq : w = s.h[loc]'hlt_s := by
              rcases hch with rfl | ⟨e, he, -, hδ⟩
              · rfl
              · have heq := h1 e he; rw [heq] at hδ; exact hδ
            rw [hw, hweq, ← hu]
          · obtain ⟨csp, hcsp, hka2⟩ := option_any_eq_true h2
            exact all_kept_of_specStepKeepsAll hka2 (CallEffects.Effect.callPost_spec hcsp hcp) hlt_s
        · unfold isFreshObjAppendCall at happ
          simp only [Bool.and_eq_true] at happ
          obtain ⟨⟨hext, hsapp⟩, hargs_ok⟩ := happ
          cases hexp : node.expression with
          | invoke fn recv args =>
            rw [hexp] at hargs_ok hinst_eq hcp
            have hgrow := PromiseCalls.statesExtension_grows hext hcp
            have happ_p := PromiseCalls.statesAppend_appends hsapp hcp
            have hargs_eq : instantiateArgs 0 ρm args = instantiateArgs 0 ρ args := by
              simp only [instantiate, Tm.invoke.injEq] at hinst_eq
              exact hinst_eq.2.2
            have hval_m : ∀ i, i < c.context.length → isVal (ρm i) = true := fun i hi =>
              (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
            have hargs_info : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ (.invoke fn recv args)),
                isVal a = true ∧ FreshObjOrInert ε.heap.length a := by
              intro a ha
              simp only [instantiate, ExpressionEffects.actualsOf, instantiateArgs_eq_map, List.mem_map] at ha
              obtain ⟨e, he_mem, rfl⟩ := ha
              have he_ok := List.all_eq_true.mp hargs_ok e he_mem
              have he_eq : instantiate 0 ρm e = instantiate 0 ρ e := by
                have hmaps : args.map (instantiate 0 ρm) = args.map (instantiate 0 ρ) := by
                  simpa [instantiateArgs_eq_map] using hargs_eq
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
                have := congrArg (fun xs => xs[idx]?) hmaps
                simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at this
                exact this
              have hval_e : isVal (instantiate 0 ρ e) = true := by
                rw [← he_eq]
                cases e with
                | var j =>
                  simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq] at he_ok
                  simpa [instantiate] using hval_m j he_ok.1
                | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                | _ => simp [isFreshObjArg, isInertLit] at he_ok
              have hfo_e : FreshObjOrInert ε.heap.length (instantiate 0 ρ e) := by
                cases e with
                | var j =>
                  simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at he_ok
                  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
                  rcases he_ok.2 with hf | hi
                  · exact hsat.freshObj j hf
                  · exact .inr (hρm_inert j hi)
                | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => exact .inr ⟨rfl, rfl⟩
                | _ => simp [isFreshObjArg, isInertLit] at he_ok
              exact ⟨hval_e, hfo_e⟩
            exact freshObjArrAt_of_append hsat.len s.ok (by simpa [σ, CallEffects.callEnv, hexp] using hσ_ok 0) (hρ j₀)
              (fun a ha => (hargs_info a ha).1) (fun a ha => (hargs_info a ha).2) hgrow happ_p (hsat.freshObjArr j₀ hm_fa)
          | _ => rw [hexp] at hargs_ok; simp at hargs_ok
      · simp only [hkoa] at hj; cases hj
    · intro p hp u hu
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · by_cases hfv_res : (eff.poly.isNone && eff.schema.normal.freshBufferResult) = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hp; subst hp
          simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
          exact .inl ((CallEffects.Effect.callPost_freshBuffer (Bool.and_eq_true_iff.mp hfv_res).2 hcp).lower hsat.len).1
        · simp only [hfv_res] at hp; cases hp
      · by_cases hkf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true
        · simp only [hkf, ↓reduceIte] at hp
          obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp
          simp only [push] at hu
          rw [hreadPath_of_kf hkf (hρ j₀)] at hu
          exact (hsat.freshView (j₀, q) hm u hu).of_ext hmU hWext s.ok hokU (readPath_refsOk_local s.ok (hρ j₀) hu)
        · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
          exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
    · intro p hp u hu
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · by_cases hfv_res : (eff.poly.isNone && eff.schema.normal.freshBufferResult) = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hp; subst hp
          simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
          intro c' hc'
          exact Nat.le_trans hsat.len ((CallEffects.Effect.callPost_freshBuffer (Bool.and_eq_true_iff.mp hfv_res).2 hcp).2.1 c' hc')
        · simp only [hfv_res] at hp; cases hp
      · by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
        · simp only [hsw_ok, ↓reduceIte] at hp
          have hcells : ∀ w, RefsOk s.W w → FreshCells ε.heap.length s.h w → FreshCells ε.heap.length h' w := fun w hrw hfc => by
            rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
            · exact freshCells_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hrw hpost
                (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hfc
            · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
              exact freshCells_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hrw
                (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
                (fun _ h => by cases h) hfc
          by_cases hkf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true
          · simp only [hkf, ↓reduceIte] at hp
            obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp
            simp only [push] at hu
            rw [hreadPath_of_kf hkf (hρ j₀)] at hu
            exact hcells u (readPath_refsOk_local s.ok (hρ j₀) hu) (hsat.freshViewCells (j₀, q) hm u hu)
          · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
            obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp
            obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
            simp only [List.isEmpty_iff] at hnil; subst hnil
            simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
            exact hcells (ρ j₀) (hρ j₀) (hsat.freshViewCells (j₀, []) hm (ρ j₀) rfl)
        · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hknc : (usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined) = true
          · simp only [hknc, ↓reduceIte] at hp
            obtain ⟨hupf, hknc'⟩ := Bool.and_eq_true_iff.mp hknc
            obtain ⟨csp, hcsp, hsk⟩ := option_any_eq_true hknc'
            obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp
            obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
            simp only [List.isEmpty_iff] at hnil; subst hnil
            simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
            intro c' hc'
            apply hsat.freshViewCells (j₀, []) hm (ρ j₀) rfl c'
            have hsc_eq : spineCells h' (ρ j₀) = spineCells s.h (ρ j₀) := by
              cases hrx : ρ j₀ with
              | objAt fs cd oid =>
                have hru : RefsOk s.W (.objAt fs cd oid) := hrx ▸ hρ j₀
                simp only [spineCells, fieldsOf]
                cases hlk : fs.lookup arraySpineKey with
                | some sp =>
                  have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
                    simp [hrx, HeapKnowledge.elementsOf, hlk]
                  have hds_none : HeapKnowledge.descriptorSpine (.objAt fs cd oid) = none := by
                    cases cd with
                    | view sv f m =>
                      have hsr := hru _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
                      simp [hlk] at hsr
                      exact absurd hsr.1 (by decide)
                    | _ => rfl
                  rw [hds_none]
                  have hsp_get : h'[sp]? = s.h[sp]? := by
                    have hsr := hru _ (TolerantFrames.Reach.slot_mem_refs (lookup_mem_pair hlk))
                    simp only [RefOk, SlotRole] at hsr
                    cases hr : roleAt s.W sp with
                    | none => rw [hr] at hsr; cases hsr
                    | some role =>
                      rw [hr] at hsr
                      obtain ⟨w, hw, hshape, _⟩ := s.ok.2 sp role hr
                      have hisa : isArr w = true := by
                        have hbase : role.base = .spine .array := by
                          rcases role with ⟨b, o⟩
                          cases b with
                          | spine sf => cases sf with | array => rfl | view _ _ _ => cases hsr
                          | field _ => exact absurd hsr.2 (by simp)
                          | cell _ => exact absurd hsr.2 (by simp)
                          | elem | identity => cases hsr
                        rw [Cat, hbase] at hshape
                        obtain ⟨ls, rfl⟩ := hshape; rfl
                      have hnc := (hpf hupf).freshViewCells (j₀, []) hm (ρ j₀) rfl sp hel
                      rw [specStepSpinesKeepNonConfined_sound hsk s.ok hσ_ok
                        (CallEffects.Effect.callPost_spec hcsp hcp) hw hisa hnc, hw]
                  simp [entriesAt, hsp_get]
                | none =>
                  cases hds : HeapKnowledge.descriptorSpine (.objAt fs cd oid) with
                  | none => simp [entriesAt]
                  | some sp =>
                    have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
                      cases cd with
                      | view sv f m =>
                        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
                        simp [hrx, HeapKnowledge.elementsOf, hlk]
                      | _ => simp [HeapKnowledge.descriptorSpine] at hds
                    have hsp_get : h'[sp]? = s.h[sp]? := by
                      cases cd with
                      | view sv f m =>
                        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
                        have hsr := hru _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
                        obtain ⟨b, o, hrc⟩ := hsr.2
                        obtain ⟨w, hw, hshape, _⟩ := s.ok.2 sv _ hrc
                        have hisa : isArr w = true := by
                          rw [Cat] at hshape
                          obtain ⟨cs, rfl, _⟩ := hshape; rfl
                        have hnc := (hpf hupf).freshViewCells (j₀, []) hm (ρ j₀) rfl sv hel
                        rw [specStepSpinesKeepNonConfined_sound hsk s.ok hσ_ok
                          (CallEffects.Effect.callPost_spec hcsp hcp) hw hisa hnc, hw]
                      | _ => simp [HeapKnowledge.descriptorSpine] at hds
                    simp [entriesAt, hsp_get]
              | _ => simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt]
            rwa [hsc_eq] at hc'
          · simp only [hknc] at hp; cases hp
    · intro p hp
      by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
      · simp only [hsw_ok, ↓reduceIte] at hp
        rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
        · exact shift_orFresh_of_post_within h1 hsat.len s.ok hσ_ok hρ hpost
            (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.orFresh p hp
        · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
          exact shift_orFresh_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hρ
            (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
            (fun _ h => by cases h) hsat.orFresh p hp
      · simp only [hsw_ok] at hp; cases hp
    · intro p hp
      by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
      · simp only [hsw_ok, ↓reduceIte] at hp
        have horf : ∀ {u0 : Val} {x : Nat} {q : List String}, RefsOk s.W u0 →
            OrFreshPath ε.heap s.h (ε.env x) q u0 → OrFreshPath ε.heap h' (ε.env x) q u0 := by
          intro u0 x q hru hof
          rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
          · exact orFreshPath_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hru hpost
              (fun x' hx => CallEffects.Effect.callPost_spineWithin hx hcp) hof
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            exact orFreshPath_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hru
              (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
              (fun _ h => by cases h) hof
        by_cases hkc : (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) = true
        · simp only [hkc, ↓reduceIte] at hp
          obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm
          have hget' : h'[loc]? = some u := by rw [hcellKey_of_kc hkc (hρ j₀) hlk, hget]
          exact ⟨hfo, loc, u, hlk, hget', horf (hrefs_of_cell (hρ j₀) hlk hget) hof⟩
        · simp only [hkc, Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hm, hown⟩ := List.mem_filter.mp hfm
          obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm
          have hget' : h'[loc]? = some u :=
            howned j₀ (List.contains_iff_mem.mp hown) loc u hlk hget
          exact ⟨hfo, loc, u, hlk, hget', horf (hrefs_of_cell (hρ j₀) hlk hget) hof⟩
      · simp only [hsw_ok] at hp; cases hp
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hj
        obtain ⟨hmo_res, rfl⟩ := hj
        rcases Bool.or_eq_true_iff.mp hmo_res with hfo_res | hng
        · exact (Verification.ModuleOwnership.FreshObjectAt.confinedOrFresh (CallEffects.Effect.callPost_freshObject hfo_res hcp)).weaken_m₀ hsat.len
        · cases hex : node.expression with
          | invoke fn recv args =>
            rw [hex] at hng hsteps
            cases fn with
            | var fi =>
              cases recv with
              | var ri =>
                simp only [List.contains_iff_mem] at hng
                have hgp := hsat.modGetFn (fi, ri) hng
                simp only [instantiate] at hsteps
                exact hgp k s.h h' (instantiateArgs 0 ρ args) v hsat.len hsteps hval
              | _ => simp at hng
            | _ => simp at hng
          | _ => rw [hex] at hng; simp at hng
      · exact shift_modOwned_ok hsat.modOwned j hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfv_fo : ((eff.poly.isNone && eff.schema.normal.freshBufferResult) && eff.schema.normal.freshObjectResult) = true
        · simp only [hfv_fo, ↓reduceIte, List.mem_singleton] at hj; subst hj
          simp only [Bool.and_eq_true] at hfv_fo
          obtain ⟨⟨_, hfv_res⟩, hfo_res⟩ := hfv_fo
          obtain ⟨⟨bv, hbuf, hbv_ge⟩, hfvc0, _⟩ := CallEffects.Effect.callPost_freshBuffer hfv_res hcp
          have hfo_cf : ConfinedOrFresh ε.heap.length W₀ v :=
            (Verification.ModuleOwnership.FreshObjectAt.confinedOrFresh (CallEffects.Effect.callPost_freshObject hfo_res hcp)).weaken_m₀ hsat.len
          refine ⟨hfo_cf, ?_, fun c' hc' => .inl (Nat.le_trans hsat.len (hfvc0 c' hc'))⟩
          intro sp' hds'
          simp only [push] at hds'
          by_cases hlt' : sp' < ε.heap.length
          · exfalso
            simp only [HeapKnowledge.viewBufferOf, hds'] at hbuf
            cases hgs : h'[sp']? with
            | none => rw [hgs] at hbuf; cases hbuf
            | some w =>
              rw [hgs] at hbuf
              cases w with
              | viewSpine f' b' cs' =>
                simp only [Option.some.injEq] at hbuf; subst hbuf
                have hrolesU : RolesPreserved W₀ U := fun l r hr =>
                  rolesPreserved_of_wext_trunc hmU hWext l r (hroles l r hr)
                obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hokU hrolesU hlt' hgs
                have hblt := HeapOk.view_buf_lt hok₀ hg₀
                have hlen_s := hsat.len
                omega
              | _ => cases hbuf
          · exact .inl (Nat.le_of_not_lt hlt')
        · simp only [hfv_fo] at hj; cases hj
      · by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
        · simp only [hsw_ok, ↓reduceIte] at hj
          rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
          · exact shift_modOwnedArr_of_post_within h1 hsat.len s.ok hσ_ok hρ hpost
              (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.modOwnedArr j hj
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            exact shift_modOwnedArr_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hρ
              (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
              (fun _ h => by cases h) hsat.modOwnedArr j hj
        · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hj
          obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hj
          obtain ⟨hlink, hcond⟩ := List.mem_filter.mp hfm
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hcond
          obtain ⟨rfl, hxma⟩ := hcond
          have hjeq := hsat.links (j₀, x, []) hlink
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hjeq
          obtain ⟨hs, hws⟩ := hsW (fun hemp => by rw [hemp] at hxma; cases hxma)
          have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
          have hwu : WExt (trunc mU (Nat.le_trans hmU hs) W₀) U :=
            WExt_trans (by simpa [trunc_trunc] using WExt_trunc hmU hws) hWext
          simpa [push, hjeq] using ConfinedEntry.holdsAlways_modOwnedArr hce (Nat.le_trans hmU hs) hwu hok₀ hokU hlen' hxma
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfv_res : (eff.poly.isNone && eff.schema.normal.freshBufferResult) = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          exact ConfinedOrFreshBuffer.of_freshBuffer ((CallEffects.Effect.callPost_freshBuffer (Bool.and_eq_true_iff.mp hfv_res).2 hcp).lower hsat.len)
        · simp only [hfv_res] at hj; cases hj
      · exact shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView j hj
    · intro j hj
      by_cases hkl : ((stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
          (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey)) = true
      · simp only [hkl, ↓reduceIte] at hj
        simp only [Bool.and_eq_true] at hkl
        obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hcf, loc, hlk, hcell⟩ := hsat.modLazy j₀ hm
        refine ⟨hcf, loc, hlk, fun u hu' => ?_⟩
        have hu : s.h[loc]? = some u := by rw [← hcellKey_of_kc hkl.2 (hρ j₀) hlk]; exact hu'
        have hru : RefsOk s.W u := hrefs_of_cell (hρ j₀) hlk hu
        have hma0 := hcell u hu
        refine ⟨?_, ConfinedOrFreshBuffer.of_ext hsat.len hmU hWext s.ok hokU hru hma0.2⟩
        rcases Bool.or_eq_true_iff.mp hkl.1 with h1 | h2
        · exact confinedOrFreshArr_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hru hpost
            (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hma0.1
        · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
          exact confinedOrFreshArr_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hru
            (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
            (fun _ h => by cases h) hma0.1
      · simp only [hkl] at hj; cases hj
    · intro hpp loc hlt role hrl hk
      simp only [Bool.and_eq_true] at hpp
      have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt hsat.len
      have hrl_s : roleAt s.W loc = some role := hroles loc role hrl
      rcases Bool.or_eq_true_iff.mp hpp.2 with h1 | h2
      · simp only [stepKeepsOwnFields, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
          Bool.and_eq_true, Bool.not_eq_true'] at h1
        have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
        obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
        have hweq : w = s.h[loc]'hlt_s := by
          rcases hch with rfl | ⟨⟨r, δ⟩, he, hrm, hδ⟩
          · rfl
          · rcases h1 (r, δ) he with rfl | ⟨hnf, hnc⟩
            · exact hδ
            · obtain ⟨r', hr', hbd⟩ := Region.bound_sound s.ok hσ_ok r hlt_s hrm
              rw [hrl_s] at hr'; cases hr'
              rcases hk with hkf | hkc
              · rw [hkf] at hbd; simp only [KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
              · rw [hkc] at hbd; simp only [KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
        rw [hw, hweq, ← hu, hsat.purePrefix hpp.1 loc hlt role hrl hk]
      · obtain ⟨csp, hcsp, hkf2⟩ := option_any_eq_true h2
        simp only [specStepKeepsOwnFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hkf2
        obtain ⟨⟨hwfC, hdfltC⟩, hentC⟩ := hkf2
        have hbnd : (csp.bnd (WorldPreds.ofWorld s.W) σ s.h loc).le .keep = true := by
          refine specStep_bnd_of_bound s.ok hσ_ok hwfC (by rw [hdfltC]; rfl) (fun e he => ?_) hlt_s hrl_s
          rcases hentC e he with hkeep | ⟨hnf, hnc⟩
          · exact .inl (by rw [hkeep]; rfl)
          · refine .inr ?_
            rcases hk with hkf | hkc
            · rw [hkf]; exact hnf
            · rw [hkc]; exact hnc
        have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
        obtain ⟨w, hw, hch⟩ := (CallEffects.Effect.callPost_spec hcsp hcp).2 loc _ hu
        have hweq : w = s.h[loc]'hlt_s := hch.mono hbnd
        rw [hw, hweq, ← hu, hsat.purePrefix hpp.1 loc hlt role hrl hk]
    · intro hsep loc hlt hisp
      simp only [Bool.and_eq_true] at hsep
      have hisp_s := hsat.spinesExtendPrefix hsep.1 loc hlt hisp
      rcases Bool.or_eq_true_iff.mp hsep.2 with h1 | h2
      · exact isSpineCell_of_stepSpinesExtend h1 s.ok hσ_ok hpost hisp_s
      · obtain ⟨csp, hcsp, hse2⟩ := option_any_eq_true h2
        exact isSpineCell_of_stepSpinesExtend rfl s.ok hσ_ok
          (post_of_specStepSpinesExtend hse2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)) hisp_s
  by_cases hrr : eff.schema.normal.returnsReceiver = true
  · simp only [hrr, ↓reduceIte]
    cases hrc : callPosSlot node.expression 0 with
    | none => exact hbase
    | some r =>
      have hvr : v = ρ r := by
        have h1 := CallEffects.Effect.callPost_returnsReceiver hrr hcp
        have h2 := callPosSlot_sound (ρ := ρ) hrc
        simp only [CallEffects.callEnv, ↓reduceIte] at h2
        exact h1.trans h2
      exact postHolds_copyReceiver hvr hbase
  · simp only [hrr, Bool.false_eq_true, ↓reduceIte]; exact hbase

end Check

end Verification.EffectSpecCheck
