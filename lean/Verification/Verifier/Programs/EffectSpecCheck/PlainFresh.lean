module

public import Verification.Verifier.Programs.EffectSpecCheck.SoundnessNode

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

section PlainFresh
variable {ι : Type} [DecidableEq ι]

private theorem isPlainOwnAlloc_of_isFreshArrObjTerm {width : Nat} {fs : List Nat} {t : Tm}
    (h : LocalConfinement.isFreshArrObjTerm width fs t = true) :
    ProgramTyping.isPlainOwnAlloc t = true := by
  cases t with
  | makeAt pr _ _ =>
    cases pr with
    | absent => rfl
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at h
  | letE a b =>
    cases a with
    | arrLit _ =>
      cases b with
      | makeAt pr _ _ =>
        cases pr with
        | absent => rfl
        | _ => simp [LocalConfinement.isFreshArrObjTerm] at h
      | _ => simp [LocalConfinement.isFreshArrObjTerm] at h
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at h
  | _ => simp [LocalConfinement.isFreshArrObjTerm] at h

private theorem slots_snd_bounds : ∀ (b : Nat) (ns : List PropKey) (p : PropKey × Nat),
    p ∈ slots b ns → b ≤ p.2 ∧ p.2 < b + ns.length
  | _, [], _, h => by cases h
  | b, _ :: rest, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Nat.le_refl _, by simp⟩
    · obtain ⟨h1, h2⟩ := slots_snd_bounds (b + 1) rest p h
      exact ⟨by omega, by simp; omega⟩

private theorem isPureThrow_no_val' {width k : Nat} {ρ : Env} {h h' : Heap} {t v : Tm}
    (ht : isPureThrow width t = true)
    (hsteps : Steps k h (instantiate 0 ρ t) h' v) : isVal v = false := by
  cases t with
  | throw e =>
    simp only [isPureThrow, Bool.and_eq_true] at ht
    simp only [instantiate] at hsteps
    cases hv : isVal v with
    | false => rfl
    | true => exact absurd hv (throw_no_val hsteps)
  | _ => simp [isPureThrow] at ht

private theorem field_mem_kept_of_stepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : stepKeepsFields Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hp : Post Φ σ h h') (hmem : (k, loc) ∈ fieldsOf v) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hmem
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs hmem)
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hp.2 loc u hu
      have heq : u' = u := by
        rcases hch with rfl | ⟨⟨r, δ⟩, hmem', hrm, hδ⟩
        · rfl
        · have h1 := List.all_eq_true.mp hkf (r, δ) hmem'
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with rfl | ⟨⟨hnf, hnc⟩, hna⟩
          · exact hδ
          · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
            rw [hrl] at hr'; cases hr'
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
              | cell _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
              | spine sf =>
                cases sf with
                | array => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hna] at hbd; cases hbd
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr
      rw [hu', heq, hu]
  | _ => simp [fieldsOf] at hmem

private theorem field_mem_kept_of_specStepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : specStepKeepsFields csp = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h')
    (hmem : (k, loc) ∈ fieldsOf v) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hmem
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs hmem)
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hsp.2 loc u hu
      have hkf' := hkf
      simp only [specStepKeepsFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hkf'
      have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true :=
        specStep_bnd_of_bound hok hσ hkf'.1.1 (by rw [hkf'.1.2]; rfl) (fun e he => by
          rcases hkf'.2 e he with heq | ⟨⟨hnf, hnc⟩, hna⟩
          · exact .inl (by rw [heq]; rfl)
          · right
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnf]
              | cell _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnc]
              | spine sf =>
                cases sf with
                | array => simp [Role.kind, BaseRole.kind, KindSet.contains, hna]
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr) hlt hrl
      have hch_keep : Change.Holds .keep h.length u u' := hch.mono hle
      rw [hu', hch_keep, hu]
  | _ => simp [fieldsOf] at hmem

private theorem steps_makeAt_field_mem {k : Nat} {h h' : Heap} {ns : List PropKey}
    {args : List Tm} {v : Val}
    (hvals : ∀ a ∈ args, isVal a = true)
    (hst : Steps k h (.makeAt .absent ns args) h' v) (hv : isVal v = true) :
    ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, h'[loc]? = some u → u ∈ args := by
  cases k with
  | zero => cases hst; simp [isVal] at hv
  | succ k' =>
    cases hst with
    | next hs hrest =>
      cases hs with
      | makeArg ha _ hst_e =>
        exact absurd hst_e (value_no_step (hvals _ (List.mem_of_getElem? ha)))
      | makeFields _ hlen_eq =>
        cases hrest with
        | next hs2 _ => exact absurd hs2 (value_no_step rfl)
        | refl =>
          intro kf loc hmem u hget
          simp only [fieldsOf] at hmem
          obtain ⟨hge, hlt_s⟩ := slots_snd_bounds h.length ns (kf, loc) hmem
          have hlt1 : loc < (h ++ args).length := by
            rw [List.length_append, ← hlen_eq]; exact hlt_s
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge] at hget
          exact List.mem_of_getElem? hget

private theorem copyReceiverToResult_plainFresh {n : Nat} {W : WorldT n} {ρ : Env} {v : Val} {h' : Heap}
    {r : Nat} {basePost : SpecNode}
    (heq : v = ρ r)
    (hp : PlainFreshPost W ρ v h' basePost) :
    PlainFreshPost W ρ v h' (copyReceiverToResult r basePost) := by
  have h0r : push v ρ 0 = push v ρ (r + 1) := by simp [push, heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj sp hsp
    simp only [copyReceiverToResult, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · rename_i hc
        simp only [List.mem_singleton] at hj; subst hj
        rw [h0r] at hsp
        exact hp.freshArr (r + 1) (List.contains_iff_mem.mp hc) sp hsp
      · cases hj
    · exact hp.freshArr j hj sp hsp
  · intro j hj sp hsp
    simp only [copyReceiverToResult, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · rename_i hc
        simp only [List.mem_singleton] at hj; subst hj
        rw [h0r] at hsp
        exact hp.freshArrNull (r + 1) (List.contains_iff_mem.mp hc) sp hsp
      · cases hj
    · exact hp.freshArrNull j hj sp hsp
  · intro j hj loc hloc
    simp only [copyReceiverToResult, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · rename_i hc
        simp only [List.mem_singleton] at hj; subst hj
        rw [h0r] at hloc
        exact hp.freshObjExact (r + 1) (List.contains_iff_mem.mp hc) loc hloc
      · cases hj
    · exact hp.freshObjExact j hj loc hloc
  · intro j hj kf loc hmem u hu sp hsp
    simp only [copyReceiverToResult, List.mem_append] at hj
    rcases hj with hj | hj
    · split at hj
      · rename_i hc
        simp only [List.mem_singleton] at hj; subst hj
        rw [h0r] at hmem
        exact hp.freshArrFields (r + 1) (List.contains_iff_mem.mp hc) kf loc hmem u hu sp hsp
      · cases hj
    · exact hp.freshArrFields j hj kf loc hmem u hu sp hsp
  · intro p hp' u hu sp hel
    simp only [copyReceiverToResult, List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · obtain ⟨⟨j', q⟩, hfm, rfl⟩ := List.mem_map.mp hp'
      obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
      simp only [beq_iff_eq] at hjeq; subst hjeq
      rw [h0r] at hu
      exact hp.freshViewCells (r + 1, q) hmem u hu sp hel
    · exact hp.freshViewCells p hp' u hu sp hel

/-- Transfer `PlainFreshPost` across a checked `edgeOk` normal transition to
`PlainFreshAt` at the target label. -/
theorem edgeOk_plainFresh {spec : CallEffects.EffectSpec} {n : Nat} {W : WorldT n}
    {post dst : SpecNode} {isInert : Nat → Bool} {pushed : Bool} {m : Mapping} {ρ : Env} {v : Val} {h' : Heap}
    {tbl : Table} {l' : Nat} (hdst : tbl.at l' = dst)
    (he : edgeOk spec post isInert pushed m dst = true)
    (hp : PlainFreshPost W ρ v h' post)
    (hin : ∀ j, isInert j = true → fieldsOf (push v ρ j) = []) :
    PlainFreshAt W tbl l' (mapEnv m (if pushed then push v ρ else ρ)) h' := by
  have hslot_eq : ∀ j, mapEnv m (if pushed then push v ρ else ρ) j =
      push v ρ (if pushed then PointClaims.slot m j else PointClaims.slot m j + 1) := by
    intro j
    cases pushed <;> simp [mapEnv, push]
  simp only [edgeOk, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hfa⟩, hfan⟩, _⟩, hfoe⟩, hfaf⟩, _⟩, _⟩, hfvc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj sp hsp
    rw [hdst] at hj
    have h1 := List.contains_iff_mem.mp (List.all_eq_true.mp hfa j hj)
    rw [hslot_eq j] at hsp
    exact hp.freshArr _ h1 sp hsp
  · intro j hj sp hsp
    rw [hdst] at hj
    have h1 := List.all_eq_true.mp hfan j hj
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
    rw [hslot_eq j] at hsp
    rcases h1 with (h1 | h1) | h1
    · exact hp.freshArrNull _ h1 sp hsp
    · exact hp.freshArr _ h1 sp hsp
    · have hf := hin _ h1
      simp [Footprints.spineOf, hf] at hsp
  · intro j hj loc hloc
    rw [hdst] at hj
    have h1 := List.contains_iff_mem.mp (List.all_eq_true.mp hfoe j hj)
    rw [hslot_eq j] at hloc
    exact hp.freshObjExact _ h1 loc hloc
  · intro j hj kf loc hmem u hu sp hsp
    rw [hdst] at hj
    have h1 := List.contains_iff_mem.mp (List.all_eq_true.mp hfaf j hj)
    rw [hslot_eq j] at hmem
    exact hp.freshArrFields _ h1 kf loc hmem u hu sp hsp
  · intro p hp' u hu sp hel
    rw [hdst] at hp'
    have h1 := List.contains_iff_mem.mp (List.all_eq_true.mp hfvc p hp')
    rw [hslot_eq p.1] at hu
    exact hp.freshViewCells _ h1 u hu sp hel

/-- World-monotone `owner = none` (`PlainFreshPost`) soundness for a single
`stepCheck` transition. -/
theorem stepCheck_plainFresh_ok_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {needExc usePlainFresh : Bool}
    {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat} {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {inTys : List (Ty ι)} {extraInert : Nat → Bool} {post : SpecNode}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU} {T : Fam}
    (hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys usePlainFresh extraInert = some post)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hnonPure : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hread : ∀ f i, node.expression = .readAt (.str f) (.var i) → ρm i = ρ i)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hpf : PlainFreshAt s.W tbl l ρ s.h)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (hown : ProgramTyping.isPlainOwnAlloc node.expression = true →
      ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false)
    (hcall : ∀ d eff, deriv = some d →
      LocalConfinement.derivChecked G images codes sums c node stepK d = true →
      ExpressionEffects.selectedOperands d = true →
      (ProgramCertificates.claim d).type = c.type →
      ExpressionEffects.selectedEffect d = some eff →
      eff.plainFreshResult = true →
      (eff.schema.normal.freshRegionResult = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshObjectResult = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
      (eff.schema.normal.freshArrFieldsResult = true →
        ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, h'[loc]? = some u →
          ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshBufferResult = true → ∀ sp, HeapKnowledge.elementsOf v = some sp → isConfined U sp = false)) :
    PlainFreshPost U ρ v h' post := by
  have hpfU : PlainFreshAt U tbl l ρ s.h := hpf.mono hmU hWext s.ok hρ
  -- Reusable shift helpers for heap-independent fields and heap-preserving fields
  have hsh_fa : ∀ j ∈ (tbl.at l).shift.freshArr, ∀ sp, Footprints.spineOf (push v ρ j) = some sp → isConfined U sp = false := by
    intro j hj sp hsp; obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
    exact hpfU.freshArr j₀ hm sp hsp
  have hsh_fan : ∀ j ∈ (tbl.at l).shift.freshArrNull, ∀ sp, Footprints.spineOf (push v ρ j) = some sp → isConfined U sp = false := by
    intro j hj sp hsp; obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
    exact hpfU.freshArrNull j₀ hm sp hsp
  have hsh_foe : ∀ j ∈ (tbl.at l).shift.freshObjExact, ∀ loc ∈ Footprints.ownOf (push v ρ j), isConfined U loc = false := by
    intro j hj loc hloc; obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
    exact hpfU.freshObjExact j₀ hm loc hloc
  have hsh_fvc_nil : ∀ p ∈ (tbl.at l).shift.freshViewCells.filter (·.2.isEmpty),
      ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
      ∀ sp, HeapKnowledge.elementsOf u = some sp → isConfined U sp = false := by
    intro p hp u hu sp hel
    obtain ⟨hmem, hnil⟩ := List.mem_filter.mp hp
    obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hmem
    have hq : q = [] := List.isEmpty_iff.mp hnil; subst hq
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hu; subst hu
    exact hpfU.freshViewCells (j₀, []) hm (ρ j₀) rfl sp hel
  have hsh_faf_of : (∀ j₀ ∈ (tbl.at l).freshArrFields, ∀ kf loc, (kf, loc) ∈ fieldsOf (ρ j₀) → h'[loc]? = s.h[loc]?) →
      ∀ j ∈ (tbl.at l).shift.freshArrFields, ∀ kf loc, (kf, loc) ∈ fieldsOf (push v ρ j) →
      ∀ u, h'[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false := by
    intro hfk j hj kf loc hmem u hu sp hsp
    obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
    rw [hfk j₀ hm kf loc hmem] at hu
    exact hpfU.freshArrFields j₀ hm kf loc hmem u hu sp hsp
  have hsh_fvc_of : (∀ j₀ q, (j₀, q) ∈ (tbl.at l).freshViewCells → HeapKnowledge.readPath h' (ρ j₀) q = HeapKnowledge.readPath s.h (ρ j₀) q) →
      ∀ p ∈ (tbl.at l).shift.freshViewCells, ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
      ∀ sp, HeapKnowledge.elementsOf u = some sp → isConfined U sp = false := by
    intro hrp p hp u hu sp hel
    obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp
    simp only [push] at hu
    rw [hrp j₀ q hm] at hu
    exact hpfU.freshViewCells (j₀, q) hm u hu sp hel
  unfold stepCheck at hsc; dsimp only at hsc
  -- Branch 1: Pure / allocating
  by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
  · rw [ite_eq_left h1] at hsc; cases hsc
    simp only [Bool.and_eq_true] at h1
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      LocalConfinement.inspect_instantiate_vals (d := 0) h1.1 (by simpa using h1.2) hval_lt
    have hpref : s.h.IsPrefix h' := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
    have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
    have hkf_nil : stepKeepsFields [] = true := rfl
    have hvar_eq : ∀ j, node.expression = .var j → v = ρ j := by
      intro j heq
      have hjlt : j < c.context.length := by
        have := h1.2; rw [heq] at this; simpa [ProgramCertificates.checkScope] using this
      rw [heq] at hsteps; simp only [instantiate] at hsteps
      exact (steps_val_eq (hval_lt j hjlt) hsteps).2
    have hown_sp : ProgramTyping.isPlainOwnAlloc node.expression = true →
        ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false := by
      intro ha sp hsp
      cases hv : v with
      | objAt fs cd oid =>
        rw [hv] at hsp; simp only [Footprints.spineOf, fieldsOf] at hsp
        exact hown ha fs cd oid hv arraySpineKey sp (HeapKnowledge.lookup_mem' hsp)
      | _ => rw [hv] at hsp; simp [Footprints.spineOf, fieldsOf] at hsp
    have hown_own : ProgramTyping.isPlainOwnAlloc node.expression = true →
        ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false := by
      intro ha loc hloc
      cases hv : v with
      | objAt fs cd oid =>
        rw [hv] at hloc; simp only [Footprints.ownOf, fieldsOf, List.mem_map] at hloc
        obtain ⟨⟨kf, loc'⟩, hmem, rfl⟩ := hloc
        exact hown ha fs cd oid hv kf loc' hmem
      | _ => rw [hv] at hloc; simp [Footprints.ownOf, fieldsOf] at hloc
    have hsh_faf1 := hsh_faf_of (fun j₀ _ kf loc hmem =>
      field_mem_kept_of_stepKeepsFields hkf_nil s.ok hρ (hρ j₀) hpost_nil hmem)
    have hsh_fvc1 := hsh_fvc_of (fun j₀ _ _ =>
      readPath_eq_of_stepKeepsFields hkf_nil s.ok hρ hpost_nil (hρ j₀))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    -- 1. freshArr
    · intro j hj sp hsp
      rcases List.mem_append.mp hj with hj | hj
      · split at hj
        · rename_i i hex
          split at hj
          · rename_i hc; simp only [List.mem_singleton] at hj; subst hj
            simp only [push, hvar_eq i hex] at hsp
            exact hpfU.freshArr i (List.contains_iff_mem.mp hc) sp hsp
          · cases hj
        · split at hj
          · rename_i hfa; simp only [List.mem_singleton] at hj; subst hj
            exact hown_sp (isPlainOwnAlloc_of_isFreshArrObjTerm hfa) sp hsp
          · cases hj
      · exact hsh_fa j hj sp hsp
    -- 2. freshArrNull
    · intro j hj sp hsp
      rcases List.mem_append.mp hj with hj | hj
      · split at hj
        · rename_i i hex
          split at hj
          · rename_i hc; simp only [List.mem_singleton] at hj; subst hj
            simp only [push, hvar_eq i hex] at hsp
            exact hpfU.freshArrNull i (List.contains_iff_mem.mp hc) sp hsp
          · cases hj
        · rename_i f j' hex
          split at hj
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcond
            cases hA : c.context[j']? with
            | none => rw [hA] at hj; cases hj
            | some A =>
              rw [hA] at hj; dsimp only at hj
              split at hj
              · rename_i hfo
                simp only [List.mem_singleton] at hj; subst hj
                simp only [Bool.and_eq_true] at hfo
                rw [hex] at hsteps
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                have hrm : ρm j' = ρ j' := hread f j' hex
                obtain ⟨_, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                  steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval (hrm.symm ▸ hsteps)
                rw [hrm] at hobj
                have hmem_f : (.str f, loc) ∈ fieldsOf (ρ j') := by
                  rw [hobj]; exact HeapKnowledge.lookup_mem' hlk
                exact hpfU.freshArrFields j' hcond.2 (.str f) loc hmem_f v hget sp hsp
              · cases hj
          · cases hj
        · cases hj
      · exact hsh_fan j hj sp hsp
    -- 3. freshObjExact
    · intro j hj loc hloc
      rcases List.mem_append.mp hj with hj | hj
      · split at hj
        · rename_i i hex
          split at hj
          · rename_i hc; simp only [List.mem_singleton] at hj; subst hj
            simp only [push, hvar_eq i hex] at hloc
            exact hpfU.freshObjExact i (List.contains_iff_mem.mp hc) loc hloc
          · cases hj
        · rename_i ks es hex
          simp only [List.mem_singleton] at hj; subst hj
          exact hown_own (by rw [hex]; rfl) loc hloc
        · split at hj
          · rename_i hfa; simp only [List.mem_singleton] at hj; subst hj
            exact hown_own (isPlainOwnAlloc_of_isFreshArrObjTerm hfa) loc hloc
          · cases hj
      · exact hsh_foe j hj loc hloc
    -- 4. freshArrFields
    · intro j hj kf loc hmem u hu sp hsp
      rcases List.mem_append.mp hj with hj | hj
      · split at hj
        · rename_i i hex
          split at hj
          · rename_i hc; simp only [List.mem_singleton] at hj; subst hj
            simp only [push, hvar_eq i hex] at hmem
            rw [field_mem_kept_of_stepKeepsFields hkf_nil s.ok hρ (hρ i) hpost_nil hmem] at hu
            exact hpfU.freshArrFields i (List.contains_iff_mem.mp hc) kf loc hmem u hu sp hsp
          · cases hj
        · rename_i ks es hex
          split at hj
          · rename_i hall
            simp only [List.mem_singleton] at hj; subst hj
            have hall' := List.all_eq_true.mp hall
            have hvals_a : ∀ a ∈ instantiateArgs 0 ρ es, isVal a = true := by
              intro a ha
              obtain ⟨e, hem, rfl⟩ := List.mem_map.mp (by simpa [instantiateArgs_eq_map] using ha)
              have he_ok := hall' e hem
              cases e with
              | var u' =>
                simp only [isInertLit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at he_ok
                simpa [instantiate] using hval_lt u' he_ok.1
              | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ => rfl
              | _ => simp [isInertLit] at he_ok
            rw [hex] at hsteps; simp only [instantiate] at hsteps
            have hu_mem := steps_makeAt_field_mem hvals_a hsteps hval kf loc hmem u hu
            obtain ⟨e, hem, heq_u⟩ := List.mem_map.mp (by simpa [instantiateArgs_eq_map] using hu_mem)
            have he_ok := hall' e hem
            cases e with
            | var u' =>
              simp only [isInertLit, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
                decide_eq_true_eq, List.contains_iff_mem] at he_ok
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at heq_u
              subst heq_u
              rcases he_ok.2 with (hfa_u | hfan_u) | hin_u
              · exact hpfU.freshArr u' hfa_u sp hsp
              · exact hpfU.freshArrNull u' hfan_u sp hsp
              · have hf := (hρm_inert u' hin_u).1
                simp [Footprints.spineOf, hf] at hsp
            | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ =>
              simp only [instantiate] at heq_u; subst heq_u; simp [Footprints.spineOf, fieldsOf] at hsp
            | _ => simp [isInertLit] at he_ok
          · cases hj
        · cases hj
      · exact hsh_faf1 j hj kf loc hmem u hu sp hsp
    -- 5. freshViewCells
    · intro p hp u hu sp hel
      rcases List.mem_append.mp hp with hp | hp
      · split at hp
        · rename_i j' hex
          obtain ⟨⟨j0, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
          simp only [beq_iff_eq] at hjeq; subst hjeq
          simp only [push, hvar_eq j0 hex] at hu
          rw [readPath_eq_of_stepKeepsFields hkf_nil s.ok hρ hpost_nil (hρ j0)] at hu
          exact hpfU.freshViewCells (j0, q) hmem u hu sp hel
        · rename_i ks es hex
          unfold extractFreshObjPaths at hp
          split at hp
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
            obtain ⟨⟨hlen_eq, hnd⟩, hvars_b⟩ := hcond
            have hvars : ∀ e ∈ es, ∃ u', e = .var u' ∧ u' < c.context.length := by
              intro e he_m
              have hvb := hvars_b e he_m
              cases e with
              | var u' => exact ⟨u', rfl, of_decide_eq_true hvb⟩
              | _ => cases hvb
            obtain ⟨⟨k0, e0⟩, hzip, hp2⟩ := List.mem_flatMap.mp hp
            cases k0 with
            | str f =>
              cases e0 with
              | var u0 =>
                obtain ⟨⟨u', q⟩, hfm, rfl⟩ := List.mem_map.mp hp2
                obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                simp only [beq_iff_eq] at hueq; subst hueq
                rw [hex] at hsteps; simp only [instantiate] at hsteps
                have hfr1 := steps_makeObj_field_read hlen_eq hnd hvars hval_lt hval hsteps hzip
                have hu_eq : HeapKnowledge.readPath h' (ρ u') q = some u := by
                  simp only [push] at hu
                  have : HeapKnowledge.readPath h' v (f :: q) =
                      (HeapKnowledge.readPath h' v [f]).bind (fun w => HeapKnowledge.readPath h' w q) := by
                    simpa using (Footprints.readPath_append h' v [f] q)
                  rw [this, hfr1, Option.bind_some] at hu; exact hu
                rw [readPath_eq_of_stepKeepsFields hkf_nil s.ok hρ hpost_nil (hρ u')] at hu_eq
                exact hpfU.freshViewCells (u', q) hmem u hu_eq sp hel
              | _ => simp at hp2
            | _ => simp at hp2
          · cases hp
        · rename_i f j' hex
          cases hA : c.context[j']? with
          | none => simp [hA] at hp
          | some A =>
            simp only [hA] at hp
            cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
            | false => simp [hfo] at hp
            | true =>
              simp only [hfo, ↓reduceIte] at hp
              simp only [Bool.and_eq_true] at hfo
              obtain ⟨⟨j0, q0⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
              cases hj0 : (j0 == j') with
              | false => simp [hj0] at hfm
              | true =>
                have : j0 = j' := beq_iff_eq.mp hj0; subst this
                simp only [hj0, ↓reduceIte] at hfm
                cases q0 with
                | nil => simp at hfm
                | cons f' rest =>
                  simp only [] at hfm
                  cases hf' : (f' == f) with
                  | false => simp [hf'] at hfm
                  | true =>
                    have : f' = f := beq_iff_eq.mp hf'; subst this
                    simp only [hf', ↓reduceIte, Option.some.injEq] at hfm; subst hfm
                    rw [hex] at hsteps
                    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                    have hrm : ρm j0 = ρ j0 := hread f' j0 hex
                    obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                      steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval (hrm.symm ▸ hsteps)
                    rw [hrm] at hobj
                    subst hh_eq
                    have hrp_j : HeapKnowledge.readPath s.h (ρ j0) (f' :: rest) = some u := by
                      simp only [push] at hu
                      simp only [HeapKnowledge.readPath, hobj, hlk, hget]
                      exact hu
                    exact hpfU.freshViewCells (j0, f' :: rest) hmem u hrp_j sp hel
        · cases hp
      · exact hsh_fvc1 p hp u hu sp hel
  -- Branch 1b: Pure throw
  · rw [ite_eq_right h1] at hsc
    have hnp := hnonPure (Bool.eq_false_iff.mpr h1)
    by_cases h1b : isPureThrow c.context.length node.expression = true
    · exact absurd hval (by rw [isPureThrow_no_val' h1b hsteps]; decide)
    · rw [ite_eq_right h1b] at hsc
      -- Branch 2: Fresh cell write
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · rw [ite_eq_left h2] at hsc; cases hsc
        exact ⟨hsh_fa, hsh_fan, hsh_foe, (fun _ h => by cases h), hsh_fvc_nil⟩
      · rw [ite_eq_right h2] at hsc
        -- Branch 3: Dense in-bounds array element write
        cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
        | some i =>
          rw [h3] at hsc; dsimp only at hsc
          split at hsc
          · cases hsc
            have hpost : Post (ExpressionEffects.elemWriteFrame i .keep) ρ s.h h' := by
              have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hnp.1.symm ▸ hsafe)
              have hp_m := GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hnp.1.symm ▸ hsteps) hval
              have hri := hnp.2.1 i h3
              refine ⟨hp_m.1, fun loc u hget => ?_⟩
              obtain ⟨v', hv', hal⟩ := hp_m.2 loc u hget
              refine ⟨v', hv', hal.imp_right fun ⟨e, he, hrm, hch⟩ => ⟨e, he, ?_, hch⟩⟩
              simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> simpa [Footprints.Region.mem, hri] using hrm
            have hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
            exact ⟨hsh_fa, hsh_fan, hsh_foe,
              hsh_faf_of (fun j₀ _ kf loc hmem => field_mem_kept_of_stepKeepsFields hkf s.ok hρ (hρ j₀) hpost hmem),
              hsh_fvc_of (fun j₀ _ _ => readPath_eq_of_stepKeepsFields hkf s.ok hρ hpost (hρ j₀))⟩
          · cases hsc
        | none =>
          rw [h3] at hsc; dsimp only at hsc
          -- Branch 4: Direct field write
          cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
          | some pair =>
            obtain ⟨i, f⟩ := pair
            rw [h4] at hsc; dsimp only at hsc
            generalize hfr_def : (if ExpressionEffects.scalarWrite G c.context node.expression then [(.field i f, .scalar)] else ExpressionEffects.fieldWriteFrame i f) = fr at hsc
            split at hsc
            · cases hsc
              have hsp := ExpressionEffects.fieldWriteStep_post h4 he s.ok (hnp.1.symm ▸ hsafe)
              have hfw := GraphCode.returnsPost_of_safePost hsp k h' v hkn (hnp.1.symm ▸ hsteps) hval
              have hp_m := hfw.1
              have hri := hnp.2.2.1 i f h4
              have hpost : Post (ExpressionEffects.fieldWriteFrame i f) ρ s.h h' := by
                refine ⟨hp_m.1, fun loc u hget => ?_⟩
                obtain ⟨v', hv', hal⟩ := hp_m.2 loc u hget
                refine ⟨v', hv', hal.imp_right fun ⟨e, he, hrm, hch⟩ => ⟨e, he, ?_, hch⟩⟩
                simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he
                subst he; simpa [Footprints.Region.mem, hri] using hrm
              have hkf_frame : stepKeepsFields fr = true →
                  stepKeepsFields (ExpressionEffects.fieldWriteFrame i f) = true := by
                rw [← hfr_def]
                split
                · intro h
                  simp [stepKeepsFields, ExpressionEffects.fieldWriteFrame] at h ⊢
                  exact h
                · exact id
              have hite : ∀ {P : Prop} [Decidable P] {α : Type} {x : α} {a b : List α},
                  x ∈ (if P then a else b) → (P ∧ x ∈ a) ∨ (¬P ∧ x ∈ b) := by
                intro P _ α x a b h; by_cases hp : P
                · simp only [hp, ↓reduceIte] at h; exact .inl ⟨hp, h⟩
                · simp only [hp, ↓reduceIte] at h; exact .inr ⟨hp, h⟩
              refine ⟨?_, ?_, hsh_foe, ?_, ?_⟩
              · intro j hj sp hsp'
                dsimp only at hj; split at hj
                · exact hsh_fa j hj sp hsp'
                · cases hj
              · intro j hj sp hsp'
                dsimp only at hj; split at hj
                · exact hsh_fan j hj sp hsp'
                · cases hj
              · intro j hj kf loc hmem u hu sp hsp'
                dsimp only at hj
                rcases hite hj with ⟨hcond, hj⟩ | ⟨_, hj⟩
                · simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
                  rcases hcond.2 with hkf | hrhs
                  · exact hsh_faf_of (fun j₀ _ kf' loc' hm' =>
                      field_mem_kept_of_stepKeepsFields (hkf_frame hkf) s.ok hρ (hρ j₀) hpost hm') j hj kf loc hmem u hu sp hsp'
                  · obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
                    simp only [push] at hmem
                    have hloc_lt : loc < s.h.length := by
                      have hslot : Ref.slot kf loc ∈ refs (ρ j₀) := by
                        cases hv0 : ρ j₀ with
                        | objAt fs cd oid =>
                          rw [hv0] at hmem; simp only [fieldsOf] at hmem
                          have hobj : Ref.slot kf loc ∈ objRefs fs oid :=
                            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(kf, loc), hmem, rfl⟩)
                          cases cd <;> simp only [refs, List.mem_append]
                          · exact hobj
                          · exact .inl hobj
                          · exact .inl hobj
                          · exact .inl hobj
                        | _ => rw [hv0] at hmem; simp [fieldsOf] at hmem
                      have hsr : SlotRole kf (roleAt s.W loc) := hρ j₀ (.slot kf loc) hslot
                      cases hr : roleAt s.W loc with
                      | none => rw [hr] at hsr; cases hsr
                      | some r =>
                        have := roleAt_lt hr
                        have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
                        omega
                    have hw : s.h[loc]? = some (s.h[loc]'hloc_lt) := List.getElem?_eq_getElem hloc_lt
                    obtain ⟨w', hw', hch⟩ := hp_m.2 loc _ hw
                    rcases hch with heq | ⟨e, he, hrm, _⟩
                    · rw [heq] at hw'; rw [hw'] at hu; cases hu
                      exact hpfU.freshArrFields j₀ hj₀ kf loc hmem _ hw sp hsp'
                    · simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he; subst he
                      have hwr := hfw.2.2 loc hrm
                      rw [hwr] at hu; cases hu
                      cases hex : node.expression with
                      | writeAt kw obj0 val0 =>
                        rw [hex] at hrhs hnp hsp'
                        have hinst_v : instantiate 0 ρm (ExpressionEffects.writtenValueOf (.writeAt kw obj0 val0)) = instantiate 0 ρ val0 := by
                          have h1 := hnp.1
                          simp only [instantiate, Tm.writeAt.injEq] at h1
                          exact h1.2.2
                        rw [hinst_v] at hsp'
                        cases obj0 with
                        | var oi =>
                          cases val0 with
                          | var u' =>
                            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at hrhs
                            simp only [instantiate] at hsp'
                            rcases hrhs.2 with (h1 | h2) | h3
                            · exact hpfU.freshArr u' h1 sp hsp'
                            · exact hpfU.freshArrNull u' h2 sp hsp'
                            · have hf := (hρm_inert u' h3).1
                              simp [Footprints.spineOf, hf] at hsp'
                          | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ =>
                            simp [instantiate, Footprints.spineOf, fieldsOf] at hsp'
                          | _ => simp [isInertLit] at hrhs
                        | _ => simp at hrhs
                      | _ => rw [hex] at hrhs; simp at hrhs
                · cases hj
              · intro p hp u hu sp hel
                dsimp only at hp
                rcases hite hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · rcases hite hp with ⟨hkf, hp⟩ | ⟨_, hp⟩
                  · exact hsh_fvc_of (fun j₀ _ _ =>
                      readPath_eq_of_stepKeepsFields (hkf_frame hkf) s.ok hρ hpost (hρ j₀)) p hp u hu sp hel
                  · exact hsh_fvc_nil p hp u hu sp hel
                · cases hp
            · cases hsc
          | none =>
            rw [h4] at hsc; dsimp only at hsc
            -- Branch 5: General element write
            cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
            | some pair =>
              obtain ⟨i, δ⟩ := pair
              rw [h5] at hsc; dsimp only at hsc
              split at hsc
              · cases hsc
                have hpost : Post (ExpressionEffects.elemWriteFrame i δ) ρ s.h h' := by
                  have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hnp.1.symm ▸ hsafe)
                  have hp_m := (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hnp.1.symm ▸ hsteps) hval).1
                  have hri := hnp.2.2.2 i δ h5
                  refine ⟨hp_m.1, fun loc u hget => ?_⟩
                  obtain ⟨v', hv', hal⟩ := hp_m.2 loc u hget
                  refine ⟨v', hv', hal.imp_right fun ⟨e, he, hrm, hch⟩ => ⟨e, he, ?_, hch⟩⟩
                  simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl <;> simpa [Footprints.Region.mem, hri] using hrm
                have hnoF : (ExpressionEffects.elemWriteFrame i δ).all
                    (fun (r, δ') => δ' == .keep || (!r.bound.field && !r.bound.cell)) = true := by
                  cases δ <;> rfl
                refine ⟨?_, ?_, hsh_foe, ?_, ?_⟩
                · intro j hj sp hsp
                  dsimp only at hj; split at hj
                  · exact hsh_fa j hj sp hsp
                  · cases hj
                · intro j hj sp hsp
                  dsimp only at hj; split at hj
                  · exact hsh_fan j hj sp hsp
                  · cases hj
                · intro j hj kf loc hmem u hu sp hsp
                  dsimp only at hj; split at hj
                  · obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
                    simp only [push] at hmem
                    have hρj := hρ j₀
                    cases hrx : ρ j₀ with
                    | objAt fs cd oid =>
                      rw [hrx] at hmem hρj; simp only [fieldsOf] at hmem
                      have hsr : SlotRole kf (roleAt s.W loc) := hρj _ (TolerantFrames.Reach.slot_mem_refs hmem)
                      cases hrl : roleAt s.W loc with
                      | none => rw [hrl] at hsr; cases hsr
                      | some role =>
                        rw [hrl] at hsr
                        cases role with
                        | mk b o =>
                          cases b with
                          | spine sf =>
                            cases sf with
                            | array =>
                              have hrlU : roleAt U loc = some ⟨.spine .array, o⟩ :=
                                WExt_roleAt hWext (by simpa [roleAt_trunc] using hrl)
                              obtain ⟨w, hw, hshape, _⟩ := hokU.2 loc _ hrlU
                              rw [hu] at hw; cases hw
                              obtain ⟨ls, rfl⟩ := hshape
                              simp [Footprints.spineOf, fieldsOf] at hsp
                            | view _ _ _ => simp [SlotRole] at hsr
                          | field _ | cell _ =>
                            have hlt : loc < s.h.length := by
                              have := roleAt_lt hrl
                              have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
                              omega
                            obtain ⟨u0, hu0, -, -⟩ := s.ok.2 loc _ hrl
                            obtain ⟨u1, hu1, hch⟩ := hpost.2 loc u0 hu0
                            have heq : u1 = u0 := by
                              rcases hch with rfl | ⟨⟨r, δ'⟩, hmem', hrm, hδ⟩
                              · rfl
                              · have h1 := List.all_eq_true.mp hnoF (r, δ') hmem'
                                simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
                                rcases h1 with rfl | ⟨hnf, hnc⟩
                                · exact hδ
                                · obtain ⟨r', hr', hbd⟩ := Region.bound_sound s.ok hρ r hlt hrm
                                  rw [hrl] at hr'; cases hr'
                                  first
                                  | (simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd)
                                  | (simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd)
                            have hkeep : h'[loc]? = s.h[loc]? := by rw [hu1, heq, hu0]
                            rw [hkeep] at hu
                            exact hpfU.freshArrFields j₀ hm kf loc (by rw [hrx]; exact hmem) u hu sp hsp
                          | elem | identity => simp [SlotRole] at hsr
                    | _ => rw [hrx] at hmem; simp [fieldsOf] at hmem
                  · cases hj
                · intro p hp u hu sp hel
                  dsimp only at hp; split at hp
                  · by_cases hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i δ) = true
                    · simp only [hkf, ↓reduceIte] at hp
                      exact hsh_fvc_of (fun j₀ _ _ =>
                        readPath_eq_of_stepKeepsFields hkf s.ok hρ hpost (hρ j₀)) p hp u hu sp hel
                    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
                      exact hsh_fvc_nil p hp u hu sp hel
                  · cases hp
              · cases hsc
            | none =>
              rw [h5] at hsc; dsimp only at hsc
              -- Branch 5b: ConfinedClosure factory call
              by_cases h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true
              · rw [ite_eq_left h5b] at hsc; cases hsc
                have hkeep_faf : ∀ j₀ ∈ (tbl.at l).freshArrFields, ∀ kf loc, (kf, loc) ∈ fieldsOf (ρ j₀) → h'[loc]? = s.h[loc]? := by
                  intro j₀ hm kf loc hmem
                  cases hex : node.expression with
                  | invoke fn recv args =>
                    cases fn with
                    | var fi =>
                      rw [hex] at h5b hsteps
                      simp only [isModClosureCall, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                        List.contains_iff_mem] at h5b
                      obtain ⟨⟨⟨⟨⟨_, _⟩, hmc_fi⟩, _⟩, _⟩, _⟩ := h5b
                      obtain ⟨-, hclos_call⟩ := hsat.modClosure fi hmc_fi
                      simp only [instantiate] at hsteps
                      obtain ⟨_, hkeep_pub⟩ := hclos_call k s.h h' (instantiate 0 ρ recv) (instantiateArgs 0 ρ args) v hsat.len hsteps hval
                      have hge : ε.heap.length ≤ loc := (hsat.freshArrFields j₀ hm).1.2 loc (by
                        simp only [ownOf, List.mem_map]; exact ⟨(kf, loc), hmem, rfl⟩)
                      have hlt_s : loc < s.h.length := by
                        have hρj := hρ j₀
                        cases hrx : ρ j₀ with
                        | objAt fs cd oid =>
                          rw [hrx] at hmem hρj; simp only [fieldsOf] at hmem
                          have hsr : SlotRole kf (roleAt s.W loc) := hρj _ (TolerantFrames.Reach.slot_mem_refs hmem)
                          cases hrl : roleAt s.W loc with
                          | none => rw [hrl] at hsr; cases hsr
                          | some _ =>
                            have := roleAt_lt hrl
                            have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
                            omega
                        | _ => rw [hrx] at hmem; simp [fieldsOf] at hmem
                      have hnc : isConfined W₀ loc = false := by
                        have hlenW : ε.heap.length = (entries W₀).length := by simpa using hok₀.1.1
                        have hnone : roleAt W₀ loc = none := by
                          simp only [roleAt, List.getElem?_eq_none_iff]; simp [roles]; omega
                        simp [isConfined, hnone]
                      exact hkeep_pub loc hlt_s hnc
                    | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b
                  | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b
                exact ⟨hsh_fa, hsh_fan, hsh_foe, hsh_faf_of hkeep_faf, (fun _ h => by cases h)⟩
              · rw [ite_eq_right h5b] at hsc
                -- Branch 5c: Verified fresh-capture local closure call
                by_cases h5c : (matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression).isSome = true
                · rw [ite_eq_left h5c] at hsc; cases hsc
                  exact ⟨hsh_fa, hsh_fan, hsh_foe, (fun _ h => by cases h), hsh_fvc_nil⟩
                · rw [ite_eq_right h5c] at hsc
                  -- Branch 6: Call with checked derivation `deriv`
                  cases hd : deriv with
                  | none => rw [hd] at hsc; cases hsc
                  | some d =>
                    rw [hd] at hsc; dsimp only at hsc
                    cases hdc_ops : (LocalConfinement.derivChecked G images codes sums c node stepK d &&
                        ExpressionEffects.selectedOperands d && (ProgramCertificates.claim d).type == c.type) with
                    | false => rw [ite_eq_right (by simp [hdc_ops])] at hsc; cases hsc
                    | true =>
                      rw [ite_eq_left hdc_ops] at hsc
                      simp only [Bool.and_eq_true, beq_iff_eq] at hdc_ops
                      cases heff : ExpressionEffects.selectedEffect d with
                      | none => rw [heff] at hsc; cases hsc
                      | some eff =>
                        rw [heff] at hsc; dsimp only at hsc
                        cases hcf : callFitsSpec spec pub inWidth needExc (tbl.at l) (isInertSlot G c.context stepK extraInert) node.expression eff with
                        | false => rw [ite_eq_right (by simp [hcf])] at hsc; cases hsc
                        | true =>
                          rw [ite_eq_left hcf] at hsc; cases hsc
                          have hsp_call := call_deriv_safePost hdc_ops.1.1 hdc_ops.1.2 heff hcodes hsums he hkS (hnp.1.symm ▸ href)
                          have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn (hnp.1.symm ▸ hsteps) hval
                          rw [hnp.1] at hcp
                          let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                            (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                          have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                          have hpost : Post eff.schema.normal.frame σ s.h h' := CallEffects.Effect.callPost_within hcp
                          have hkf_rp : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true →
                              ∀ j₀ q, HeapKnowledge.readPath h' (ρ j₀) q = HeapKnowledge.readPath s.h (ρ j₀) q := by
                            intro hkf j₀ q
                            rcases Bool.or_eq_true_iff.mp hkf with hkf1 | hkf2
                            · exact readPath_eq_of_stepKeepsFields hkf1 s.ok hσ_ok hpost (hρ j₀)
                            · cases hcsp : eff.spec with
                              | none => rw [hcsp] at hkf2; simp at hkf2
                              | some csp =>
                                rw [hcsp] at hkf2; simp only [Option.any_some] at hkf2
                                exact readPath_eq_of_specStepKeepsFields hkf2 s.ok hσ_ok
                                  (CallEffects.Effect.callPost_spec hcsp hcp) (hρ j₀)
                          suffices hwrap : ∀ bp : SpecNode,
                              PlainFreshPost U ρ v h' bp →
                              PlainFreshPost U ρ v h'
                                (if eff.schema.normal.returnsReceiver then
                                  match callPosSlot node.expression 0 with
                                  | some r => copyReceiverToResult r bp
                                  | none => bp
                                else bp) by
                            apply hwrap
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            -- freshArr
                            · intro j hj sp hsp
                              rcases List.mem_append.mp hj with hj | hj
                              · split at hj
                                · rename_i hfa
                                  simp only [List.mem_singleton] at hj; subst hj
                                  obtain ⟨hpoly, hfr⟩ := Bool.and_eq_true_iff.mp hfa
                                  have hpf_res : eff.plainFreshResult = true := by
                                    simp [CallEffects.Effect.plainFreshResult, hpoly, hfr]
                                  exact (hcall d eff hd hdc_ops.1.1 hdc_ops.1.2 hdc_ops.2 heff hpf_res).1 hfr sp hsp
                                · cases hj
                              · split at hj
                                · exact hsh_fa j hj sp hsp
                                · cases hj
                            -- freshArrNull
                            · intro j hj sp hsp
                              dsimp only at hj; split at hj
                              · exact hsh_fan j hj sp hsp
                              · cases hj
                            -- freshObjExact
                            · intro j hj loc hloc
                              rcases List.mem_append.mp hj with hj | hj
                              · split at hj
                                · rename_i hfo
                                  simp only [List.mem_singleton] at hj; subst hj
                                  obtain ⟨hpoly, hfo'⟩ := Bool.and_eq_true_iff.mp hfo
                                  have hpf_res : eff.plainFreshResult = true := by
                                    simp [CallEffects.Effect.plainFreshResult, hpoly, hfo']
                                  exact (hcall d eff hd hdc_ops.1.1 hdc_ops.1.2 hdc_ops.2 heff hpf_res).2.1 hfo' loc hloc
                                · cases hj
                              · exact hsh_foe j hj loc hloc
                            -- freshArrFields
                            · intro j hj kf loc hmem u hu sp hsp
                              rcases List.mem_append.mp hj with hj | hj
                              · split at hj
                                · rename_i hfaf
                                  simp only [List.mem_singleton] at hj; subst hj
                                  obtain ⟨hpoly, hfaf'⟩ := Bool.and_eq_true_iff.mp hfaf
                                  have hpf_res : eff.plainFreshResult = true := by
                                    simp [CallEffects.Effect.plainFreshResult, hpoly, hfaf']
                                  exact (hcall d eff hd hdc_ops.1.1 hdc_ops.1.2 hdc_ops.2 heff hpf_res).2.2.1 hfaf' kf loc hmem u hu sp hsp
                                · cases hj
                              · split at hj
                                · rename_i hwk
                                  have hko := (Bool.and_eq_true_iff.mp hwk).2
                                  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
                                  simp only [push] at hmem
                                  by_cases hkf_eq : kf = arraySpineKey
                                  · subst hkf_eq
                                    obtain ⟨ls, rfl⟩ := arraySpine_slot_isArr (hρ j₀) hWext hokU hmem hu
                                    simp [Footprints.spineOf, fieldsOf] at hsp
                                  · have heq : h'[loc]? = s.h[loc]? := by
                                      rcases Bool.or_eq_true_iff.mp hko with h1 | h2
                                      · exact nonSpine_field_mem_kept_of_stepKeepsOwnFields h1 hkf_eq s.ok hσ_ok (hρ j₀) hpost hmem
                                      · cases hcsp : eff.spec with
                                        | none => rw [hcsp] at h2; simp at h2
                                        | some csp =>
                                          rw [hcsp] at h2; simp only [Option.any_some] at h2
                                          exact nonSpine_field_mem_kept_of_specStepKeepsOwnFields h2 hkf_eq s.ok hσ_ok (hρ j₀)
                                            (CallEffects.Effect.callPost_spec hcsp hcp) hmem
                                    exact hpfU.freshArrFields j₀ hm kf loc hmem u (by rwa [← heq]) sp hsp
                                · cases hj
                            -- freshViewCells
                            · intro p hp u hu sp hel
                              rcases List.mem_append.mp hp with hp | hp
                              · split at hp
                                · rename_i hfv
                                  simp only [List.mem_singleton] at hp; subst hp
                                  obtain ⟨hpoly, hfb⟩ := Bool.and_eq_true_iff.mp hfv
                                  have hpf_res : eff.plainFreshResult = true := by
                                    simp [CallEffects.Effect.plainFreshResult, hpoly, hfb]
                                  simp only [push, HeapKnowledge.readPath, Option.some.injEq] at hu; subst hu
                                  exact (hcall d eff hd hdc_ops.1.1 hdc_ops.1.2 hdc_ops.2 heff hpf_res).2.2.2 hfb sp hel
                                · cases hp
                              · split at hp
                                · split at hp
                                  · rename_i hkf
                                    exact hsh_fvc_of (fun j₀ q _ => hkf_rp hkf j₀ q) p hp u hu sp hel
                                  · exact hsh_fvc_nil p hp u hu sp hel
                                · split at hp
                                  · exact hsh_fvc_nil p hp u hu sp hel
                                  · cases hp
                          intro bp hbase
                          by_cases hrr : eff.schema.normal.returnsReceiver = true
                          · simp only [hrr, ↓reduceIte]
                            cases hr : callPosSlot node.expression 0 with
                            | none => exact hbase
                            | some r =>
                              have h1' := CallEffects.Effect.callPost_returnsReceiver hrr hcp
                              have h2' := callPosSlot_sound (ρ := ρ) hr
                              exact copyReceiverToResult_plainFresh (h1'.trans h2') hbase
                          · simp only [hrr, Bool.false_eq_true, ↓reduceIte]; exact hbase

/-- Soundness of `checkNode` for world-monotone `PlainFreshAt` on normal steps
(and `isConfined U = false` on `.ret` for `freshRegion`/`freshObj`/`freshArrFields`),
generalized over a masked environment `ρm` (used by polymorphic walks). -/
theorem checkNode_sound_plainFresh_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool}
    {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU} {T : Fam}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv
      (fun _ => false) extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hnonPure : extraSpec = none →
      (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hread : ∀ f i, node.expression = .readAt (.str f) (.var i) → ρm i = ρ i)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hpf : PlainFreshAt s.W tbl l ρ s.h)
    (hT_inert : T mU U v → LocalConfinement.inertTy G c.type = true →
      fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h') (hT : T mU U v)
    (hown : extraSpec = none → ProgramTyping.isPlainOwnAlloc node.expression = true →
      ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false)
    (hcall : extraSpec = none → ∀ d eff, deriv = some d →
      LocalConfinement.derivChecked G images codes sums c node stepK d = true →
      ExpressionEffects.selectedOperands d = true →
      (ProgramCertificates.claim d).type = c.type →
      ExpressionEffects.selectedEffect d = some eff →
      eff.plainFreshResult = true →
      (eff.schema.normal.freshRegionResult = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshObjectResult = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
      (eff.schema.normal.freshArrFieldsResult = true →
        ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, h'[loc]? = some u →
          ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshBufferResult = true → ∀ sp, HeapKnowledge.elementsOf v = some sp → isConfined U sp = false)) :
    (useThrowOnly = true → onThrow = false → (tbl.at l).throwOnly = true →
      node.continuation ≠ .ret ∧ ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node → (tbl.at t.label).throwOnly = true) ∧
    (¬(useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) →
      (node.continuation = .ret →
        (freshRegion = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
        (freshObj = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
        (freshArrFields = true → ∀ kf loc, (kf, loc) ∈ fieldsOf v →
          ∀ u, h'[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false)) ∧
      ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
        PlainFreshAt U tbl t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h') := by
  unfold checkNode at hchk; dsimp only at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead
    refine ⟨fun _ _ _ => ?_, fun hnd => absurd ⟨hdead.1.1, hdead.1.2, hdead.2⟩ hnd⟩
    cases hx : node.expression with
    | throw e =>
      rw [hx] at hsteps; simp only [instantiate] at hsteps
      exact absurd hval (throw_no_val hsteps)
    | _ =>
      rw [hx] at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨hret, hnorm⟩, _⟩ := hchk
      refine ⟨(fun hcr => by rw [hcr] at hret; cases hret), fun t pushed hm => ?_⟩
      exact List.all_eq_true.mp hnorm (t, pushed) hm
  · rw [ite_eq_right hdead] at hchk
    refine ⟨fun h1 h2 h3 => absurd (by simp [h1, h2, h3]) hdead, fun _ => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hinPost : ∀ j, isInertPost G c stepK node.expression extraInert j = true → fieldsOf (push v ρ j) = [] :=
      fun j hj => (isInertPost_sound hρm_inert hval_lt (hT_inert hT) hsteps j hj).1
    have hfinish : ∀ (post : SpecNode),
        PlainFreshPost U ρ v h' post →
        ((match node.continuation with
          | .ret => (!freshRegion || post.freshArr.contains 0) && (!freshObj || post.freshObjExact.contains 0) && (!freshArrFields || post.freshArrFields.contains 0)
          | _ => true) &&
         (LocalConfinement.normalExits node).all fun (t, pushed) =>
           edgeOk spec post (isInertPost G c stepK node.expression extraInert) pushed t.mapping (tbl.at t.label)) = true →
        (node.continuation = .ret →
          (freshRegion = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
          (freshObj = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
          (freshArrFields = true → ∀ kf loc, (kf, loc) ∈ fieldsOf v →
            ∀ u, h'[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false)) ∧
        ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
          PlainFreshAt U tbl t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
      intro post hpfPost hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hretOk, hnormOk⟩ := hok
      refine ⟨fun hret => ?_, fun t pushed hm => ?_⟩
      · rw [hret] at hretOk
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hretOk
        refine ⟨fun hfr => ?_, fun hfo => ?_, fun hfaf => ?_⟩
        · rcases hretOk.1.1 with h | h
          · rw [hfr] at h; cases h
          · exact hpfPost.freshArr 0 h
        · rcases hretOk.1.2 with h | h
          · rw [hfo] at h; cases h
          · exact hpfPost.freshObjExact 0 h
        · rcases hretOk.2 with h | h
          · rw [hfaf] at h; cases h
          · exact hpfPost.freshArrFields 0 h
      · exact edgeOk_plainFresh rfl (List.all_eq_true.mp hnormOk (t, pushed) hm) hpfPost hinPost
    cases hex : extraSpec with
    | some csp =>
      rw [hex] at hchk; dsimp only at hchk
      have h_if_some : ∀ (b : Bool) (x : SpecNode) (P : SpecNode → Bool),
          (match (if b then some x else none) with | none => false | some p => P p) = true → P x = true := by
        intro b x P h; cases b <;> simp_all
      have hpost_ok := h_if_some _ _ _ hchk
      have hpfU : PlainFreshAt U tbl l ρ s.h := hpf.mono hmU hWext s.ok hρ
      have hpfPost : PlainFreshPost U ρ v h'
          { links := (tbl.at l).shift.links, freshSpines := (tbl.at l).shift.freshSpines,
            freshObj := (tbl.at l).shift.freshObj, freshObjExact := (tbl.at l).shift.freshObjExact,
            freshView := (tbl.at l).shift.freshView.filter (·.2.isEmpty),
            modOwned := (tbl.at l).shift.modOwned, modOwnedView := (tbl.at l).shift.modOwnedView,
            modNested := (tbl.at l).shift.modNested, modClosure := (tbl.at l).shift.modClosure,
            modGetFn := (tbl.at l).shift.modGetFn,
            freshClosures := (tbl.at l).shift.freshClosures, linkOrInert := (tbl.at l).shift.linkOrInert,
            freshFields :=
              ((tbl.at l).freshFields.filter fun p =>
                HeapExpressionRules.stableFirst G c.context p.1 p.2 || nullishSlot G c.context p.1).map fun p => (p.1 + 1, p.2) } := by
        refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun j hj loc hloc => ?_),
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
        obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
        exact hpfU.freshObjExact j₀ hm loc hloc
      exact hfinish _ hpfPost (Bool.and_eq_true_iff.mp hpost_ok).1
    | none =>
      rw [hex] at hchk; dsimp only at hchk
      split at hchk
      · cases hchk
      · rename_i post hsc
        have hpfPost := stepCheck_plainFresh_ok_gen hsc hcodes hsums hok₀ he hρ hkS
          hval_lt hρm_inert (hnonPure hex) hread hsat hpf hsafe href hval hsteps hkn hWext hokU (hown hex) (hcall hex)
        exact hfinish post hpfPost (Bool.and_eq_true_iff.mp hchk).1

/-- Soundness of `checkNode` for world-monotone `PlainFreshAt` on normal steps
(unmasked `ρm = ρ`). -/
theorem checkNode_sound_plainFresh {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool}
    {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU} {T : Fam}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv
      (fun _ => false) extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hpf : PlainFreshAt s.W tbl l ρ s.h)
    (hT_inert : T mU U v → LocalConfinement.inertTy G c.type = true →
      fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h') (hT : T mU U v)
    (hown : extraSpec = none → ProgramTyping.isPlainOwnAlloc node.expression = true →
      ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false)
    (hcall : extraSpec = none → ∀ d eff, deriv = some d →
      LocalConfinement.derivChecked G images codes sums c node stepK d = true →
      ExpressionEffects.selectedOperands d = true →
      (ProgramCertificates.claim d).type = c.type →
      ExpressionEffects.selectedEffect d = some eff →
      eff.plainFreshResult = true →
      (eff.schema.normal.freshRegionResult = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshObjectResult = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
      (eff.schema.normal.freshArrFieldsResult = true →
        ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, h'[loc]? = some u →
          ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false) ∧
      (eff.schema.normal.freshBufferResult = true → ∀ sp, HeapKnowledge.elementsOf v = some sp → isConfined U sp = false))
    (hextra : ∀ j, j < c.context.length → extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none) :
    (useThrowOnly = true → onThrow = false → (tbl.at l).throwOnly = true →
      node.continuation ≠ .ret ∧ ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node → (tbl.at t.label).throwOnly = true) ∧
    (¬(useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) →
      (node.continuation = .ret →
        (freshRegion = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
        (freshObj = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
        (freshArrFields = true → ∀ kf loc, (kf, loc) ∈ fieldsOf v →
          ∀ u, h'[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false)) ∧
      ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
        PlainFreshAt U tbl t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h') :=
  checkNode_sound_plainFresh_gen hchk hcodes hsums hok₀ he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (isInertSlot_sound he hkS hextra)
    (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ => rfl)
    hsat hpf hT_inert hsafe href hval hsteps hkn hWext hokU hT hown hcall

/-- Soundness of `checkNode` for world-monotone `PlainFreshAt` on handler exits. -/
theorem checkNode_sound_handler_plainFresh {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool}
    {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {e : Val}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv
      (fun _ => false) extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hρ : RootsOk s.W ρ)
    (hpf : PlainFreshAt s.W tbl l ρ s.h)
    (hWext : WExt (trunc mU hmU s.W) U) :
    ∀ t, node.handler = some t →
      (useThrowOnly = true ∧ onThrow = false ∧ (tbl.at t.label).throwOnly = true) ∨
      PlainFreshAt U tbl t.label (mapEnv t.mapping (push e ρ)) h' := by
  intro t ht
  have hpfU : PlainFreshAt U tbl l ρ s.h := hpf.mono hmU hWext s.ok hρ
  unfold checkNode at hchk; dsimp only at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead hchk
    rw [ht] at hchk
    exact .inl ⟨hdead.1.1, hdead.1.2, hchk.2⟩
  · rw [ite_eq_right hdead] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [ht] at hchk; dsimp only at hchk
    split at hchk
    · cases hchk
    · have hhand := (Bool.and_eq_true_iff.mp hchk).2
      by_cases hhd : (useThrowOnly && !onThrow && (tbl.at t.label).throwOnly) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhd
        exact .inl ⟨hhd.1.1, hhd.1.2, hhd.2⟩
      · right
        rw [ite_eq_right hhd] at hhand
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hhand
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hfan_pair⟩, hfaf⟩, _⟩, hfvc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hfoe⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hhand
        have hsplit : ∀ {P : Prop} [Decidable P] {a b : Bool}, (if P then a else b) = true → (P ∧ a = true) ∨ (¬P ∧ b = true) := by
          intro P inst a b h; by_cases hp : P
          · simp only [hp, ↓reduceIte] at h; exact .inl ⟨hp, h⟩
          · simp only [hp, ↓reduceIte] at h; exact .inr ⟨hp, h⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j hj sp hsp
          rcases hsplit hfan_pair with ⟨_, hpair⟩ | ⟨_, hpair⟩
          · have hfa := (Bool.and_eq_true_iff.mp hpair).1
            have h1 := List.all_eq_true.mp hfa j hj
            simp only [mapEnv] at hsp
            cases hsl : PointClaims.slot t.mapping j with
            | zero => rw [hsl] at h1; cases h1
            | succ k0 =>
              rw [hsl] at h1 hsp; simp only [push] at hsp
              exact hpfU.freshArr k0 (List.contains_iff_mem.mp h1) sp hsp
          · have hfa := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hpair).1
            rw [hfa] at hj; cases hj
        · intro j hj sp hsp
          rcases hsplit hfan_pair with ⟨_, hpair⟩ | ⟨_, hpair⟩
          · have hfan := (Bool.and_eq_true_iff.mp hpair).2
            have h1 := List.all_eq_true.mp hfan j hj
            simp only [mapEnv] at hsp
            cases hsl : PointClaims.slot t.mapping j with
            | zero => rw [hsl] at h1; cases h1
            | succ k0 =>
              rw [hsl] at h1 hsp; simp only [push] at hsp
              rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
              · exact hpfU.freshArrNull k0 (List.contains_iff_mem.mp h1a) sp hsp
              · exact hpfU.freshArr k0 (List.contains_iff_mem.mp h1b) sp hsp
          · have hfan := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hpair).2
            rw [hfan] at hj; cases hj
        · intro j hj loc hloc
          have h1 := List.all_eq_true.mp hfoe j hj
          simp only [mapEnv] at hloc
          cases hsl : PointClaims.slot t.mapping j with
          | zero => rw [hsl] at h1; cases h1
          | succ k0 =>
            rw [hsl] at h1 hloc; simp only [push] at hloc
            exact hpfU.freshObjExact k0 (List.contains_iff_mem.mp h1) loc hloc
        · intro _ hj; rw [hfaf] at hj; cases hj
        · intro _ hj; rw [hfvc] at hj; cases hj

end PlainFresh

end Verification.EffectSpecCheck
