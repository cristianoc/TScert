module

public import Verification.Verifier.Programs.TolerantFramesPoly.SelfPolySteps
public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstSound

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 6: Unified polymorphic single-pass walk (`polyPreA`, `nodesChecked_poly`, `run_sound_pass_poly`) -/

section PolyWalk
variable {ι : Type} [Labels ι]

private theorem scopedAt_nil_of_all_empty {st : PolyCalls.ScopedTable}
    (hall : st.slots.all (·.isEmpty) = true) (l : Nat) : st.at l = [] := by
  unfold PolyCalls.ScopedTable.at
  cases h : st.slots[l]? with
  | none =>
    have hge : ¬ l < st.slots.size := fun hlt => by rw [Array.getElem?_eq_getElem hlt] at h; cases h
    simp [Array.getD, hge]
  | some xs =>
    have hlt : l < st.slots.size := by
      cases Nat.lt_or_ge l st.slots.size with
      | inl hlt => exact hlt
      | inr hge => rw [Array.getElem?_eq_none hge] at h; cases h
    have hxs : st.slots[l] = xs := by rw [Array.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
    have he : xs.isEmpty = true := Array.all_eq_true_iff_forall_mem.mp hall xs (hxs ▸ Array.getElem_mem hlt)
    unfold Array.getD; simp [hlt, hxs, List.isEmpty_iff.mp he]

private theorem maskScoped_nil (ρ : Env) : ScopedCallbacks.maskScoped [] ρ = ρ := by
  funext i; simp [ScopedCallbacks.maskScoped]

private theorem region_mem_maskVal {h : Heap} {l : Nat} :
    ∀ {r : Footprints.Region} {S : List Nat} {ρ : Env},
      r.mem (ScopedCallbacks.maskScoped S ρ) h l = true → r.mem ρ h l = true := by
  have hmask_empty : ∀ (v : Val) (P : Val → Bool),
      (∀ oid, P (ScopedCallbacks.loopFnAt oid) = false) →
      P (ScopedCallbacks.maskVal v) = true → P v = true := by
    intro v P hemp hv
    cases v with
    | objAt fs cc oid =>
      cases cc with
      | absent => exact hv
      | _ => simp only [ScopedCallbacks.maskVal] at hv; rw [hemp oid] at hv; cases hv
    | _ => exact hv
  have hreadPath_loop : ∀ (p : List String) (oid : Nat),
      HeapKnowledge.readPath h (ScopedCallbacks.loopFnAt oid) p =
        if p.isEmpty then some (ScopedCallbacks.loopFnAt oid) else none := by
    intro p oid; cases p <;> simp [HeapKnowledge.readPath, ScopedCallbacks.loopFnAt]
  have hstep : ∀ (x : Nat) (S : List Nat) (ρ : Env) (P : Val → Bool),
      (∀ oid, P (ScopedCallbacks.loopFnAt oid) = false) →
      P (ScopedCallbacks.maskScoped S ρ x) = true → P (ρ x) = true := by
    intro x S ρ P hemp hp
    cases hxs : S.contains x with
    | false => rwa [ScopedCallbacks.maskScoped_not_mem hxs] at hp
    | true =>
      have hm : P (ScopedCallbacks.maskVal (ρ x)) = true := by
        simpa [ScopedCallbacks.maskScoped, List.contains_iff_mem.mp hxs] using hp
      exact hmask_empty (ρ x) P hemp hm
  intro r S ρ hr
  cases r with
  | cls _ | allFields | all => exact hr
  | field x k =>
    exact hstep x S ρ (fun v => (fieldsOf v).lookup k == some l)
      (fun oid => by simp [ScopedCallbacks.loopFnAt, fieldsOf]) hr
  | fields x =>
    exact hstep x S ρ (fun v => (Footprints.fieldLocs v).contains l)
      (fun oid => by simp [ScopedCallbacks.loopFnAt, Footprints.fieldLocs, fieldsOf]) hr
  | cells x =>
    exact hstep x S ρ (fun v => (Footprints.spineCells h v).contains (some l))
      (fun oid => by simp [ScopedCallbacks.loopFnAt, Footprints.spineCells, Footprints.entriesAt, HeapKnowledge.descriptorSpine, fieldsOf]) hr
  | path x p k =>
    exact hstep x S ρ
      (fun v => match HeapKnowledge.readPath h v p with | some u => (fieldsOf u).lookup k == some l | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, fieldsOf]) hr
  | pathFields x p =>
    exact hstep x S ρ
      (fun v => match HeapKnowledge.readPath h v p with | some u => (Footprints.fieldLocs u).contains l | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, Footprints.fieldLocs, fieldsOf]) hr
  | pathCells x p =>
    exact hstep x S ρ
      (fun v => match HeapKnowledge.readPath h v p with | some u => (Footprints.spineCells h u).contains (some l) | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, Footprints.spineCells, Footprints.entriesAt, HeapKnowledge.descriptorSpine, fieldsOf]) hr
  | viewBuffer x p =>
    exact hstep x S ρ
      (fun v => match (HeapKnowledge.readPath h v p).bind (HeapKnowledge.viewBufferOf h) with
        | some b => match h[l]? with | some (.viewSpine _ b' _) => b' == b | _ => false
        | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine]) hr
  | spine x p =>
    exact hstep x S ρ
      (fun v => match HeapKnowledge.readPath h v p with | some u => HeapKnowledge.elementsOf u == some l | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, HeapKnowledge.elementsOf]) hr
  | elemSpines x p =>
    exact hstep x S ρ
      (fun v => match HeapKnowledge.readPath h v p with
        | some u => (Footprints.spineCells h u).any fun o => match o with
          | some c => match h[c]? with | some w => (fieldsOf w).lookup arraySpineKey == some l | none => false
          | none => false
        | none => false)
      (fun oid => by rw [hreadPath_loop]; cases p <;> simp [ScopedCallbacks.loopFnAt, Footprints.spineCells, Footprints.entriesAt, HeapKnowledge.descriptorSpine, fieldsOf]) hr

private theorem supported_maskScoped {T : Footprints.Footprint} {S : List Nat} {ρ : Env} {h h' : Heap}
    (hs : Footprints.Supported T ρ h h') :
    Footprints.Supported T (ScopedCallbacks.maskScoped S ρ) h h' :=
  fun e he l v hmem hv => hs e he l v (region_mem_maskVal hmem) hv

private theorem refs_sub_instantiate (ρ : Env) (e : Tm) :
    ∀ d, ∀ r ∈ refs e, r ∈ refs (instantiate d ρ e) := by
  induction e using Tm.induct with
  | var _ => intro _ _ hr; simp [refs] at hr
  | _ =>
    intro d r hr
    simp only [instantiate, refs, refsArgs_eq, instantiateArgs_eq_map, List.mem_append, List.mem_flatMap,
      List.mem_map] at hr ⊢
    grind

private theorem refsOk_instantiate_maskScoped {n : Nat} {W : WorldT n} {S : List Nat} {ρ : Env}
    {t : Tm} (hr : RefsOk W (instantiate 0 ρ t)) (hρ : RootsOk W ρ) :
    RefsOk W (instantiate 0 (ScopedCallbacks.maskScoped S ρ) t) := fun r hrm =>
  (Kinds.instantiate_refs (ScopedCallbacks.maskScoped S ρ) t 0 r hrm).elim
    (fun hrt => hr r (refs_sub_instantiate ρ t 0 r hrt))
    (fun ⟨i, hi⟩ => ScopedCallbacks.rootsOk_maskScoped hρ i r hi)

omit [Labels ι] in
private theorem passPreA_env_congr {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {l : Nat} {ρ₁ ρ₂ : Env} {m : Nat} {s : IndexedHeap}
    (hp : passPreA G w startNames ε ctx stated l ρ₁ m s)
    (hlen : (w.entry l).names.length ≤ (ctx l).length)
    (hagree : ∀ y, y < (ctx l).length → ρ₂ y = ρ₁ y)
    (hscoped : ∀ x, Scoped 0 (ρ₂ x))
    (hassert : ∀ req, stated l = some req → HeapKnowledge.Holds req ε ρ₁ s.h → HeapKnowledge.Holds req ε ρ₂ s.h) :
    passPreA G w startNames ε ctx stated l ρ₂ m s := by
  refine ⟨⟨⟨hp.1.1.1, ?_⟩, ⟨hscoped, fun i A hi => ?_⟩⟩, fun req hr => ?_⟩
  · obtain ⟨η, hn, hrest⟩ := hp.1.1.2
    refine ⟨η, fun i x hi => ?_, hrest⟩
    rw [hagree i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 hlen)]
    exact hn i x hi
  · rw [hagree i (List.getElem?_eq_some_iff.mp hi).1]
    exact hp.1.2.2 i A hi
  · exact hassert req hr (hp.2 req hr)

/-- Node assertion for an effect-polymorphic single-pass run (`c.poly = some g`,
`c.confinement = some conf`): carries the walk's mark on the masked environment
`maskScoped (g.scopedSlots.at l) ρ`, `ScopedSlotsAt` on `ρ`, budget bound `s.n ≤ k₀`
and `WExt`, entry heap lower bound, role preservation from `W₀`, `OldPublicAt`,
`ClosureAt`, and an existential `Priv` witnessing BOTH `ConfinedWith ... Priv`
AND (when `g.selfPoly = some sp`) `SelfPolyState ... Priv`. -/
private def polyPreA {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (inputs : List (Ty ι)) (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (widthFn : Nat → Nat)
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp) :
    Nat → Assertion :=
  fun l ρ m s =>
    marked (passPreA G w startNames ε ctx stated) l (ScopedCallbacks.maskScoped (g.scopedSlots.at l) ρ) m s ∧
    ScopedCallbacks.ScopedSlotsAt g.scopedSlots l ρ ∧
    (∃ hle : s.n ≤ k₀, WExt (trunc s.n hle W₀) s.W) ∧
    ε.heap.length ≤ s.h.length ∧
    (∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc) ∧
    LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h ∧
    LocalConfinement.DirectPublicAt conf l ρ W₀ ε.heap ∧
    PolyCalls.ClosureAt g.closures l ρ ∧
    ∃ Priv : Nat → Prop,
      LocalConfinement.ConfinedWith conf widthFn l ρ ε.heap.length s.h Priv ∧
      ∀ {sp} (hsp : g.selfPoly = some sp), Nonempty (SelfPolyState (hsp ▸ sctx) l ρ s.h Priv)

omit [Labels ι] in
private theorem polyPreA_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {inputs : List (Ty ι)} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp}
    {m : Nat} :
    AdminClosed (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx) m := by
  intro l ρ s s' ha hh ⟨hmk, hsc, ⟨hle, hwext⟩, hlen, hroles, hold, hdir, hclos, Priv, hcf, hspSt⟩
  have hmk' : marked (passPreA G w startNames ε ctx stated) l (ScopedCallbacks.maskScoped (g.scopedSlots.at l) ρ) m s' :=
    ⟨passPreA_adminClosed l _ s s' ha hh hmk.1, Nat.le_trans hmk.2 ha.length_le⟩
  exact ⟨hmk', hsc, ⟨Nat.le_trans ha.1 hle, wext_compose hle ha.1 hwext ha.2⟩,
    hh ▸ hlen, roles_transfer_poly ha hlen hroles, hh ▸ hold, hdir, hclos, Priv, hh ▸ hcf,
    fun {sp} hsp => hh ▸ hspSt hsp⟩

private theorem checkBeforeCbNode_normal {g : PolyCalls.Goal} {sp : PolyCalls.SelfPoly}
    {l : Nat} {node : Node} {t : Target} {pushed : Bool}
    (hchk : PolyCalls.checkBeforeCbNode g sp l node = true)
    (hmem : (t, pushed) ∈ LocalConfinement.normalExits node)
    (hnext : sp.isBeforeCb t.label = true) :
    sp.isBeforeCb l = true ∧
    sp.cbNodes.all (fun cb => cb.node != l) = true ∧
    g.callInsts.all (fun ci => ci.node != l || ci.insts.all fun
      | .forwardVar .. | .joinInline .. => false
      | .empty | .closed .. => true) = true := by
  simp only [PolyCalls.checkBeforeCbNode, Bool.and_eq_true, List.all_eq_true] at hchk
  have h1 := hchk.1 (t, pushed) hmem
  simp only [hnext, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, List.any_eq_false] at h1
  refine ⟨h1.1, List.all_eq_true.mpr (fun cb hcb => ?_), List.all_eq_true.mpr (fun ci hci => ?_)⟩
  · have := h1.2.1 cb hcb; simpa using this
  · have := h1.2.2 ci hci
    simp only [beq_iff_eq, not_and] at this
    by_cases heq : ci.node = l
    · simp only [heq, bne_self_eq_false, Bool.false_or, List.all_eq_true]
      have hna := this heq
      intro ik hik
      cases ik with
      | empty => rfl
      | closed _ _ _ => rfl
      | forwardVar _ _ _ => exact False.elim (hna (List.any_eq_true.mpr ⟨_, hik, rfl⟩))
      | joinInline _ _ _ _ _ => exact False.elim (hna (List.any_eq_true.mpr ⟨_, hik, rfl⟩))
    · simp [heq]

private theorem checkBeforeCbNode_handler {g : PolyCalls.Goal} {sp : PolyCalls.SelfPoly}
    {l : Nat} {node : Node} {t : Target}
    (hchk : PolyCalls.checkBeforeCbNode g sp l node = true)
    (hh : node.handler = some t) :
    sp.isBeforeCb t.label = false := by
  simp only [PolyCalls.checkBeforeCbNode, hh, Bool.and_eq_true] at hchk
  cases hchk.2

/-- Result postcondition `Qres` for `nodesChecked_poly`: `True` when `g.selfPoly = none`,
`Interleaved` when `g.selfPoly = some sp`. -/
private def polyQres {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀} {inputs : List (Ty ι)}
    {L : List Tm} {d : Tm} {h₀ : Heap} {g : PolyCalls.Goal}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ h₀ inputs L d sp) :
    Heap → Prop :=
  fun h' => ∀ {sp} (hsp : g.selfPoly = some sp),
    CallEffects.Interleaved sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
      (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h'
      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))

/-- Combine two world-independent `SafePostExc` postconditions on the same deterministic term. -/
private theorem safePostExc_and_both {Ξ T : Fam} {Q₁ Q₂ : Heap → Tm → Prop} {R₁ R₂ : Heap → Prop} :
    ∀ {n W₁ W₂ h t},
      SafePostExc Ξ T Q₁ R₁ n W₁ h t → SafePostExc Ξ T Q₂ R₂ n W₂ h t →
      SafePostExc Ξ T (fun h' u => Q₁ h' u ∧ Q₂ h' u) (fun h' => R₁ h' ∧ R₂ h') n W₁ h t
  | 0, _, _, _, _, h1, _ => h1
  | _ + 1, _, _, _, _, h1, h2 => by
    refine ⟨h1.1, ?_⟩
    rcases h1.2 with (⟨hv, ht, hq1⟩ | ⟨hth, hr1⟩) | ⟨U, h', t', hx, hu, st1, hh1, hn1⟩
    · rcases h2.2 with (⟨_, _, hq2⟩ | ⟨hth2, _⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hv, ht, hq1, hq2⟩)
      · exact absurd hth2 (val_not_thrown hv)
      · exact absurd st2 (value_no_step hv)
    · rcases h2.2 with (⟨hv2, _, _⟩ | ⟨_, hr2⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact absurd hth (val_not_thrown hv2)
      · exact .inl (.inr ⟨hth, hr1, hr2⟩)
      · exact absurd st2 hth.no_step
    · rcases h2.2 with (⟨hv2, _, _⟩ | ⟨hth2, _⟩) | ⟨U2, h2', t2', _, _, st2, _, hn2⟩
      · exact absurd st1 (value_no_step hv2)
      · exact absurd st1 hth2.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h', t', hx, hu, st1, hh1, safePostExc_and_both hn1 hn2⟩

private theorem selectedEffect_not_makeAt {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {images : InstanceImageCheck G} {k : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ProgramCertificates.ReadSummary ι)} :
    ∀ (d : ProgramCertificates.Evidence ι) {eff},
      (ProgramCertificates.checkTreeUsing G images d codes sums = true ∨
        PromiseCalls.requiresTree G images k codes sums d = true) →
      ExpressionEffects.selectedEffect d = some eff →
      ∀ cc ns xs, (ProgramCertificates.claim d).term ≠ .makeAt cc ns xs
  | .node j r ps, eff, hchk_d, hsel, cc, ns, xs, hjeq => by
    simp only [ProgramCertificates.claim] at hjeq
    cases r <;> try (simp [ExpressionEffects.selectedEffect] at hsel)
    · rcases hchk_d with hc | hr
      · rw [ProgramCertificates.checkTreeUsing_eq] at hc
        simp [ProgramCertificates.LocalUsing, hjeq] at hc
      · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp,
          ProgramCertificates.LocalUsing, hjeq] at hr
    · rcases hchk_d with hc | hr
      · rw [ProgramCertificates.checkTreeUsing_eq] at hc
        simp [ProgramCertificates.LocalUsing, hjeq] at hc
      · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp] at hr
    · rcases hchk_d with hc | hr
      · rw [ProgramCertificates.checkTreeUsing_eq] at hc
        simp [ProgramCertificates.LocalUsing, hjeq] at hc
      · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp,
          ProgramCertificates.LocalUsing, hjeq] at hr
    · cases ps with
      | nil => simp [ExpressionEffects.selectedEffect] at hsel
      | cons p rest =>
        cases rest with
        | cons _ _ => simp [ExpressionEffects.selectedEffect] at hsel
        | nil =>
          simp only [ExpressionEffects.selectedEffect] at hsel
          rcases hchk_d with hc | hr
          · rw [ProgramCertificates.checkTreeUsing_eq] at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
            have hcp : ProgramCertificates.checkTreeUsing G images p codes sums = true :=
              hc.2 ⟨p, List.mem_singleton_self p⟩ (List.mem_attach _ _)
            have hteq : (ProgramCertificates.claim p).term = j.term := by
              simp only [ProgramCertificates.LocalUsing, List.map_cons, List.map_nil] at hc
              exact hc.1.2.1
            exact selectedEffect_not_makeAt (k := k) p (.inl hcp) hsel cc ns xs (hteq.trans hjeq)
          · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at hr
            have hteq : (ProgramCertificates.claim p).term = j.term := by
              simp only [ProgramCertificates.LocalUsing] at hr
              exact hr.1.2.1
            have hrp : PromiseCalls.requiresTree G images k codes sums p = true := by
              cases p with
              | node j' r' ps' =>
                cases r' with
                | app _ => exact hr.2
                | construct _ => exact hr.2
                | _ => simp [PromiseCalls.requiresApp] at hr
            exact selectedEffect_not_makeAt (k := k) p (.inr hrp) hsel cc ns xs (hteq.trans hjeq)

mutual
private theorem tmMentionsAny_nil_poly (d : Nat) : ∀ t : Tm, ScopedCallbacks.tmMentionsAny [] d t = false
  | .var _ => by simp [ScopedCallbacks.tmMentionsAny]
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ | .arr _ | .viewSpine _ _ _ => rfl
  | .objAt _ .absent _ | .objAt _ (.view _ _ _) _ => rfl
  | .objAt _ (.bound t r pre) _ => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d t, tmMentionsAny_nil_poly d r, tmMentionsAnyList_nil_poly d pre]
  | .objAt _ (.graph _ _ _ _ caps _ _ _) _ => tmMentionsAnyList_nil_poly d caps
  | .makeAt .absent _ xs | .makeAt (.view _ _ _) _ xs => tmMentionsAnyList_nil_poly d xs
  | .makeAt (.bound t r pre) _ xs => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d t, tmMentionsAny_nil_poly d r,
        tmMentionsAnyList_nil_poly d pre, tmMentionsAnyList_nil_poly d xs]
  | .makeAt (.graph _ _ _ _ caps _ _ _) _ xs => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAnyList_nil_poly d caps, tmMentionsAnyList_nil_poly d xs]
  | .invoke f r args => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d f, tmMentionsAny_nil_poly d r, tmMentionsAnyList_nil_poly d args]
  | .construct f args => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d f, tmMentionsAnyList_nil_poly d args]
  | .letE a b => by simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d a, tmMentionsAny_nil_poly (d + 1) b]
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => tmMentionsAny_nil_poly d a
  | .indexAt a b | .writeAt _ a b | .arith _ a b | .elemAt a b | .truncSpine a b | .merge _ a b | .makeKey a b => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d a, tmMentionsAny_nil_poly d b]
  | .ite c a b | .setElem c a b => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d c, tmMentionsAny_nil_poly d a, tmMentionsAny_nil_poly d b]
  | .arrLit xs => tmMentionsAnyList_nil_poly d xs
  | .goto _ _ _ L d' _ => by simp [ScopedCallbacks.tmMentionsAny, tmMentionsAnyList_nil_poly d L, tmMentionsAny_nil_poly d d']
  | .frame _ _ t L d' _ _ _ => by
      simp [ScopedCallbacks.tmMentionsAny, tmMentionsAny_nil_poly d t, tmMentionsAnyList_nil_poly d L, tmMentionsAny_nil_poly d d']
termination_by structural t => t

private theorem tmMentionsAnyList_nil_poly (d : Nat) : ∀ ts : List Tm, ScopedCallbacks.tmMentionsAnyList [] d ts = false
  | [] => rfl
  | t :: ts => by simp [ScopedCallbacks.tmMentionsAnyList, tmMentionsAny_nil_poly d t, tmMentionsAnyList_nil_poly d ts]
termination_by structural ts => ts
end

private theorem stepPlainFresh_of_non_alloc_non_call {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {m : Nat} {U : WorldT m} {h' : Heap} {v : Val}
    (hno_po : ProgramTyping.isPlainOwnAlloc node.expression = false)
    (hno_call : (match node.expression with | .invoke .. | .construct .. => true | _ => false) = false) :
    StepPlainFresh G images codes sums c node stepK deriv U h' v := by
  refine ⟨(fun hpo => by rw [hno_po] at hpo; cases hpo), fun d eff _ hdc _ _ hse _ => ?_⟩
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdc
  have hc := hdc.1.1 ▸ selectedEffect_is_call (k := stepK) d hse hdc.2
  cases hx : node.expression <;> simp [hx] at hno_call hc

private theorem safePostExc_add_triv {Ξ T : Fam} {Qn : Post} {Qe : Heap → Prop} {n : Nat}
    {W : WorldT n} {h : Heap} {t : Tm}
    (hs : SafePostExc Ξ T Qn Qe n W h t) :
    SafePostExc Ξ (fun k U v => T k U v ∧ True) Qn Qe n W h t :=
  SafePostExc.consequence_below' (fun _ _ _ _ h => h) (fun _ _ _ _ h => ⟨h, trivial⟩)
    (fun _ _ h => h) (fun _ h => h) hs

/-- `NodesChecked` extended with `StepPlainFresh` on non-`extraCallSpecAt` steps
when `g.selfPoly = none`, sharing the step's `SafePostExc` world `U`. -/
private def NodesCheckedPolyPF {G : NormalGraph ι} (images_pf : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (P : Program)
    (claims : List (PointClaim ι)) (stepOf : Nat → Option (Stepped ι)) (g : PolyCalls.Goal)
    (pre : Nat → Assertion) (Ξ0 T0 : Fam) (Qres : Heap → Prop) (Qexc : Heap → Prop) (m : Nat) : Prop :=
  ∀ l ρ s, pre l ρ m s →
    ∃ node, P[l]? = some node ∧
      (RefsOk s.W (instantiate 0 ρ node.expression) → RootsOk s.W ρ →
        ∃ (Ξ T : Fam) (cn ce : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
          SafePostExc Ξ T (fun h' v => cn.Holds s.h h' ∧ Qn h' v) (fun h' => ce.Holds s.h h' ∧ Qe h')
            s.n s.W s.h (instantiate 0 ρ node.expression) ∧
          NodeObligations pre Ξ0 T0 Qres Qexc Ξ T cn ce Qn Qe ρ m s node.continuation node.handler ∧
          (∀ (c : PointClaim ι) (st : Stepped ι),
            claims[l]? = some c → stepOf l = some st →
            ∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
            (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ node.expression) s'.h v) →
            (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ T (s'.n + 1) U v) →
            g.selfPoly = none → g.extraCallSpecAt l = none →
            StepPlainFresh G images_pf codes sums c node st.stepK st.stepDeriv s'.W s'.h v))

private theorem NodesCheckedPolyPF.toNodesChecked {G : NormalGraph ι} {images_pf : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program}
    {claims : List (PointClaim ι)} {stepOf : Nat → Option (Stepped ι)} {g : PolyCalls.Goal}
    {pre : Nat → Assertion} {Ξ0 T0 : Fam} {Qres : Heap → Prop} {Qexc : Heap → Prop} {m : Nat}
    (h : NodesCheckedPolyPF images_pf codes sums P claims stepOf g pre Ξ0 T0 Qres Qexc m) :
    NodesChecked P pre Ξ0 T0 Qres Qexc m :=
  fun l ρ s hp =>
    let ⟨node, hP, hck⟩ := h l ρ s hp
    ⟨node, hP, fun hr hρ =>
      let ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hobl, _⟩ := hck hr hρ
      ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hobl⟩⟩

set_option maxHeartbeats 800000 in
/-- **Every checked node of a polymorphic walk delivers `polyPreA` and `polyQres`**,
dispatching across ordinary steps, scoped callback steps (var/test/make/CallInst/CbCallNode),
and polymorphic call steps (`stepChecked_poly_split` + `checkCallInst_sound`). -/
private theorem nodesChecked_poly {k₀ : Nat} {G : NormalGraph ι} {images images_pf : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {stepOf : Nat → Option (Stepped ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {Tres : Fam} {m : Nat}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hpc_ok : (∃ cbPosts, pc = .ordinary cbPosts) ∨ ∃ body ord, pc = .qualified body ord)
    (hassert_sc : (∀ t k, stated t = some k →
        ScopedCallbacks.knowledgeDisjointFrom (ctx t).length (g.scopedSlots.at t) k = true) ∨
      (g.scopedSlots.slots.all (·.isEmpty) = true ∧ g.scopedMkNodes.isEmpty = true))
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hsums_pf : SummariesSound G images_pf sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (hpubEntry : ∀ sp, g.selfPoly = some sp →
      ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hmcl_empty : ∀ l, (conf.at l).modClosure = [])
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true (conf.at l).ownedArr,
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l r.node r.c r.entry r.st ys
          (framedK (ε := ε) (HeapExpressionRules.framedReadContext G r.c.context) (HeapExpressionRules.directTypeSpineQuery G r.c.context) (framedFOf (SinglePass.combinedFramed conf (some g)))
            (framedSOf (SinglePass.combinedFramed conf (some g))) l r.st.stepK) ∧
        claims[l]? = some r.c ∧
        stepOf l = some r.st ∧
        LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv
          (g.extraCallSpecAt l) g.selfPoly.isNone r.st.stepEffect = true ∧
        PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
        ScopedCallbacks.checkGoalScopedNode G images codes sums claims polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv r.st.stepEffect = true) :
    NodesCheckedPolyPF images_pf codes sums P claims stepOf g
      (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) sctx)
      (excOf G) Tres (polyQres sctx) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let fr := SinglePass.combinedFramed conf (some g)
  intro l ρ s ⟨⟨hp, hm⟩, hsc_at, ⟨hle_n, hwext⟩, hm₀, hroles, hold, hdir, hclos, Priv, hcf, hspSt_ne⟩
  let S := g.scopedSlots.at l
  let ρm := ScopedCallbacks.maskScoped S ρ
  obtain ⟨na, ys, hY, hcl, hst_of, hchk_conf, hchk_goal, hchk_sc⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρm m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρm s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  have hρ_val_lt : ∀ i, i < na.c.context.length → isVal (ρ i) = true := by
    intro i hi
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).1
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]
      exact ObjectMerge.meaning_isVal (he.2 i _ (List.getElem?_eq_getElem hi))
  have hscoped_ρ : ∀ i, Scoped 0 (ρ i) := by
    intro i
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).2
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]; exact he.1 i
  refine ⟨na.node, na.hP, fun hr hρ => ?_⟩
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  obtain ⟨⟨⟨hclos_chk, hsp_nparams⟩, hself_meta⟩, ⟨hinst_ok, hself_ok⟩⟩ := hchk_goal
  have hchk_sc0 := hchk_sc
  simp only [ScopedCallbacks.checkGoalScopedNode, Bool.and_eq_true] at hchk_sc
  obtain ⟨⟨⟨hne_ok, hconfDisj⟩, hpre_ok⟩, hci_sc_ok⟩ := hchk_sc
  unfold ScopedCallbacks.checkScopedNode at hne_ok
  dsimp only at hne_ok
  have hne_parts : ∀ {b1 b2 : Bool}, (if b1 then false else b2) = true → b1 = false ∧ b2 = true := by
    intro b1 b2 hb; cases b1 <;> simp_all
  obtain ⟨hslots_not_bad, hne_ok⟩ := hne_parts hne_ok
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hslots_not_bad
  obtain ⟨⟨⟨⟨⟨⟨hS_lt_b, hS_own_b⟩, hS_arr_b⟩, hS_sp_b⟩, hS_ff_b⟩, hci_sp_sc⟩, hcb_sp_sc⟩ := hslots_not_bad
  have hS_arr : ∀ x ∈ (conf.at l).ownedArr, S.contains x = false := fun x hx => by
    simpa using List.all_eq_true.mp hS_arr_b x hx
  cases hce : ScopedCallbacks.checkScopedExpr G g l na.c na.node na.st.stepDeriv na.st.stepEffect with
  | none => rw [hce] at hne_ok; cases hne_ok
  | some resScoped =>
  rw [hce] at hne_ok
  have hcont_sc : ScopedCallbacks.checkScopedCont claims g.scopedSlots l na.node resScoped = true := hne_ok
  have hρ_m : RootsOk s.W ρm := ScopedCallbacks.rootsOk_maskScoped hρ
  have hcf_m : LocalConfinement.ConfinedWith conf widthFn l ρm ε.heap.length s.h Priv :=
    ScopedCallbacks.confinedWith_maskScoped hS_own_b hS_arr_b hS_sp_b hcf
  have hold_m : LocalConfinement.OldPublicAt conf l ρm W₀ ε.heap s.h :=
    ScopedCallbacks.oldPublicAt_maskScoped hS_ff_b hold
  have hdir_m : LocalConfinement.DirectPublicAt conf l ρm W₀ ε.heap :=
    ScopedCallbacks.directPublicAt_maskScoped hdir
  -- Helper: finish `NodeObligations` + `StepPlainFresh` from a real-`ρ` `SafePostExc` and step callbacks on `ρm`.
  have hfinish_real_ex : ∀ {Qpost : Heap → Val → Prop} {Extra : Fam}
      (hkS : HeapKnowledge.Holds na.st.stepK ε ρm s.h)
      (hsafe_real : SafePostExc (excOf G)
        (fun k U v => (meaning G na.c.type k U (if resScoped then ScopedCallbacks.maskVal v else v) ∧
          PromiseCalls.YieldsOk G ys ρm k U (if resScoped then ScopedCallbacks.maskVal v else v) ∧
          (resScoped = true → isVal v = true ∧ Scoped 0 v)) ∧ Extra k U v)
        (fun h' v => Footprints.Closed.top.Holds s.h h' ∧ Qpost h' v)
        (fun h' => Footprints.Closed.top.Holds s.h h')
        s.n s.W s.h (instantiate 0 ρ na.node.expression))
      (hstep_normal : ∀ (s' : IndexedHeap) (v : Val) (k : Nat),
        Admissible s s' → isVal v = true → k < s.n →
        Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v → Qpost s'.h v →
        StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l) startNames ε
          (push (if resScoped then ScopedCallbacks.maskVal v else v) ρm) m s' ∧
        HeapKnowledge.Holds na.st.stepOut ε
          (push (if resScoped then ScopedCallbacks.maskVal v else v) ρm) s'.h ∧
        ((∃ k', k' < s.n ∧ Steps k' s.h (instantiate 0 ρm na.node.expression) s'.h
            (if resScoped then ScopedCallbacks.maskVal v else v)) ∨
          StepNonFresh na.node na.entry na.st))
      (hstep_throw : ∀ (s' : IndexedHeap), Admissible s s' →
        StateHolds G ⟨na.entry.names, na.entry.store.dropHeap (fun _ => false), na.entry.fresh⟩
          (w.implies l) startNames ε ρm m s')
      (hsp_ex_of : ∀ (s' : IndexedHeap) v k, isVal v = true →
        Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v → k < s.n →
        ∀ sp_ex, g.extraCallSpecAt l = some sp_ex →
          ∃ modLoc : CallEffects.WorldPreds, (∀ loc, loc < ε.heap.length → modLoc.modLoc loc = isConfined W₀ loc) ∧ sp_ex.Holds modLoc ρ s.h s'.h)
      (hextra_spec : ∀ (s' : IndexedHeap) v k, isVal v = true →
        Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v → k < s.n →
        (LocalConfinement.isConfArrElemWrite na.c.context.length (conf.at l) na.node.expression = true →
          ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) →
        (LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) →
        (∀ ci, g.callInsts.find? (·.node == l) = some ci →
          ci.resultSpec.wf = true ∧ ci.width = na.c.context.length ∧ ci.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          ∃ modLoc : CallEffects.WorldPreds, (∀ loc, loc < ε.heap.length → modLoc.modLoc loc = isConfined W₀ loc) ∧ modLoc.FieldOk s.W ∧ ci.resultSpec.Holds modLoc ρ s.h s'.h) ∧
        (∀ sp cb, g.callInsts.find? (·.node == l) = none → g.selfPoly = some sp →
          sp.cbNodes.find? (·.node == l) = some cb →
          cb.boundAtNode.wf = true ∧ cb.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ s.h s'.h) ∧
        (∀ {sp} (hsp : g.selfPoly = some sp),
          ∃ owned',
            (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
            (∀ loc, owned' loc → loc < s'.h.length) ∧
            (∀ loc, (Classical.choice (hspSt_ne hsp)).owned loc → owned' loc) ∧
            (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
              ((Purity.inspectTerm na.node.expression && checkScope na.c.context.length na.node.expression) ||
               LocalConfinement.isConfArrElemWrite na.c.context.length (conf.at l) na.node.expression ||
               LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l)) = true →
              owned' loc) ∧
            (∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
              sp.isBeforeCb t.label = true → sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
              ∀ loc, ε.heap.length ≤ loc → loc < s'.h.length → owned' loc) ∧
            CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
              (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' s'.h ∧
            ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h))
      (hpf_extra : ∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
        (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v) →
        (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ Extra (s'.n + 1) U v) →
        g.selfPoly = none → g.extraCallSpecAt l = none →
        StepPlainFresh G images_pf codes sums na.c na.node na.st.stepK na.st.stepDeriv s'.W s'.h v),
      ∃ (Ξ T : Fam) (cn' ce' : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
        SafePostExc Ξ T (fun h' v => cn'.Holds s.h h' ∧ Qn h' v) (fun h' => ce'.Holds s.h h' ∧ Qe h')
          s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
        NodeObligations (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx)
          (excOf G) Tres (polyQres sctx) (fun _ => True) Ξ T cn' ce' Qn Qe ρ m s na.node.continuation na.node.handler ∧
        (∀ (c : PointClaim ι) (st : Stepped ι),
          claims[l]? = some c → stepOf l = some st →
          ∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
          (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v) →
          (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ T (s'.n + 1) U v) →
          g.selfPoly = none → g.extraCallSpecAt l = none →
          StepPlainFresh G images_pf codes sums c na.node st.stepK st.stepDeriv s'.W s'.h v) := by
    intro Qpost Extra hkS hsafe_real hstep_normal hstep_throw hsp_ex_of hextra_spec hpf_extra
    have hsafe_st := safePostExc_and_steps hsafe_real
    refine ⟨excOf G,
      fun k U v => (meaning G na.c.type k U (if resScoped then ScopedCallbacks.maskVal v else v) ∧
        PromiseCalls.YieldsOk G ys ρm k U (if resScoped then ScopedCallbacks.maskVal v else v) ∧
        (resScoped = true → isVal v = true ∧ Scoped 0 v)) ∧ Extra k U v,
      .top, .top,
      fun h' v => Qpost h' v ∧ ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v,
      fun _ => True,
      SafePostExc.weaken (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (fun _ h => ⟨h, trivial⟩) hsafe_st,
      ?_, fun c' st' hcl' hst' s' v hadm hv hst ⟨U, hU, _, hEx⟩ hself_n hex_n => by
        rw [hcl] at hcl'; cases hcl'
        rw [hst_of] at hst'; cases hst'
        exact hpf_extra s' v hadm hv hst ⟨U, hU, hEx⟩ hself_n hex_n⟩
    refine ⟨?_, ?_, ?_⟩
    · -- shape
      intro j U h' v _ hT _ _
      have hsh_m := nodeShape_of na.hshape hT.1.1
      cases hres_b : resScoped with
      | false => simpa [hres_b] using hsh_m
      | true =>
        rw [hres_b] at hcont_sc
        cases hck : na.node.continuation with
        | ret | bind _ | effect _ | tagBind _ _ _ => simp [ShapeOk]
        | branch _ _ | branchBind _ _ => simp [ScopedCallbacks.checkScopedCont, hck] at hcont_sc
    · -- normal
      intro s' v hact hv ⟨U_ab, hU_ab, ⟨hT_ab, hY_ab, hsc_ab⟩, _⟩ ⟨hq_post, k, hkn, hsteps⟩
      have hadm : Admissible s s' := hact.1
      let v_m := if resScoped then ScopedCallbacks.maskVal v else v
      have hv_m : isVal v_m = true := by
        cases hres_b : resScoped with
        | false => simpa [v_m, hres_b] using hv
        | true => simpa [v_m, hres_b] using ScopedCallbacks.maskVal_isVal hv
      have hT_vm : meaning G na.c.type s'.n s'.W v_m := by
        have := (meaning_adm G na.c.type).down_le (s'.n + 1) s'.n (Nat.le_succ _) U_ab v_m hT_ab
        rwa [hU_ab] at this
      have hy : PromiseCalls.YieldsOk G ys ρm s'.n s'.W v_m :=
        hY_ab.transfer s'.n (Nat.le_succ _) s'.W (by rw [hU_ab]; exact WExt_refl _)
      have hsc_v : Scoped 0 v := by
        cases hres_b : resScoped with
        | false =>
          have hT0 : meaning G na.c.type s'.n s'.W v := by simpa [v_m, hres_b] using hT_vm
          exact (meaning_value hT0).2
        | true =>
          exact (hsc_ab hres_b).2
      have he' : EnvOk G (na.c.type :: na.c.context) (push v_m ρm) s'.n s'.W :=
        (envOk_admissible hadm he).push hT_vm
      obtain ⟨hF, hout, hrun_or⟩ := hstep_normal s' v k hadm hv hkn hsteps hq_post
      have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
      have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
        htbP na.node (List.mem_of_getElem? na.hP)
      have hsp_ex := hsp_ex_of s' v k hv hsteps hkn
      have hinert_v : LocalConfinement.inertTy G na.c.type = true → TolerantFrames.Reach.Inert TolerantFrames.Reach.allC v := by
        intro hi
        cases hres_b : resScoped with
        | false =>
          simp only [v_m, hres_b, Bool.false_eq_true, ↓reduceIte] at hT_vm
          exact LocalConfinement.inertTy_sound hi hT_vm
        | true =>
          simp only [v_m, hres_b, ↓reduceIte] at hT_vm
          exact (ScopedCallbacks.inertTy_maskVal hi hT_vm).1
      have hwrite_inert : ∀ f x y, na.node.expression = .writeAt f (.var x) (.var y) →
          x < na.c.context.length → y < na.c.context.length →
          LocalConfinement.inertTy G (na.c.context.getD y []) = true →
          TolerantFrames.Reach.Inert TolerantFrames.Reach.allC (ρ y) := by
        intro f x y hweq _ hy_lt hi
        have hnot_m : ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false := by
          cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
          | false => rfl
          | true =>
            unfold ScopedCallbacks.checkScopedExpr at hce
            dsimp only at hce
            dsimp only [S] at hm_b; rw [hm_b] at hce
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hweq] at hce
            cases hce
        have hy_ns : S.contains y = false := by
          rw [hweq] at hnot_m
          simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff, Nat.sub_zero,
            Nat.zero_le, decide_true, Bool.true_and] at hnot_m
          exact hnot_m.2
        have hmy : ρm y = ρ y := ScopedCallbacks.maskScoped_not_mem hy_ns
        have hty_y := he.2 y _ (List.getElem?_eq_getElem hy_lt)
        rw [hmy] at hty_y
        have hget : na.c.context.getD y [] = na.c.context[y] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt]
        rw [hget] at hi
        exact LocalConfinement.inertTy_sound hi hty_y
      have hCallKeep_gen : LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
          Confinement.OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) := by
        intro hcc
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hconfDisj
          rw [hconfDisj.1.1.1] at hcc; cases hcc
        | false =>
          have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
          unfold LocalConfinement.confinedCallNormal at hcc
          cases hd : na.st.stepDeriv with
          | none => rw [hd] at hcc; cases hcc
          | some d =>
            rw [hd] at hcc; simp only [Bool.and_eq_true] at hcc
            obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
            cases heff : ExpressionEffects.selectedEffect d with
            | none => rw [heff] at hfc; cases hfc
            | some eff =>
              rw [heff] at hfc
              simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
              obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
              have hsafe : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
                  (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρm (ProgramCertificates.claim d).term))
                    (ExpressionEffects.actualsOf (instantiate 0 ρm (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
                  (instantiate 0 ρm (ProgramCertificates.claim d).term) := by
                rcases Bool.or_eq_true_iff.mp htree with htree | hreq
                · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                    (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
                  rw [heff] at heff'; cases heff'
                  exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                    (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
              rw [hterm] at hsafe
              have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn (hinst_eq.symm ▸ hsteps) hv
              have hcf_call : (∀ m, m < s.h.length → ¬ Priv m → s'.h[m]? = s.h[m]?) ∧
                  Confinement.OwnedArrays s'.h ρm (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) := by
                rcases Bool.or_eq_true_iff.mp hfc with hfr | hsp
                · have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
                  exact LocalConfinement.frameConfined_sound hfr hpf s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
                · cases hcs : PromiseCalls.callerSpec eff na.node.expression with
                  | none => rw [hcs] at hsp; cases hsp
                  | some sp =>
                    rw [hcs] at hsp
                    simp only [Option.any_some, LocalConfinement.specConfined] at hsp
                    cases hconv : LocalConfinement.specToFootprint sp with
                    | none => rw [hconv] at hsp; cases hsp
                    | some Φ =>
                      rw [hconv] at hsp
                      have hholds := PromiseCalls.callerSpec_holds hcs hcp
                      exact LocalConfinement.frameConfined_sound hsp (LocalConfinement.specToFootprint_post hconv hholds) s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
              refine ⟨hcf_call.1, ?_⟩
              intro x hx
              have hmx : ρm x = ρ x := ScopedCallbacks.maskScoped_not_mem (hS_arr x hx)
              exact ⟨fun loc hloc => (hcf_call.2 x hx).1 loc (hmx ▸ hloc),
                     fun loc hloc => (hcf_call.2 x hx).2.1 loc (hmx ▸ hloc),
                     hmx ▸ (hcf_call.2 x hx).2.2⟩
      have holdPubCall_gen : LocalConfinement.oldPublicCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          ModuleOwnership.OldPublicClosed W₀ ε.heap s.h → ModuleOwnership.OldPublicClosed W₀ ε.heap s'.h := by
        intro hop hcl
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hconfDisj
          rw [hconfDisj.1.1.2] at hop; cases hop
        | false =>
          have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
          unfold LocalConfinement.oldPublicCallNormal at hop
          cases hd : na.st.stepDeriv with
          | none => rw [hd] at hop; cases hop
          | some d =>
            rw [hd] at hop; simp only [Bool.and_eq_true] at hop
            obtain ⟨⟨hdc, hops⟩, hfc⟩ := hop
            cases heff : ExpressionEffects.selectedEffect d with
            | none => rw [heff] at hfc; cases hfc
            | some eff =>
              rw [heff] at hfc
              simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
              obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
              have hsafe : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
                  (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρm (ProgramCertificates.claim d).term))
                    (ExpressionEffects.actualsOf (instantiate 0 ρm (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
                  (instantiate 0 ρm (ProgramCertificates.claim d).term) := by
                rcases Bool.or_eq_true_iff.mp htree with htree | hreq
                · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                    (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
                  rw [heff] at heff'; cases heff'
                  exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
              rw [hterm] at hsafe
              have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn (hinst_eq.symm ▸ hsteps) hv
              have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
              refine hcl.of_keep_below fun m0 hm0 => ?_
              have hlt : m0 < s.h.length := Nat.lt_of_lt_of_le hm0 hm₀
              obtain ⟨u, hu⟩ : ∃ u, s.h[m0]? = some u := ⟨s.h[m0], List.getElem?_eq_getElem hlt⟩
              obtain ⟨u', hu', hch⟩ := hpf.2 m0 u hu
              rcases hch with rfl | ⟨⟨r', ch'⟩, hmem', hrm', hch'⟩
              · rw [hu', hu]
              · have h1 := List.all_eq_true.mp hfc (r', ch') hmem'
                simp only [Bool.or_eq_true, beq_iff_eq] at h1
                rcases h1 with rfl | hlr
                · simp only [Footprints.Change.Holds] at hch'; rw [hu', hch', hu]
                · exact absurd hm0 (Nat.not_lt.mpr (LocalConfinement.localRegion_mem_ge
                    (fun l' hp => (hcf_m.1 l' hp).1) hcf_m.2.2.1 hcf_m.2.2.2.1 hold_m.2 hlr hrm'))
      have hmodCall_gen : ∀ sp_m, LocalConfinement.modCallSpecWith G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = some sp_m →
          LocalConfinement.specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields sp_m = true →
          sp_m.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
        intro sp_m hmsp hksp
        have hmc_f : LocalConfinement.isModClosureCallTerm na.c.context.length (conf.at l).modClosure na.node.expression = false := by
          unfold LocalConfinement.isModClosureCallTerm; rw [hmcl_empty l]; split <;> simp
        have hmsp0 : LocalConfinement.modCallSpec G images codes sums na.c na.node na.st.stepK na.st.stepDeriv = some sp_m := by
          simpa [LocalConfinement.modCallSpecWith, hmc_f] using hmsp
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hconfDisj
          have h1 := hconfDisj.2.1
          rw [hmsp0] at h1; simp only [Option.all_some, Bool.not_eq_true'] at h1
          rw [h1] at hksp; cases hksp
        | false =>
          have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
          have hsp_m := (LocalConfinement.modCallSpec_sound hmsp0 hcodes hsums he hkS
            hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hkn).2
          have hns_sp := modCallSpec_mentionsNone_of_tm hmsp0 hm_b
          exact (specMentionsNone_holds_maskScoped hns_sp _ _ _).mp hsp_m
      have hFreshArr_gen : LocalConfinement.freshArrCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
          Confinement.OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
          (∀ loc, HeapKnowledge.elementsOf v = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
          (∀ loc, some loc ∈ Footprints.spineCells s'.h v → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
          Footprints.NoNonIndexOwnFields v := by
        intro hfa
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hconfDisj
          have hcc_f := hconfDisj.1.1.1
          unfold LocalConfinement.freshArrCallNormal at hfa
          unfold LocalConfinement.confinedCallNormal at hcc_f
          cases hd : na.st.stepDeriv with
          | none => rw [hd] at hfa; cases hfa
          | some d =>
            rw [hd] at hfa hcc_f
            dsimp only at hcc_f
            simp only [Bool.and_eq_true] at hfa
            cases heff : ExpressionEffects.selectedEffect d with
            | none => rw [heff] at hfa; cases hfa.2
            | some eff =>
              rw [heff] at hfa hcc_f
              simp only [Bool.and_eq_true] at hfa
              simp [hfa.1.1, hfa.1.2, hfa.2.1] at hcc_f
        | false =>
          have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
          unfold LocalConfinement.freshArrCallNormal at hfa
          cases hd : na.st.stepDeriv with
          | none => rw [hd] at hfa; cases hfa
          | some d =>
            rw [hd] at hfa; simp only [Bool.and_eq_true] at hfa
            obtain ⟨⟨hdc, hops⟩, hfc⟩ := hfa
            cases heff : ExpressionEffects.selectedEffect d with
            | none => rw [heff] at hfc; cases hfc
            | some eff =>
              rw [heff] at hfc
              simp only [Bool.and_eq_true] at hfc
              obtain ⟨hfc, hfr⟩ := hfc
              simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
              obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
              have hsafe : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
                  (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρm (ProgramCertificates.claim d).term))
                    (ExpressionEffects.actualsOf (instantiate 0 ρm (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
                  (instantiate 0 ρm (ProgramCertificates.claim d).term) := by
                rcases Bool.or_eq_true_iff.mp htree with htree | hreq
                · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                    (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
                  rw [heff] at heff'; cases heff'
                  exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                    (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
              rw [hterm] at hsafe
              have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn (hinst_eq.symm ▸ hsteps) hv
              have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
              have hcf_call := LocalConfinement.frameConfined_sound hfc hpf s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
              obtain ⟨hel_v, hcells_v, hclean_v⟩ := LocalConfinement.freshArrResult_owned hfr hsafe (hinst_eq.symm ▸ hsteps) hv hkn
              refine ⟨hcf_call.1, ?_, hel_v, hcells_v, hclean_v⟩
              intro x hx
              have hmx : ρm x = ρ x := ScopedCallbacks.maskScoped_not_mem (hS_arr x hx)
              exact ⟨fun loc hloc => (hcf_call.2 x hx).1 loc (hmx ▸ hloc),
                     fun loc hloc => (hcf_call.2 x hx).2.1 loc (hmx ▸ hloc),
                     hmx ▸ (hcf_call.2 x hx).2.2⟩
      have hNoPrivLeak_gen : LocalConfinement.noPrivLeakCall G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          Confinement.ClosedOut s'.h Priv := by
        intro hnplc
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hconfDisj
          rw [hconfDisj.2.2] at hnplc; cases hnplc
        | false =>
          have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
          exact LocalConfinement.noPrivLeakCall_sound hnplc hcodes hsums he hkS
            (fun loc hp => (hcf_m.1 loc hp).2) hcf_m.2.1 (hwl ▸ hcf_m.2.2.2.2.2.1)
            hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hkn
      obtain ⟨hfr_cf, hout_cf, harrKeep, hconfCallKeep, Priv', hPriv'_sub, hexits_cf⟩ :=
        LocalConfinement.checkNode_sound_normal_with_gen hchk_conf hwl hρ_val_lt hscoped_ρ hinert_v
          hρ hρ' hm₀ htb hcf hv hsteps hCallKeep_gen
          (fun _ sp_ex hsp => by obtain ⟨modLoc, _, hholds⟩ := hsp_ex sp_ex hsp; exact ⟨modLoc, hholds⟩)
          hFreshArr_gen hNoPrivLeak_gen
      obtain ⟨hci_sp, hcb_sp, hself_next⟩ :=
        hextra_spec s' v k hv hsteps hkn harrKeep hconfCallKeep
      have hretAlias_not_in_S : ∀ {a : Nat},
          LocalConfinement.callRetAliasSlot G images codes sums na.c na.node na.st.stepK na.st.stepDeriv = some a →
          (∀ fn r args, na.node.expression = .invoke fn r args →
            (∀ s, r = .var s → S.contains s = false) ∧
            (∀ s, .var s ∈ args → S.contains s = false)) →
          S.contains a = false := by
        intro a hs0 hargs_ns
        unfold LocalConfinement.callRetAliasSlot at hs0
        cases hd : na.st.stepDeriv with
        | none => rw [hd] at hs0; cases hs0
        | some d =>
          rw [hd] at hs0; dsimp only at hs0
          split at hs0
          · cases heff : ExpressionEffects.selectedEffect d with
            | none => rw [heff] at hs0; cases hs0
            | some eff =>
              rw [heff] at hs0
              obtain ⟨lk, hlk_m, hlk_s⟩ := List.exists_of_findSome?_eq_some hs0
              split at hlk_s
              · rename_i hlt_lk
                simp only [Option.some.injEq] at hlk_s
                have hpos_lk : lk.value > 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt_lk; exact hlt_lk.1
                have ha_eq : lk.value = a + 1 := by omega
                cases hex : na.node.expression with
                | invoke fn r args =>
                  rw [hex] at hlk_m
                  simp only [PromiseCalls.sameLinks] at hlk_m
                  obtain ⟨F, _, hFm⟩ := List.mem_filterMap.mp hlk_m
                  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hFm
                  obtain ⟨p, _, b, hb_eq, hlk_eq⟩ := hFm
                  have hb_a : b = a := by
                    have hval_b : lk.value = b + 1 := by rw [← hlk_eq]
                    omega
                  subst b
                  have ⟨hr_ns, ha_ns⟩ := hargs_ns fn r args hex
                  cases p with
                  | zero =>
                    cases r <;> simp at hb_eq
                    subst hb_eq; exact hr_ns _ rfl
                  | succ j =>
                    dsimp only at hb_eq
                    cases haj : args[j]? with
                    | none => simp [haj] at hb_eq
                    | some tj =>
                      rw [haj] at hb_eq
                      cases tj <;> simp at hb_eq
                      subst hb_eq
                      exact ha_ns _ (List.mem_of_getElem? haj)
                | _ => rw [hex] at hlk_m; simp [PromiseCalls.sameLinks] at hlk_m
              · cases hlk_s
          · cases hs0
      have hretAliasPub_gen : LocalConfinement.callRetAliasPub G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ ε.heap (ρ x)) →
          ModuleOwnership.DirectOldPublic W₀ ε.heap v := by
        intro hra hpub
        simp only [LocalConfinement.callRetAliasPub, Bool.and_eq_true] at hra
        obtain ⟨hop, hslot⟩ := hra
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hconfDisj
          rw [hconfDisj.1.1.2] at hop; cases hop
        | false =>
          cases hs0 : LocalConfinement.callRetAliasSlot G images codes sums na.c na.node na.st.stepK na.st.stepDeriv with
          | none => rw [hs0] at hslot; cases hslot
          | some a =>
            rw [hs0] at hslot
            have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
            have hv_eq := LocalConfinement.callRetAliasSlot_sound hs0 hcodes hsums he hkS
              hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hkn
            have ha_pub : a ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hslot
            have hnot_in_S : S.contains a = false := hretAlias_not_in_S hs0 fun fn r args hex => by
              rw [hex] at hm_b
              simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hm_b
              refine ⟨fun s hr_eq => ?_, fun s hs_mem => ?_⟩
              · rw [hr_eq] at hm_b; simpa [ScopedCallbacks.tmMentionsAny] using hm_b.1.2
              · have go : ∀ (xs : List Tm), ScopedCallbacks.tmMentionsAnyList S 0 xs = false →
                    Tm.var s ∈ xs → S.contains s = false := by
                  intro xs hxs hmem
                  induction xs with
                  | nil => cases hmem
                  | cons hd tl ih =>
                    simp only [ScopedCallbacks.tmMentionsAnyList, Bool.or_eq_false_iff] at hxs
                    rcases List.mem_cons.mp hmem with rfl | htl
                    · simpa [ScopedCallbacks.tmMentionsAny] using hxs.1
                    · exact ih hxs.2 htl
                exact go args hm_b.2 hs_mem
            have hρm_a : ρm a = ρ a := ScopedCallbacks.maskScoped_not_mem hnot_in_S
            rw [hv_eq, hρm_a]
            exact hpub a ha_pub
      have hexits_old := LocalConfinement.checkNode_sound_oldPublic_extra_gen hchk_conf
        hρ_val_lt hinert_v hwrite_inert hρ hm₀ hroles ⟨Priv, hcf⟩ hold hv hsteps
        holdPubCall_gen hmodCall_gen hsp_ex hretAliasPub_gen
      have hreadStable_gen : ∀ f i, na.node.expression = .readAt (.str f) (.var i) →
          i < na.c.context.length → i ∈ (conf.at l).directPublic →
          HeapExpressionRules.stableAtOf G na.c.context i [] f = true →
          ModuleOwnership.OldPublicClosed W₀ ε.heap ε.heap →
          (∀ y ∈ (conf.at l).directPublic, ModuleOwnership.DirectOldPublic W₀ ε.heap (ρ y)) →
          ModuleOwnership.DirectOldPublic W₀ ε.heap v := by
        intro f i hex hilt hidir hst hcl₀ hdir_p
        have hm_f : ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false := by
          cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
          | false => rfl
          | true =>
            unfold ScopedCallbacks.checkScopedExpr at hce; dsimp only at hce
            dsimp only [S] at hm_b; rw [hm_b, hex] at hce; simp at hce
        have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_f
        have hns_i : S.contains i = false := by
          rw [hex] at hm_f; simpa [ScopedCallbacks.tmMentionsAny] using hm_f
        have hρm_i : ρm i = ρ i := ScopedCallbacks.maskScoped_not_mem hns_i
        exact LocalConfinement.readStable_directOldPublic hok₀ hle_n hwext he hilt hst hcl₀
          (hρm_i.symm ▸ hdir_p i hidir) hv (hex ▸ hinst_eq.symm ▸ hsteps)
      have hexits_dir := LocalConfinement.checkNode_sound_directPublic_exits_gen hchk_conf
        hρ_val_lt hinert_v hold hdir hv hsteps hretAliasPub_gen hreadStable_gen
      have hK : framedK (ε := ε) (HeapExpressionRules.framedReadContext G na.c.context) (HeapExpressionRules.directTypeSpineQuery G na.c.context) (framedFOf fr) (framedSOf fr) l na.st.stepK (push v_m ρm) s'.h := by
        intro hFl
        unfold framedFOf at hFl
        cases hfa : SinglePass.framedAt fr l with
        | none => rw [hfa] at hFl; cases hFl
        | some Ss =>
          have hsupp : ∀ fs ∈ framedSOf fr l, fs.SupportedIn na.st.stepK ρm s.h s'.h := by
            intro fs hSmem
            simp only [framedSOf, hfa, Option.getD_some] at hSmem
            have hsteps_mod : ∀ spMod, (l, spMod) ∈ conf.modOutsideNodes →
                ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false →
                Steps k s.h (instantiate 0 ρm na.node.expression) s'.h v_m := by
              intro spMod hmem_mod hm_b
              have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
              cases hres_b : resScoped with
              | false => simp only [v_m, hres_b, Bool.false_eq_true, ↓reduceIte]; exact hinst_eq.symm ▸ hsteps
              | true =>
                unfold ScopedCallbacks.checkScopedExpr at hce
                dsimp only at hce
                dsimp only [S] at hm_b; rw [hm_b, hres_b] at hce
                simp only [Bool.not_false, ↓reduceIte] at hce
                have hite_opt0 : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
                    (if b = true then x else none) = some y → b = true ∧ x = some y := by
                  intro α b x y hb
                  cases b with
                  | false => simp at hb
                  | true => exact ⟨rfl, by simpa using hb⟩
                cases hmk_b : (g.scopedMkNodes.find? (fun p => p.1 == l)).isSome with
                | true =>
                  rw [hmk_b] at hce; simp only [↓reduceIte] at hce
                  obtain ⟨hmk_se, _⟩ := hite_opt0 hce
                  simp only [Bool.and_eq_true] at hmk_se
                  exfalso
                  simp only [LocalConfinement.checkNode, Bool.and_eq_true, Bool.or_eq_true,
                    Bool.not_eq_true'] at hchk_conf
                  have hmod_ok := hchk_conf.1.1.1.1.2
                  have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
                    List.any_eq_true.mpr ⟨(l, spMod), hmem_mod, beq_self_eq_true l⟩
                  rw [hany] at hmod_ok; simp only [Bool.true_eq_false, false_or, List.all_eq_true] at hmod_ok
                  have hmod_c := hmod_ok.2 (l, spMod) hmem_mod
                  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hmod_c
                  cases hmk_e : na.node.expression <;> simp [PolyCalls.isScopedMake, hmk_e] at hmk_se
                  have hmc_f : LocalConfinement.isModClosureCallTerm na.c.context.length (conf.at l).modClosure na.node.expression = false := by
                    unfold LocalConfinement.isModClosureCallTerm; rw [hmcl_empty l]; split <;> simp
                  simp only [LocalConfinement.modCallSpecWith, hmc_f, Bool.false_eq_true, ↓reduceIte] at hmod_c
                  unfold LocalConfinement.modCallSpec at hmod_c
                  cases hsd : na.st.stepDeriv with
                  | none => rw [hsd] at hmod_c; cases hmod_c
                  | some d =>
                    rw [hsd] at hmod_c; dsimp only at hmod_c
                    split at hmod_c
                    · rename_i hd_ok
                      simp only [Bool.and_eq_true, LocalConfinement.derivChecked, beq_iff_eq,
                        Bool.or_eq_true] at hd_ok
                      cases hsel : ExpressionEffects.selectedEffect d with
                      | none => rw [hsel] at hmod_c; cases hmod_c
                      | some eff => exact selectedEffect_not_makeAt d hd_ok.1.2 hsel _ _ _ (hd_ok.1.1.1.trans hmk_e)
                    · cases hmod_c
                | false =>
                  rw [hmk_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
                  obtain ⟨_, hres_eq⟩ := hite_opt0 hce
                  cases hres_eq
            rcases framedAt_combined hfa fs hSmem with
                ⟨hmem_fr, rfl⟩ | ⟨w0, hmem_out, rfl⟩ | ⟨sp0, hmem_mod, hne, rfl⟩ |
                ⟨ci0, hci_find, hci_s⟩ | ⟨sp0, cb0, hci_none, hsp0, hcb_find, rfl⟩ |
                ⟨sp0, spMod, hci_none, hsp0, hcb_none, hmem_mod, rfl⟩
            · exact supported_maskScoped (hfr_cf hmem_fr)
            · intro T hT; exact supported_maskScoped (hout_cf w0 hmem_out na.st.stepK T hT)
            · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
              | true =>
                dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  List.all_eq_true, bne_iff_ne] at hconfDisj
                exact absurd rfl (hconfDisj.1.2 (l, sp0) hmem_mod)
              | false =>
                have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
                have hmod_m := LocalConfinement.checkNode_sound_directPublic_mod hchk_conf hcodes hsums hok₀ hle_n hwext he
                  hρ_m hkS hroles ⟨Priv, hcf_m⟩ hold_m hdir_m (LocalConfinement.modClosureAt_empty (hmcl_empty l))
                  hv_m (hinst_eq.symm ▸ hr) (hsteps_mod sp0 hmem_mod hm_b) hkn
                exact hmod_m sp0 hmem_mod hne
            · obtain ⟨hwf_c, hci_w, hpub_c, modLoc, hmod_c, hwp_c, hsp_c⟩ := hci_sp ci0 hci_find
              rw [hci_find] at hci_sp_sc
              have hsp_cm : ci0.resultSpec.Holds modLoc ρm s.h s'.h :=
                (specMentionsNone_holds_maskScoped hci_sp_sc _ _ _).mpr hsp_c
              rcases hci_s with rfl | ⟨hpo, rfl⟩
              · exact modSpec_supportedIn_of_holds hwf_c hsp_cm hmod_c hwp_c hpub_c hkS hρ_m hcf_m hold_m
              · rw [hci_w, ← hwl]
                exact outside_supportedIn_of_privOwned hpo hsp_cm hcf_m na.st.stepK
            · obtain ⟨hwf_b, hpub_b, hsp_b⟩ := hcb_sp sp0 cb0 hci_none hsp0 hcb_find
              rw [hsp0] at hcb_sp_sc; dsimp only at hcb_sp_sc; rw [hcb_find] at hcb_sp_sc
              have hcb_ns_sp : ScopedCallbacks.specMentionsNone S cb0.boundAtNode = true := by
                -- `cb0.boundAtNode` matches `sp0.pe.bounds[cb0.cbVar]?.bind (mapEffectSpec ...)` from `checkCbNode`
                rw [hsp0, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_find] at hself_ok
                unfold PolyCalls.checkCbNode at hself_ok
                cases hder : na.st.stepDeriv with
                | none => rw [hder] at hself_ok; cases hself_ok
                | some d =>
                  rw [hder] at hself_ok
                  cases hx : na.node.expression with
                  | invoke fn _ _ =>
                    cases fn with
                    | var _ =>
                      rw [hx] at hself_ok; dsimp only at hself_ok; simp only [Bool.and_eq_true] at hself_ok
                      have hrest := hself_ok.2
                      cases h1 : sp0.cbEntrySlots.find? (·.1 == cb0.cbVar) <;> rw [h1] at hrest
                      · cases hrest
                      cases h2 : sp0.pe.bounds[cb0.cbVar]? <;> rw [h2] at hrest
                      · cases hrest
                      rename_i B_e
                      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
                      have hmap : PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp0 cb0.node) B_e = some cb0.boundAtNode :=
                        hrest.1.1.1.2
                      have hcb_eq : cb0.node = l := by simpa using List.find?_some hcb_find
                      rw [hcb_eq] at hmap
                      dsimp only at hcb_sp_sc; rw [h2] at hcb_sp_sc; simp only [Option.bind_some, hmap] at hcb_sp_sc
                      exact hcb_sp_sc
                    | _ => rw [hx] at hself_ok; cases hself_ok
                  | _ => rw [hx] at hself_ok; cases hself_ok
              have hsp_bm : cb0.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρm s.h s'.h :=
                (specMentionsNone_holds_maskScoped hcb_ns_sp _ _ _).mpr hsp_b
              exact modSpec_supportedIn_of_holds hwf_b hsp_bm (fun _ _ => rfl) (worldPreds_fieldOk_of_roles_eq hok₀ hroles) hpub_b hkS hρ_m hcf_m hold_m
            · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
              | true =>
                dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  List.all_eq_true, bne_iff_ne] at hconfDisj
                exact absurd rfl (hconfDisj.1.2 (l, spMod) hmem_mod)
              | false =>
                have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
                have hnp0 : sp0.nParams ≤ inputs.length := by
                  rw [hsp0] at hsp_nparams; exact of_decide_eq_true hsp_nparams
                let hst0 : SelfPolyState (hsp0 ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp0)
                have hkept_m : ∀ x acc loc, (x, acc) ∈ sp0.keptPublicReachesAt conf l →
                    CallEffects.reachMem acc ρm s.h x loc = true → ModuleOwnership.OldPublic W₀ ε.heap loc := by
                  intro x acc loc hmem_kr hrm_m
                  have hk_sp := PolyCalls.SelfPoly.keptPublicReachesAt_sound hmem_kr
                  have hk_in := PolyCalls.isKeptPublicReach_mono_nEntry hnp0 hk_sp
                  exact interleaved_keptReach_oldPublic hok₀ hρ₀ (hpubEntry sp0 hsp0) hst0.links hst0.interleaved hk_in
                    (reachMem_maskScoped_imp hrm_m)
                have hmod_m := checkNode_sound_directPublic_mod_kept hchk_conf hcodes hsums hok₀ hle_n hwext he
                  hρ_m hkS hroles ⟨Priv, hcf_m⟩ hold_m hdir_m (LocalConfinement.modClosureAt_empty (hmcl_empty l))
                  hkept_m hv_m (hinst_eq.symm ▸ hr) (hsteps_mod spMod hmem_mod hm_b) hkn
                exact hmod_m spMod hmem_mod
          exact framedKept_holds (HeapExpressionRules.framedReadContext_holds he hρ_m hadm) hkS s.ok hρ_m hsupp
            (HeapExpressionRules.directTypeSpineQuery_sound_or_eq he s.ok hρ_m hsteps hkn)
      have hm' : m ≤ s'.h.length := Nat.le_trans hm hadm.length_le
      have hm₀' : ε.heap.length ≤ s'.h.length := Nat.le_trans hm₀ hadm.length_le
      have hroles' := roles_transfer_poly hadm hm₀ hroles
      have hwext' : ∃ hle' : s'.n ≤ k₀, WExt (trunc s'.n hle' W₀) s'.W :=
        ⟨Nat.le_trans hadm.1 hle_n, wext_compose hle_n hadm.1 hwext hadm.2⟩
      -- Helper for any normal exit `Exit.normal t pushed observed promote ∈ Exit.ofNode na.node`.
      have hEdge : ∀ (t : Target) (pushed pushedRes : Bool) (observed : Option BranchRefinement.Observation) (promote : Option Bool),
          SinglePass.Exit.normal t pushed observed promote ∈ SinglePass.Exit.ofNode na.node →
          ObservedOk observed promote v_m →
          (pushed = true → pushedRes = resScoped) →
          (match claims[t.label]? with
           | some c' => ScopedCallbacks.checkScopedEdge S (g.scopedSlots.at t.label) t pushed pushedRes c'.context.length
           | none => false) = true →
          polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx
            t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) m s' := by
        intro t pushed pushedRes observed promote hmem hobs hpr hedge_sc
        have hed := hY.exits t pushed observed promote hmem ρm s hS he hkS hm
          (refsOk_instantiate_maskScoped hr hρ)
          s' v_m hv_m ⟨⟨hF, hy, hout, hrun_or⟩, hK⟩ he' hobs
        have hpa := passPreA_of_edgeAJ hT hheads hnear hed
        obtain ⟨na_t, _, _, hcl_t, _, _, _⟩ := hacc t.label hpa.1.1.1
        have hwidth_t : (w.entry t.label).names.length ≤ (ctx t.label).length := by
          rw [← na_t.hentry, na_t.hctx]; exact na_t.width
        rw [hcl_t] at hedge_sc; dsimp only at hedge_sc; rw [← na_t.hctx] at hedge_sc
        let ρ_next := PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)
        have hsc_next : ScopedCallbacks.ScopedSlotsAt g.scopedSlots t.label ρ_next := by
          cases pushed with
          | true => exact ScopedCallbacks.scopedSlotsAt_edge_pushed (hpr rfl ▸ hedge_sc) hsc_at (fun _ => ⟨hv, hsc_v⟩)
          | false => exact ScopedCallbacks.scopedSlotsAt_edge_unpushed hedge_sc hsc_at
        have hagree : ∀ y, y < (ctx t.label).length →
            ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next y =
              PointClaims.mapEnv t.mapping (if pushed then push v_m ρm else ρm) y := by
          intro y hy
          cases pushed with
          | true => exact ScopedCallbacks.maskScoped_edge_pushed (hpr rfl ▸ hedge_sc) ρ v hy
          | false => exact ScopedCallbacks.maskScoped_edge_unpushed hedge_sc ρ hy
        have hsc_mnext : ∀ x, Scoped 0 (ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next x) := by
          intro x
          have hsc_rn : Scoped 0 (ρ_next x) := by
            unfold ρ_next PointClaims.mapEnv
            cases pushed with
            | true =>
              cases PointClaims.slot t.mapping x with
              | zero => exact hsc_v
              | succ k => exact hscoped_ρ k
            | false => exact hscoped_ρ (PointClaims.slot t.mapping x)
          unfold ScopedCallbacks.maskScoped
          split
          · exact ScopedCallbacks.maskVal_scoped hsc_rn
          · exact hsc_rn
        have hassert_eq : ∀ req, stated t.label = some req →
            HeapKnowledge.Holds req ε (PointClaims.mapEnv t.mapping (if pushed then push v_m ρm else ρm)) s'.h →
            HeapKnowledge.Holds req ε (ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next) s'.h := by
          intro req hreq hhold
          rcases hassert_sc with hdisj | ⟨hall_emp, hmk_emp⟩
          · exact ScopedCallbacks.knowledgeDisjointFrom_holds_congr (hdisj t.label req hreq)
              (fun x hx _ => hagree x hx) hhold
          · have hSl : S = [] := scopedAt_nil_of_all_empty hall_emp l
            have hSt : g.scopedSlots.at t.label = [] := scopedAt_nil_of_all_empty hall_emp t.label
            have hres_f : resScoped = false := by
              unfold ScopedCallbacks.checkScopedExpr at hce
              dsimp only at hce
              have hnot_m : ScopedCallbacks.tmMentionsAny (g.scopedSlots.at l) 0 na.node.expression = false := by
                change ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false
                rw [hSl]; exact tmMentionsAny_nil_poly 0 _
              have hisMk_f : (g.scopedMkNodes.find? (·.1 == l)).isSome = false := by
                rw [List.isEmpty_iff.mp hmk_emp]; rfl
              rw [hnot_m, hisMk_f] at hce
              simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hce
              have hite_f : ∀ {b : Bool}, (if b = true then some false else none) = some resScoped → resScoped = false := by
                intro b hb; cases b <;> cases hb; rfl
              exact hite_f hce
            have heq : ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next =
                PointClaims.mapEnv t.mapping (if pushed then push v_m ρm else ρm) := by
              simp only [hSt, maskScoped_nil, ρ_next, v_m, hres_f, Bool.false_eq_true, ↓reduceIte,
                ρm, hSl, maskScoped_nil]
            rwa [heq]
        have hpa_m := passPreA_env_congr hpa hwidth_t hagree hsc_mnext hassert_eq
        have hne_ex := mem_normalExits_of_exit_poly hmem
        have hcf' := hexits_cf t pushed hne_ex
        have hold' := hexits_old t pushed hne_ex
        have hdir' := hexits_dir t pushed hne_ex
        have hclos' := PolyCalls.checkClosureNode_sound_normal hclos_chk hclos hv hsteps t pushed hne_ex
        have hsp_next : ∀ {sp} (hsp : g.selfPoly = some sp),
            Nonempty (SelfPolyState (hsp ▸ sctx) t.label ρ_next s'.h Priv') := by
          intro sp hsp
          obtain ⟨owned', hge', hlt', hsub', halloc', hbef', hint', hsame'⟩ := hself_next hsp
          let hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
          rw [hsp] at hself_meta
          simp only [Bool.and_eq_true] at hself_meta
          have hret_el : ∀ a, (if LocalConfinement.freeSlotsNotIn na.c.context.length 0 (g.scopedSlots.at l) na.node.expression then
              LocalConfinement.callRetAliasSlot G images codes sums na.c na.node na.st.stepK na.st.stepDeriv else none) = some a →
              v = ρ a := by
            intro a ha_eq
            split at ha_eq
            · rename_i hfree
              have hfs := LocalConfinement.freeSlotsNotIn_sound (P := fun y => y ∉ S)
                (fun y _ hnm => hnm) na.node.expression 0 hfree
              have hinst_of_fs : ∀ t d, Confinement.FreeSlotsOk d (fun y => y ∉ S) t →
                  instantiate d ρm t = instantiate d ρ t := by
                intro t
                induction t using Tm.induct
                case var i =>
                  intro d hf
                  simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate]
                  split
                  · rfl
                  · rename_i hlt
                    have hnm : i - d ∉ S := hf (Nat.le_of_not_lt hlt)
                    exact ScopedCallbacks.maskScoped_not_mem (by
                      cases hc : S.contains (i - d) with
                      | false => rfl
                      | true => exact absurd (List.contains_iff_mem.mp hc) hnm)
                case letE a b iha ihb =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, iha d hf.1, ihb (d + 1) hf.2]
                case invoke f r args ihf ihr iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map, ihf d hf.1, ihr d hf.2.1]
                  congr 1; exact List.map_congr_left fun x hx => iha x hx d (hf.2.2 x hx)
                case construct f args ihf iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map, ihf d hf.1]
                  congr 1; exact List.map_congr_left fun x hx => iha x hx d (hf.2 x hx)
                case objAbsent fs oid => intro _ _; rfl
                case objView fs sp fmt len oid => intro _ _; rfl
                case objBound fs oid t r pre iht ihr ihp =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map, iht d hf.1, ihr d hf.2.1]
                  congr 2; exact List.map_congr_left fun x hx => ihp x hx d (hf.2.2 x hx)
                case objGraph fs oid ar E K st caps k rest comp _ ihc =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map]
                  congr 2; exact List.map_congr_left fun x hx => ihc x hx d (hf x hx)
                case alloc ns args iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map]
                  congr 1; exact List.map_congr_left fun x hx => iha x hx d (hf x hx)
                case makeView sp fmt len ns args _ =>
                  intro d hf; simp [Confinement.FreeSlotsOk] at hf
                case makeBound t r pre ns args iht ihr ihp iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map, iht d hf.1, ihr d hf.2.1]
                  congr 1
                  · congr 1; exact List.map_congr_left fun x hx => ihp x hx d (hf.2.2.1 x hx)
                  · exact List.map_congr_left fun x hx => iha x hx d (hf.2.2.2 x hx)
                case makeGraph ar E K st caps k rest comp ns args _ ihc iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf
                  simp only [instantiate, instantiateArgs_eq_map]
                  congr 1
                  · congr 1; exact List.map_congr_left fun x hx => ihc x hx d (hf.1 x hx)
                  · exact List.map_congr_left fun x hx => iha x hx d (hf.2 x hx)
                case read k a iha => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf]
                case index a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case write k a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case test k a iha => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf]
                case ite c a b ihc iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, ihc d hf.1, iha d hf.2.1, ihb d hf.2.2]
                case arith op a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case arrLit args iha =>
                  intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, instantiateArgs_eq_map]
                  congr 1; exact List.map_congr_left fun x hx => iha x hx d (hf x hx)
                case elemAt a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case setElem a b c iha ihb ihc => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2.1, ihc d hf.2.2]
                case truncSpine a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case lenOf a iha => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf]
                case spread a iha => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf]
                case throw a iha => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf]
                case merge dr a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case makeKey a b iha ihb => intro d hf; simp only [Confinement.FreeSlotsOk] at hf; simp only [instantiate, iha d hf.1, ihb d hf.2]
                case nul => intro _ _; rfl
                case undef => intro _ _; rfl
                case tru => intro _ _; rfl
                case fls => intro _ _; rfl
                case num _ => intro _ _; rfl
                case str _ => intro _ _; rfl
                case bigint _ => intro _ _; rfl
                case sym _ => intro _ _; rfl
                case arr _ => intro d hf; simp [Confinement.FreeSlotsOk] at hf
                case viewSpine _ _ _ => intro d hf; simp [Confinement.FreeSlotsOk] at hf
                case goto _ _ _ _ _ _ _ _ _ => intro d hf; simp [Confinement.FreeSlotsOk] at hf
                case frame _ _ _ _ _ _ _ _ _ _ _ _ => intro d hf; simp [Confinement.FreeSlotsOk] at hf
              have hinst_eq := hinst_of_fs na.node.expression 0 hfs
              have hv_eq := LocalConfinement.callRetAliasSlot_sound ha_eq hcodes hsums he hkS
                hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hkn
              have hnot_in_S : S.contains a = false := hretAlias_not_in_S ha_eq fun fn r args hex => by
                rw [hex] at hfs
                simp only [Confinement.FreeSlotsOk] at hfs
                refine ⟨fun s hr_eq => ?_, fun s hs_mem => ?_⟩
                · rw [hr_eq] at hfs
                  have hnm : s ∉ S := by simpa [Confinement.FreeSlotsOk] using hfs.2.1
                  cases hc : S.contains s with
                  | false => rfl
                  | true => exact absurd (List.contains_iff_mem.mp hc) hnm
                · have hnm : s ∉ S := by simpa [Confinement.FreeSlotsOk] using hfs.2.2 (.var s) hs_mem
                  cases hc : S.contains s with
                  | false => rfl
                  | true => exact absurd (List.contains_iff_mem.mp hc) hnm
              have hρm_a : ρm a = ρ a := ScopedCallbacks.maskScoped_not_mem hnot_in_S
              rw [hv_eq, hρm_a]
            · cases ha_eq
          have hln' := PolyCalls.checkEntryLinksNode_sound_normal hself_meta.1 hst_prev.links hρ_val_lt hsteps hv hret_el
            hsub' (fun i hi loc hfl => hst_prev.privSub loc (hcf.2.2.1 i hi loc hfl))
            (fun hinsp hsc_e _ loc hge hlt => halloc' loc hge hlt (by simp [hinsp, hsc_e]))
            t pushed hne_ex
          exact ⟨{
            owned := owned'
            links := hln'
            ownedGe := hge'
            ownedLt := hlt'
            privSub := fun loc hp' => by
              rcases hPriv'_sub loc hp' with hp0 | ⟨hflag, hge1, hlt2⟩
              · exact hsub' loc (hst_prev.privSub loc hp0)
              · simp only [hsp, Option.isNone_some, Bool.false_and, Bool.or_false] at hflag
                exact halloc' loc hge1 hlt2 hflag
            beforeCb := hbef' t pushed hne_ex
            interleaved := hint'
            boundsSame := hsame'
          }⟩
        exact ⟨⟨hpa_m, hm'⟩, hsc_next, hwext', hm₀', hroles', hold', hdir', hclos', Priv', hcf', hsp_next⟩
      -- Dispatch on `na.node.continuation`.
      cases hck : na.node.continuation with
      | ret =>
        have hres_f : resScoped = false := by
          simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true, Bool.not_eq_true'] at hcont_sc
          exact hcont_sc.1
        have hvm_eq : v_m = v := by simp [v_m, hres_f]
        refine ⟨hY.ret hck ρm s' v hv (hvm_eq ▸ hF) (hvm_eq ▸ hK) (hvm_eq ▸ he') (hvm_eq ▸ hy), fun {sp} hsp => ?_⟩
        obtain ⟨owned', _, _, _, _, _, hint', _⟩ := hself_next hsp
        exact ⟨owned', hint'⟩
      | bind t =>
        simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true] at hcont_sc
        exact hEdge t true resScoped none none (by simp [SinglePass.Exit.ofNode, hck]) trivial (fun _ => rfl) hcont_sc.1
      | effect t =>
        simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true] at hcont_sc
        exact hEdge t false false none none (by simp [SinglePass.Exit.ofNode, hck]) trivial (fun h => by cases h) hcont_sc.1
      | branch y n =>
        simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true, Bool.not_eq_true'] at hcont_sc
        have hres_f : resScoped = false := hcont_sc.1.1.1
        have hvm_eq : v_m = v := by simp [v_m, hres_f]
        have hsh : ShapeOk v (.branch y n) := by
          have := nodeShape_of na.hshape hT_vm; rw [hvm_eq, hck] at this; exact this
        rcases hsh with rfl | rfl
        · left; exact ⟨rfl, hEdge y false false none (some true) (by simp [SinglePass.Exit.ofNode, hck])
            (by simp [ObservedOk, hvm_eq, tagHolds]) (fun h => by cases h) hcont_sc.1.1.2⟩
        · right; exact ⟨rfl, hEdge n false false none (some false) (by simp [SinglePass.Exit.ofNode, hck])
            (by simp [ObservedOk, hvm_eq, tagHolds]) (fun h => by cases h) hcont_sc.1.2⟩
      | branchBind y n =>
        simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true, Bool.not_eq_true'] at hcont_sc
        have hres_f : resScoped = false := hcont_sc.1.1.1
        have hvm_eq : v_m = v := by simp [v_m, hres_f]
        have hsh : ShapeOk v (.branchBind y n) := by
          have := nodeShape_of na.hshape hT_vm; rw [hvm_eq, hck] at this; exact this
        rcases hsh with rfl | rfl
        · left; exact ⟨rfl, hEdge y true false (some (.boolean true)) none (by simp [SinglePass.Exit.ofNode, hck])
            (by simp [ObservedOk, BranchRefinement.Observation.holds, hvm_eq]) (fun _ => hres_f.symm) hcont_sc.1.1.2⟩
        · right; exact ⟨rfl, hEdge n true false (some (.boolean false)) none (by simp [SinglePass.Exit.ofNode, hck])
            (by simp [ObservedOk, BranchRefinement.Observation.holds, hvm_eq]) (fun _ => hres_f.symm) hcont_sc.1.2⟩
      | tagBind tg y n =>
        simp only [ScopedCallbacks.checkScopedCont, hck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcont_sc
        have htag_eq : tagHoldsIn s'.h tg v_m = tagHoldsIn s'.h tg v := by
          cases hres_b : resScoped with
          | false => simp [v_m, hres_b]
          | true =>
            have hts := hcont_sc.1.1.1.resolve_left (by simp [hres_b])
            simpa [v_m, hres_b] using ScopedCallbacks.maskVal_tagHoldsIn hts
        by_cases ht : tagHoldsIn s'.h tg v = true
        · left
          refine ⟨ht, hEdge y true resScoped (some (.tag tg true)) none (by simp [SinglePass.Exit.ofNode, hck]) ?_ (fun _ => rfl) hcont_sc.1.1.2⟩
          simpa [ObservedOk, BranchRefinement.Observation.holds] using tagHolds_of_heap (htag_eq.trans ht)
        · have htf : tagHoldsIn s'.h tg v = false := Bool.eq_false_iff.mpr ht
          right
          refine ⟨htf, hEdge n true resScoped (some (.tag tg false)) none (by simp [SinglePass.Exit.ofNode, hck]) ?_ (fun _ => rfl) hcont_sc.1.2⟩
          simpa [ObservedOk, BranchRefinement.Observation.holds] using tagHolds_of_heap (htag_eq.trans htf)
    · -- raise
      intro s' e hact hsc_e ⟨U_e, hU_e, hΞ_ab⟩ _
      have hadm : Admissible s s' := hact.1
      have hFe := hstep_throw s' hadm
      have he' := envOk_admissible hadm he
      have hΞ : excOf G s'.n s'.W e := by
        have := (builtinExc_adm G _).down_le (s'.n + 1) s'.n (Nat.le_succ _) U_e e hΞ_ab
        rwa [hU_e] at this
      cases hh : na.node.handler with
      | none => exact ⟨hΞ, trivial⟩
      | some t =>
        have hed := hY.handler t hh ρm s' e hFe he' hsc_e hΞ
        have hpa := passPreA_of_edgeAJ hT hheads hnear hed
        obtain ⟨na_t, _, _, hcl_t, _, _, _⟩ := hacc t.label hpa.1.1.1
        have hwidth_t : (w.entry t.label).names.length ≤ (ctx t.label).length := by
          rw [← na_t.hentry, na_t.hctx]; exact na_t.width
        have hedge_h : ScopedCallbacks.checkScopedEdge S (g.scopedSlots.at t.label) t true false (ctx t.label).length = true := by
          have h1 : (match claims[t.label]? with
              | some c' => ScopedCallbacks.checkScopedEdge S (g.scopedSlots.at t.label) t true false c'.context.length
              | none => false) = true := by
            unfold ScopedCallbacks.checkScopedCont at hcont_sc
            dsimp only at hcont_sc
            rw [hh] at hcont_sc
            cases hck_h : na.node.continuation <;> rw [hck_h] at hcont_sc <;>
              simp only [Bool.and_eq_true] at hcont_sc <;> exact hcont_sc.2
          rw [hcl_t] at h1; dsimp only at h1; rwa [← na_t.hctx] at h1
        let ρ_next := PointClaims.mapEnv t.mapping (push e ρ)
        have hsc_next : ScopedCallbacks.ScopedSlotsAt g.scopedSlots t.label ρ_next :=
          ScopedCallbacks.scopedSlotsAt_edge_pushed hedge_h hsc_at (fun hf => by cases hf)
        have hagree : ∀ y, y < (ctx t.label).length →
            ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next y =
              PointClaims.mapEnv t.mapping (push e ρm) y := by
          intro y hy
          simpa using ScopedCallbacks.maskScoped_edge_pushed hedge_h ρ e hy
        have hsc_mnext : ∀ x, Scoped 0 (ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next x) := by
          intro x
          have hsc_rn : Scoped 0 (ρ_next x) := by
            unfold ρ_next PointClaims.mapEnv
            cases PointClaims.slot t.mapping x with
            | zero => exact hsc_e
            | succ k => exact hscoped_ρ k
          unfold ScopedCallbacks.maskScoped
          split
          · exact ScopedCallbacks.maskVal_scoped hsc_rn
          · exact hsc_rn
        have hassert_eq : ∀ req, stated t.label = some req →
            HeapKnowledge.Holds req ε (PointClaims.mapEnv t.mapping (push e ρm)) s'.h →
            HeapKnowledge.Holds req ε (ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next) s'.h := by
          intro req hreq hhold
          rcases hassert_sc with hdisj | ⟨hall_emp, _⟩
          · exact ScopedCallbacks.knowledgeDisjointFrom_holds_congr (hdisj t.label req hreq)
              (fun x hx _ => hagree x hx) hhold
          · have hSl : S = [] := scopedAt_nil_of_all_empty hall_emp l
            have hSt : g.scopedSlots.at t.label = [] := scopedAt_nil_of_all_empty hall_emp t.label
            have heq : ScopedCallbacks.maskScoped (g.scopedSlots.at t.label) ρ_next =
                PointClaims.mapEnv t.mapping (push e ρm) := by
              simp only [hSt, maskScoped_nil, ρ_next, ρm, hSl, maskScoped_nil]
            rwa [heq]
        have hpa_m := passPreA_env_congr hpa hwidth_t hagree hsc_mnext hassert_eq
        have hcf' := LocalConfinement.checkNode_sound_handler_with hchk_conf hh (m₀ := ε.heap.length) (h := s'.h) (ρ := ρ_next)
        have hold' := LocalConfinement.checkNode_sound_oldPublic_handler hchk_conf hh (W₀ := W₀) (h₀ := ε.heap) (h := s'.h) (ρ := ρ_next)
        have hdir' := LocalConfinement.checkNode_sound_directPublic_handler hchk_conf hh (W₀ := W₀) (h₀ := ε.heap) (ρ := ρ_next)
        have hclos' := PolyCalls.checkClosureNode_sound_handler hclos_chk hh (ρ' := ρ_next)
        exact ⟨⟨hpa_m, Nat.le_trans hm hadm.length_le⟩, hsc_next,
          ⟨Nat.le_trans hadm.1 hle_n, wext_compose hle_n hadm.1 hwext hadm.2⟩,
          Nat.le_trans hm₀ hadm.length_le,
          roles_transfer_poly hadm hm₀ hroles, hold', hdir', hclos', fun _ => False, hcf',
          fun {sp} hsp => by
            rw [hsp] at hself_meta
            simp only [Bool.and_eq_true, PolyCalls.checkBeforeCbNode, hh] at hself_meta
            cases hself_meta.2.2⟩
  -- Helper for `hextra_spec` when `g.callInsts.find? (·.node == l) = some ci` and `checkCallInst_sound` ran.
  have hcallInst_extra : ∀ (ci : PolyCalls.CallInst) (hci_f : g.callInsts.find? (·.node == l) = some ci)
      (hkS : HeapKnowledge.Holds na.st.stepK ε ρm s.h),
      let hci_eq : ci.node = l := by simpa using List.find?_some hci_f
      ci.resultSpec.wf = true ∧ ci.width = na.c.context.length ∧ ci.pubSlots.all (conf.at l).publicSlots.contains = true ∧
      ((Purity.inspectTerm na.node.expression && checkScope na.c.context.length na.node.expression) ||
        LocalConfinement.isConfArrElemWrite na.c.context.length (conf.at l) na.node.expression ||
        LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l)) = false ∧
      SafePostExcV (excOf G) (meaning G na.c.type)
        (fun k' U' h' u =>
          ci.resultSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h' ∧
          (∀ {sp} (hsp : g.selfPoly = some sp),
            ∃ owned',
              (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
              (∀ loc, owned' loc → loc < h'.length) ∧
              (∀ loc, (Classical.choice (hspSt_ne hsp)).owned loc → owned' loc) ∧
              (sp.isBeforeCb l = true ∧
                (ci.insts.all fun | .forwardVar .. | .joinInline .. => false | _ => true) = true →
                sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
                ∀ loc, ε.heap.length ≤ loc → loc < h'.length → owned' loc) ∧
              CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                owned' h' ∧
              ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h') ∧
          (0 < s.n - 1 → 0 < k' → WorldAdm U' → HeapOk k' U' h' →
            ∀ (drv' : ProgramCertificates.Evidence ι) (eff' : CallEffects.Effect),
              na.st.stepDeriv = some drv' → ExpressionEffects.selectedEffect drv' = some eff' →
              HeapKnowledge.IndexHolds ε (PromiseCalls.ensuresAtoms eff' na.node.expression)
                (push u (ScopedCallbacks.maskScoped (g.scopedSlots.at l) ρ)) h'))
        (fun _ _ _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
    intro ci hci_f hkS
    have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
    subst hci_eq
    rw [hci_f] at hinst_ok
    exact checkCallInst_sound sctx hci_f hinst_ok hchk_sc0
      hcodes hpolyCodes hsums hwl hok₀ hρ₀ he hkS hsc_at hρ hr hle_n hwext hm₀ hroles hcf hold hpubEntry hclos
      (fun hsp => Classical.choice (hspSt_ne hsp))
  -- Now dispatch on `stepChecked_poly_split` and `checkScopedExpr`!
  rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
      hord | ⟨_, hkS, ⟨drv, eff_p, hdrv, hsel_p, hpe_p, hO_poly, hpush_poly, hthrow_poly, hord_holds⟩⟩ |
      ⟨_, hkS, hmk_step, _, hO_mk, hder_mk, heff_mk, _, hpush_mk, hthrow_mk⟩
  · -- Branch 1: `StepChecked ... false` (ordinary step)
    cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
    | false =>
      have hres_f : resScoped = false := by
        unfold ScopedCallbacks.checkScopedExpr at hce
        dsimp only at hce; dsimp only [S] at hm_b; rw [hm_b] at hce
        simp only [Bool.not_false, ↓reduceIte] at hce
        cases hmk_b : (g.scopedMkNodes.find? (·.1 == l)).isSome with
        | true =>
          rw [hmk_b] at hce; simp only [↓reduceIte] at hce
          cases hmk_se : (na.st.stepEffect.isNone && PolyCalls.isScopedMake G na.c na.node) with
          | false => rw [hmk_se] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce; cases hce
          | true =>
            simp only [Bool.and_eq_true] at hmk_se
            exfalso
            rcases hord with ⟨_, hcp, _⟩ | ⟨_, effect, _, hacc_o, _⟩
            · cases hx : na.node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk_se
              simp [copiedOf, hx] at hcp
            · rcases hacc_o with h1 | ⟨_, _, _, h1⟩
              · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                · rw [hef] at hmk_se; simp at hmk_se
                · cases hf
                · rw [hef] at hmk_se; simp at hmk_se
              · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                · rw [hef] at hmk_se; simp at hmk_se
                · cases hf
                · rw [hef] at hmk_se; simp at hmk_se
        | false =>
          rw [hmk_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
          have hite_f : ∀ {b : Bool}, (if b = true then some false else none) = some resScoped → resScoped = false := by
            intro b hb; cases b <;> cases hb; rfl
          exact hite_f hce
      subst hres_f
      have hinst_eq : instantiate 0 ρm na.node.expression = instantiate 0 ρ na.node.expression :=
        instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
      obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
      have hjY := hY.judged ρm s _ _ hS he hkS (hparts.1 (hinst_eq.symm ▸ hr) hρ_m)
      cases hci_f : g.callInsts.find? (·.node == l) with
      | some ci =>
        have hsafe_p : SafePostExc (excOf G)
            (fun k U v => meaning G na.c.type k U v ∧ PromiseCalls.YieldsOk G ys ρm k U v ∧
              (false = true → isVal v = true ∧ Scoped 0 v))
            (fun h' v => Footprints.Closed.top.Holds s.h h' ∧
              (cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρm) h'))
            (fun h' => Footprints.Closed.top.Holds s.h h')
            s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
          rw [← hinst_eq]
          have hgrow := SafePostExc.grow (Nat.le_refl _) hjY
          exact SafePostExc.consequence_below' (fun _ _ _ _ h => h)
            (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1, h2, fun hf => by cases hf⟩)
            (fun h' v ⟨⟨hcn, hout⟩, hlen_m⟩ => ⟨Footprints.Closed.holds_top.mpr hlen_m, hcn, hout⟩)
            (fun h' ⟨_, hlen_m⟩ => Footprints.Closed.holds_top.mpr hlen_m) hgrow
        obtain ⟨hwf_c, hci_w, hpub_c, hnot_fl, hsafe_c⟩ := hcallInst_extra ci hci_f hkS
        refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_p)
          (fun s' v k hadm hv hkn hsteps ⟨hcn, hout⟩ => by
            have hact_cn : Action cn.fp ρm s s' := ⟨hadm, Footprints.Closed.post_iff.mpr (Footprints.Closed.holds_iff.mp hcn)⟩
            have hF := hparts.2.1 k s'.h v s' (hinst_eq.symm ▸ hsteps) hv hact_cn rfl hout
            exact ⟨hF, hout, .inl ⟨k, hkn, hinst_eq.symm ▸ hsteps⟩⟩)
          (fun s' hadm => stateHolds_throw hS na.wf hadm)
          (fun s' v k hv hsteps hkn sp_ex hex => by
            obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
            simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
            exact ⟨CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩)
          (fun s' v k hv hsteps hkn _ _ => by
            obtain ⟨_, _, hres_h, hsp_fin, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
            refine ⟨fun ci' hci' => ?_, fun _ _ hc _ _ => ?_, fun {sp} hsp => ?_⟩
            · rw [hci_f] at hci'; cases hci'
              exact ⟨hwf_c, hci_w, hpub_c, CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, CallEffects.WorldPreds.fieldOk_ofWorld s.W, hres_h⟩
            · rw [hci_f] at hc; cases hc
            · obtain ⟨owned', hge', hlt', hsub', hbef', hint', hsame'⟩ := hsp_fin hsp
              refine ⟨owned', hge', hlt', hsub', fun _ _ _ hfl => ?_,
                fun t p hmem hnext hd_sp hm_sp => ?_, hint', hsame'⟩
              · rw [hnot_fl] at hfl; cases hfl
              · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                obtain ⟨hbef_l, _, hci_all⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                have hci_ok := List.all_eq_true.mp hci_all ci (List.mem_of_find?_eq_some hci_f)
                have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
                rw [hci_eq] at hci_ok; simp only [bne_self_eq_false, Bool.false_or] at hci_ok
                have hci_ok' : (ci.insts.all fun | .forwardVar .. | .joinInline .. => false | _ => true) = true :=
                  List.all_eq_true.mpr fun x hx => by have := List.all_eq_true.mp hci_ok x hx; cases x <;> simp at this ⊢
                exact hbef' ⟨hbef_l, hci_ok'⟩ hd_sp hm_sp)
          (fun _ _ _ _ _ _ _ hex => by simp only [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex; cases hex)
      | none =>
        let na_ord : NodeChecked G images codes pc P w startNames ctx l false (conf.at l).ownedArr :=
          { node := na.node, hP := na.hP, c := na.c, hctx := na.hctx, entry := na.entry,
            ms := na.ms, fresh := na.fresh, answers := na.answers, st := na.st, ans := na.ans,
            hstep := hord, wf := na.wf, below := na.below, width := na.width, sums := na.sums,
            hentry := na.hentry, hshape := na.hshape, ys := na.ys }
        obtain ⟨Extra, hjY_ex, hpf_ex⟩ := stepExtra_plainFresh (na := na_ord)
          hS he hkS hcodes hsums_pf hY.yieldsEmpty hjY (hinst_eq.symm ▸ hr)
        have hsafe_p : SafePostExc (excOf G)
            (fun k U v => (meaning G na.c.type k U v ∧ PromiseCalls.YieldsOk G ys ρm k U v ∧
              (false = true → isVal v = true ∧ Scoped 0 v)) ∧ Extra k U v)
            (fun h' v => Footprints.Closed.top.Holds s.h h' ∧
              (cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρm) h'))
            (fun h' => Footprints.Closed.top.Holds s.h h')
            s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
          rw [← hinst_eq]
          have hgrow := SafePostExc.grow (Nat.le_refl _) hjY_ex
          exact SafePostExc.consequence_below' (fun _ _ _ _ h => h)
            (fun _ _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, fun hf => by cases hf⟩, h3⟩)
            (fun h' v ⟨⟨hcn, hout⟩, hlen_m⟩ => ⟨Footprints.Closed.holds_top.mpr hlen_m, hcn, hout⟩)
            (fun h' ⟨_, hlen_m⟩ => Footprints.Closed.holds_top.mpr hlen_m) hgrow
        refine hfinish_real_ex hkS hsafe_p
          (fun s' v k hadm hv hkn hsteps ⟨hcn, hout⟩ => by
            have hact_cn : Action cn.fp ρm s s' := ⟨hadm, Footprints.Closed.post_iff.mpr (Footprints.Closed.holds_iff.mp hcn)⟩
            have hF := hparts.2.1 k s'.h v s' (hinst_eq.symm ▸ hsteps) hv hact_cn rfl hout
            exact ⟨hF, hout, .inl ⟨k, hkn, hinst_eq.symm ▸ hsteps⟩⟩)
          (fun s' hadm => stateHolds_throw hS na.wf hadm)
          (fun _ _ _ _ _ _ _ hex => by simp only [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex; cases hex)
          (fun s' v k hv hsteps hkn harrKeep hconfCallKeep => by
            refine ⟨fun _ hci' => ?_, fun sp cb _ hsp hcb_f => ?_, fun {sp} hsp => ?_⟩
            · rw [hci_f] at hci'; cases hci'
            · have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
              subst hcb_eq
              rw [hsp, hci_f] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
              rw [hsp] at hpre_ok
              have hcb_ns : ∀ fnSlot recv argTms, na.node.expression = .invoke (.var fnSlot) recv argTms →
                  ScopedCallbacks.tmMentionsAny S 0 recv = false ∧ ScopedCallbacks.tmMentionsAnyList S 0 argTms = false := by
                intro fnSlot recv argTms hexpr; rw [hexpr] at hm_b
                simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hm_b; exact ⟨hm_b.1.2, hm_b.2⟩
              obtain ⟨hwf_b, hpub_b, _, hsafe_cb⟩ := checkCbNode_sound hself_ok hcb_f hpre_ok hcb_ns
                hcodes hsums he hkS hρ hr hle_n hwext hm₀ hroles hcf hold (Classical.choice (hspSt_ne hsp))
              obtain ⟨_, _, hbh, _, _⟩ := safePostExcV_run_post hsafe_cb hsteps hkn hv
              exact ⟨hwf_b, hpub_b, hbh⟩
            · rw [hsp, hci_f] at hself_ok; dsimp only at hself_ok
              let hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
              cases hcb : sp.cbNodes.find? (·.node == l) with
              | some cb =>
                rw [hcb] at hself_ok
                have hcb_eq : cb.node = l := by simpa using List.find?_some hcb
                subst hcb_eq
                rw [hsp] at hpre_ok
                have hcb_ns : ∀ fnSlot recv argTms, na.node.expression = .invoke (.var fnSlot) recv argTms →
                    ScopedCallbacks.tmMentionsAny S 0 recv = false ∧ ScopedCallbacks.tmMentionsAnyList S 0 argTms = false := by
                  intro fnSlot recv argTms hexpr; rw [hexpr] at hm_b
                  simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hm_b; exact ⟨hm_b.1.2, hm_b.2⟩
                obtain ⟨_, _, hnot_fl, hsafe_cb⟩ := checkCbNode_sound hself_ok hcb hpre_ok hcb_ns
                  hcodes hsums he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hst_prev
                obtain ⟨_, _, _, hint', hsame'⟩ := safePostExcV_run_post hsafe_cb hsteps hkn hv
                refine ⟨hst_prev.owned, hst_prev.ownedGe,
                  fun loc ho => Nat.lt_of_lt_of_le (hst_prev.ownedLt loc ho) (steps_length_le_poly hsteps),
                  fun _ h => h,
                  fun _ _ _ hfl => ?_,
                  fun t p hmem hnext _ _ => ?_, hint', hsame'⟩
                · rw [hnot_fl] at hfl; cases hfl
                · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                  obtain ⟨_, hcb_all, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                  have hcontra := List.all_eq_true.mp hcb_all cb (List.mem_of_find?_eq_some hcb)
                  simp at hcontra
              | none =>
                rw [hcb] at hself_ok
                obtain ⟨owned', hmono', hge', hlt', halloc', hdef', hint', hsame'⟩ :=
                  checkOwnStep_sound hself_ok hcodes hsums hwl hok₀ hρ₀ he hkS hsc_at (.inl hm_b) hρ hr
                    hle_n hwext hm₀ hroles hcf hold (hpubEntry sp hsp) hst_prev harrKeep hconfCallKeep
                    hv hsteps hkn
                refine ⟨owned', hge', hlt', hmono',
                  halloc', fun t p hmem hnext hd_sp hm_sp loc hge0 hlt2 => ?_, hint', hsame'⟩
                rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                obtain ⟨hbef_l, _, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                by_cases hlt1 : loc < s.h.length
                · exact hmono' loc (hst_prev.beforeCb hbef_l hd_sp hm_sp loc hge0 hlt1)
                · exact hdef' hd_sp hm_sp loc (Nat.le_of_not_lt hlt1) hlt2)
          (fun s' v hadm hv hst hU _ _ => hpf_ex s' v hadm hv (hinst_eq ▸ hst) hU)
    | true =>
      -- `tmMentionsAny S 0 na.node.expression = true` under `StepChecked ... false`:
      -- must be `.var x`, `.test tag (.var x)`, or a `CbCallNode`!
      have hite_opt : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
          (if b = true then x else none) = some y → b = true ∧ x = some y := by
        intro α b x y hb
        cases b with
        | false => simp at hb
        | true => exact ⟨rfl, by simpa using hb⟩
      unfold ScopedCallbacks.checkScopedExpr at hce
      dsimp only at hce; dsimp only [S] at hm_b; rw [hm_b] at hce
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
      cases hexpr : na.node.expression with
      | var x =>
        rw [hexpr] at hce
        obtain ⟨hxS, hres_eq⟩ := hite_opt hce
        cases hres_eq
        -- `resScoped = true`, `x ∈ S`, `instantiate 0 ρ (.var x) = ρ x` is already a value!
        have hx_mem : x ∈ S := List.contains_iff_mem.mp hxS
        obtain ⟨hx_val, hx_sc⟩ := hsc_at x hx_mem
        have hinst_r : instantiate 0 ρ na.node.expression = ρ x := by simp [hexpr, instantiate]
        have hinst_m : instantiate 0 ρm na.node.expression = ScopedCallbacks.maskVal (ρ x) := by
          simp only [hexpr, instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, ρm, ScopedCallbacks.maskScoped, S, hxS]
        obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums (fun y hy => (hcf_m.2.2.2.1 y hy).2.2)
        have href_m : RefsOk s.W (instantiate 0 ρm na.node.expression) := by
          rw [hinst_m]; exact ScopedCallbacks.maskVal_refsOk (hρ x)
        have hjY := hY.judged ρm s _ _ hS he hkS (hparts.1 href_m hρ_m)
        have hvm_val : isVal (ScopedCallbacks.maskVal (ρ x)) = true := ScopedCallbacks.maskVal_isVal hx_val
        have ⟨hTy_m, hPost_m⟩ : (meaning G na.c.type s.n s.W (ScopedCallbacks.maskVal (ρ x)) ∧
            PromiseCalls.YieldsOk G ys ρm s.n s.W (ScopedCallbacks.maskVal (ρ x))) ∧
            (cn.Holds s.h s.h ∧ HeapKnowledge.Holds na.st.stepOut ε (push (ScopedCallbacks.maskVal (ρ x)) ρm) s.h) := by
          rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
          cases sn with
          | zero => omega
          | succ n' =>
            have h0 := SafePostExc.post hjY
            rw [hinst_m] at h0
            exact ⟨safe_value_mem hvm_val (SafePostW.erase h0),
              GraphCode.returnsPost_of_safePost h0 0 sh _ (Nat.zero_lt_succ n') .refl hvm_val⟩
        have hsafe_var : SafePostExc (excOf G)
            (fun k U v => meaning G na.c.type k U (ScopedCallbacks.maskVal v) ∧
              PromiseCalls.YieldsOk G ys ρm k U (ScopedCallbacks.maskVal v) ∧
              (true = true → isVal v = true ∧ Scoped 0 v))
            (fun h' v => Footprints.Closed.top.Holds s.h h' ∧ h' = s.h ∧ v = ρ x)
            (fun h' => Footprints.Closed.top.Holds s.h h')
            s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
          rw [hinst_r]
          rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
          cases sn with
          | zero => exact hρ x
          | succ n' =>
            exact ⟨hρ x, .inl (.inl ⟨hx_val, ⟨hTy_m.1, hTy_m.2, fun _ => ⟨hx_val, hx_sc⟩⟩,
              Footprints.Closed.holds_top.mpr (Nat.le_refl _), rfl, rfl⟩)⟩
        have hci_none : g.callInsts.find? (·.node == l) = none := by
          cases hcf1 : g.callInsts.find? (·.node == l) with
          | none => rfl
          | some ci =>
            rw [hcf1, hexpr] at hci_sc_ok; cases hci_sc_ok
        rw [← hexpr]
        refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_var)
          (fun s' v k hadm hv hkn hsteps ⟨hsh, hv_eq⟩ => by
            subst hv_eq
            have hsteps_m : Steps 0 s.h (instantiate 0 ρm na.node.expression) s'.h (ScopedCallbacks.maskVal (ρ x)) := by
              rw [hinst_m, hsh]; exact .refl
            have hact_cn : Action cn.fp ρm s s' := ⟨hadm, Footprints.Closed.post_iff.mpr (Footprints.Closed.holds_iff.mp (hsh ▸ hPost_m.1))⟩
            have hF0 := hparts.2.1 0 s'.h (ScopedCallbacks.maskVal (ρ x)) s' hsteps_m hvm_val hact_cn rfl
              (hsh ▸ hPost_m.2)
            exact ⟨hF0, hsh ▸ hPost_m.2, .inl ⟨0, s.pos, hsteps_m⟩⟩)
          (fun s' hadm => stateHolds_throw hS na.wf hadm)
          (fun _ _ _ _ _ _ _ hex => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at hex)
          (fun s' v k hv hsteps hkn _ _ => by
            have hsh_eq : s'.h = s.h := by
              generalize hh_e : s'.h = h1 at hsteps
              rw [hinst_r] at hsteps
              cases hsteps with
              | refl => rfl
              | next hst _ => exact absurd hst (value_no_step hx_val)
            refine ⟨(fun _ hci' => by rw [hci_none] at hci'; cases hci'),
              (fun sp cb _ hsp hcb_f => by
                rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
                unfold PolyCalls.checkCbNode at hself_ok
                cases na.st.stepDeriv <;> simp [hexpr] at hself_ok),
              (fun {sp} hsp => by
                let hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
                rw [hsh_eq]
                exact ⟨hst_prev.owned, hst_prev.ownedGe, hst_prev.ownedLt, fun _ h => h,
                  fun _ h1 h2 _ => by omega,
                  (fun t p hmem hnext hd_sp hm_sp loc hge0 hlt1 => by
                    rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                    obtain ⟨hbef_l, _, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                    exact hst_prev.beforeCb hbef_l hd_sp hm_sp loc hge0 hlt1),
                  hst_prev.interleaved, hst_prev.boundsSame⟩)⟩)
          (fun _ _ _ _ _ _ _ _ => stepPlainFresh_of_non_alloc_non_call (by simp [hexpr, ProgramTyping.isPlainOwnAlloc]) (by simp [hexpr]))
      | test tag arg =>
        rw [hexpr] at hce
        cases arg with
        | var x =>
          obtain ⟨hxt, hres_eq⟩ := hite_opt hce
          cases hres_eq
          simp only [Bool.and_eq_true] at hxt
          obtain ⟨hxS, htag_safe⟩ := hxt
          have hx_mem : x ∈ S := List.contains_iff_mem.mp hxS
          obtain ⟨hx_val, _⟩ := hsc_at x hx_mem
          have hinst_r : instantiate 0 ρ na.node.expression = .test tag (ρ x) := by simp [hexpr, instantiate]
          have hinst_m : instantiate 0 ρm na.node.expression = .test tag (ScopedCallbacks.maskVal (ρ x)) := by
            simp only [hexpr, instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, ρm, ScopedCallbacks.maskScoped, S, hxS]
          have htag_eq : tagHoldsIn s.h tag (ScopedCallbacks.maskVal (ρ x)) = tagHoldsIn s.h tag (ρ x) :=
            ScopedCallbacks.maskVal_tagHoldsIn htag_safe
          let resBool : Val := if tagHoldsIn s.h tag (ρ x) then .tru else .fls
          have hres_val : isVal resBool = true := by simp [resBool]; split <;> rfl
          obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
          have href_m : RefsOk s.W (instantiate 0 ρm na.node.expression) := by
            rw [hinst_m]; intro r hr0; simp [refs] at hr0
            exact ScopedCallbacks.maskVal_refsOk (hρ x) r hr0
          have hjY := hY.judged ρm s _ _ hS he hkS (hparts.1 href_m hρ_m)
          have hvm_val : isVal (ScopedCallbacks.maskVal (ρ x)) = true := ScopedCallbacks.maskVal_isVal hx_val
          have hstep_r : Step s.h (.test tag (ρ x)) s.h resBool := Step.testV hx_val
          have hstep_m : Step s.h (.test tag (ScopedCallbacks.maskVal (ρ x))) s.h resBool := by
            simpa [resBool, htag_eq] using Step.testV (h := s.h) (k := tag) hvm_val
          have hsafe_test : SafePostExc (excOf G)
              (fun k U v => meaning G na.c.type k U v ∧ PromiseCalls.YieldsOk G ys ρm k U v ∧
                (false = true → isVal v = true ∧ Scoped 0 v))
              (fun h' v => Footprints.Closed.top.Holds s.h h' ∧ h' = s.h ∧ v = resBool ∧
                (1 < s.n → cn.Holds s.h s.h ∧ HeapKnowledge.Holds na.st.stepOut ε (push resBool ρm) s.h))
              (fun h' => Footprints.Closed.top.Holds s.h h')
              s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
            rw [hinst_r]
            rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
            cases sn with
            | zero => exact hinst_r ▸ hr
            | succ n' =>
              have h0 := SafePostExc.post (hinst_m ▸ hjY)
              rcases h0.2 with (⟨hv0, _⟩ | ⟨_, hth0, _⟩) | ⟨U1, h1, t1, hx1, hu1, st1, hh1, hn1⟩
              · exact absurd hstep_m (value_no_step hv0)
              · exact absurd hstep_m (raises_no_step hth0)
              · obtain ⟨rfl, rfl⟩ := Step_det hstep_m st1
                refine ⟨hinst_r ▸ hr, .inr ⟨U1, sh, resBool, hx1, hu1, hstep_r, hh1, ?_⟩⟩
                cases n' with
                | zero => intro r hr0; simp [resBool] at hr0; split at hr0 <;> simp [refs] at hr0
                | succ n'' =>
                  have hrun1 := GraphCode.returnsPost_of_safePost h0 1 sh resBool (Nat.succ_lt_succ (Nat.zero_lt_succ n'')) (.next hstep_m .refl) hres_val
                  have hres_ref : RefsOk U1 resBool := by
                    intro r hr0; simp [resBool] at hr0; split at hr0 <;> simp [refs] at hr0
                  have hTy1 := safe_value_mem hres_val (SafePostW.erase hn1)
                  exact ⟨hres_ref, .inl (.inl ⟨hres_val, ⟨hTy1.1, hTy1.2, fun hf => by cases hf⟩,
                    Footprints.Closed.holds_top.mpr (Nat.le_refl _), rfl, rfl, fun _ => hrun1⟩)⟩
          have hci_none : g.callInsts.find? (·.node == l) = none := by
            cases hcf1 : g.callInsts.find? (·.node == l) with
            | none => rfl
            | some ci => rw [hcf1, hexpr] at hci_sc_ok; cases hci_sc_ok
          rw [← hexpr]
          refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_test)
            (fun s' v k hadm hv hkn hsteps ⟨hsh, hv_eq, hq_fn⟩ => by
              subst hv_eq
              have hk_ge : 1 ≤ k := by
                generalize hh_e : s'.h = h1 at hsteps
                generalize hr_e : resBool = r1 at hsteps
                rw [hinst_r] at hsteps
                cases hsteps with
                | refl => rw [hr_e] at hres_val; simp [isVal] at hres_val
                | next _ _ => omega
              obtain ⟨hcn0, hout0⟩ := hq_fn (by omega)
              have hsteps_m : Steps 1 s.h (instantiate 0 ρm na.node.expression) s'.h resBool := by
                rw [hinst_m, hsh]; exact Steps.next hstep_m Steps.refl
              have hact_cn : Action cn.fp ρm s s' := ⟨hadm, Footprints.Closed.post_iff.mpr (Footprints.Closed.holds_iff.mp (hsh ▸ hcn0))⟩
              have hF0 := hparts.2.1 1 s'.h resBool s' hsteps_m hres_val hact_cn rfl (hsh ▸ hout0)
              exact ⟨hF0, hsh ▸ hout0, .inl ⟨1, by omega, hsteps_m⟩⟩)
            (fun s' hadm => stateHolds_throw hS na.wf hadm)
            (fun _ _ _ _ _ _ _ hex => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at hex)
            (fun s' v k hv hsteps hkn _ _ => by
              have hsh_eq : s'.h = s.h := by
                generalize hh_e : s'.h = h1 at hsteps
                rw [hinst_r] at hsteps
                cases hsteps with
                | refl => cases hv
                | next hst1 hrest =>
                  obtain ⟨rfl, rfl⟩ := Step_det hstep_r hst1
                  cases hrest with
                  | refl => rfl
                  | next hst2 _ => exact absurd hst2 (value_no_step hres_val)
              refine ⟨(fun _ hci' => by rw [hci_none] at hci'; cases hci'),
                (fun sp cb _ hsp hcb_f => by
                  rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
                  unfold PolyCalls.checkCbNode at hself_ok
                  cases na.st.stepDeriv <;> simp [hexpr] at hself_ok),
                (fun {sp} hsp => by
                  let hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
                  rw [hsh_eq]
                  exact ⟨hst_prev.owned, hst_prev.ownedGe, hst_prev.ownedLt, fun _ h => h,
                    fun _ h1 h2 _ => by omega,
                    (fun t p hmem hnext hd_sp hm_sp loc hge0 hlt1 => by
                      rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                      obtain ⟨hbef_l, _, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                      exact hst_prev.beforeCb hbef_l hd_sp hm_sp loc hge0 hlt1),
                    hst_prev.interleaved, hst_prev.boundsSame⟩)⟩)
            (fun _ _ _ _ _ _ _ _ => stepPlainFresh_of_non_alloc_non_call (by simp [hexpr, ProgramTyping.isPlainOwnAlloc]) (by simp [hexpr]))
        | _ => cases hce
      | invoke fn recv argTms =>
        rw [hexpr] at hce
        cases fn with
        | var fnSlot =>
          cases hci_f_b : (g.callInsts.find? (fun (ci : PolyCalls.CallInst) => ci.node == l)).isSome with
          | true =>
            -- `CallInst` with `tmMentionsAny = true` under `hord` is IMPOSSIBLE (`stepChecked_poly_not_ordinary`)!
            exfalso
            rw [hci_f_b] at hce; simp only [↓reduceIte] at hce
            obtain ⟨hcond, _⟩ := hite_opt hce
            simp only [Bool.and_eq_true] at hcond
            have hse_poly := hcond.2
            cases hse : na.st.stepEffect with
            | none => rw [hse] at hse_poly; cases hse_poly
            | some eff_se =>
              cases eff_se with
              | ordinary d1 =>
                rw [hse] at hse_poly; dsimp only at hse_poly
                cases hsel1 : ExpressionEffects.selectedEffect d1 with
                | none => rw [hsel1] at hse_poly; cases hse_poly
                | some eff1 =>
                  rw [hsel1] at hse_poly; simp only [Option.any_some] at hse_poly
                  exact stepChecked_poly_not_ordinary hord hpc_ok hexpr hse hsel1 hse_poly
              | _ => rw [hse] at hse_poly; cases hse_poly
          | false =>
            rw [hci_f_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
            obtain ⟨hcb_some_b, hce_cb⟩ := hite_opt hce
            have hci_none : g.callInsts.find? (·.node == l) = none := by
              cases hf : g.callInsts.find? (·.node == l) with
              | none => rfl
              | some _ => rw [hf] at hci_f_b; simp at hci_f_b
            cases hsp_cb : g.selfPoly with
            | none => rw [hsp_cb] at hcb_some_b; cases hcb_some_b
            | some sp =>
              rw [hsp_cb] at hcb_some_b; dsimp only at hcb_some_b
              cases hcb_f : sp.cbNodes.find? (fun cn => cn.node == l) with
              | none => rw [hcb_f] at hcb_some_b; cases hcb_some_b
              | some cb =>
                obtain ⟨hcb_cond, hres_eq⟩ := hite_opt hce_cb
                cases hres_eq
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb_cond
                obtain ⟨⟨⟨⟨hrecv_ns, hargs_ns⟩, _⟩, hder_cond⟩, hse_cond⟩ := hcb_cond
                cases hder2 : na.st.stepDeriv with
                | none => rw [hder2] at hder_cond; cases hder_cond
                | some d2 =>
                  rw [hder2] at hder_cond; simp only [Bool.and_eq_true, beq_iff_eq] at hder_cond
                  obtain ⟨⟨hd2_ty, hd2_sel⟩, hd2_prom⟩ := hder_cond
                  cases hse1 : na.st.stepEffect with
                  | none => rw [hse1] at hse_cond; cases hse_cond
                  | some se =>
                    cases se with
                    | ordinary d1 =>
                      rw [hse1] at hse_cond; simp only [Bool.and_eq_true, beq_iff_eq] at hse_cond
                      obtain ⟨hd1_sel, _⟩ := hse_cond
                      obtain ⟨_, hkS, he_j, hk_whole, hO_cb, hpush_cb, hthrow_cb⟩ :=
                        stepChecked_cbCall_ordinary hord hpc_ok hexpr hse1 hd1_sel hS na.wf na.below he na.sums
                      have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
                      subst hcb_eq
                      rw [hsp_cb, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
                      rw [hsp_cb] at hpre_ok
                      let hst_prev : SelfPolyState (hsp_cb ▸ sctx) cb.node ρ s.h Priv :=
                        Classical.choice (hspSt_ne hsp_cb)
                      obtain ⟨hwf_b, hpub_b, hnot_fl, hsafe_cb0⟩ :=
                        checkCbNode_sound hself_ok hcb_f hpre_ok
                          (fun _ _ _ hx => by
                            rw [hexpr] at hx; injection hx with _ h1 h2; subst h1 h2; exact ⟨hrecv_ns, hargs_ns⟩)
                          hcodes hsums he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hst_prev
                      have hsafe_cb : SafePostExcV (excOf G) (meaning G na.c.type)
                          (fun _ _ h' _ =>
                            cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ s.h h' ∧
                            CallEffects.InterleavedAt sp.pe.own (hsp_cb ▸ sctx).I_outer sp.pe.bounds.length
                              (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                              hst_prev.owned h' ∧
                            ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h')
                          (fun _ _ _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
                        SafePostExcV.consequence_below' (fun _ _ _ _ h => h)
                          (fun k' _ U' u hu => hd2_ty ▸ hu d2 hder2)
                          (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) hsafe_cb0
                      have hsafe_stab := cbCall_stepOut_safePost hexpr he_j hk_whole hρ_m
                        (by simp only [jOf]; exact refsOk_instantiate_maskScoped hr hρ)
                        hO_cb (SafePostExcV.post (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_cb))
                      have hys_nil : ys = [] := hY.yieldsEmpty ⟨by simp [hexpr], .inl (by simp [hder2, hd2_prom])⟩
                      have hsafe_comb : SafePostExc (excOf G)
                          (fun k U v => meaning G na.c.type k U v ∧ PromiseCalls.YieldsOk G ys ρm k U v ∧
                            (false = true → isVal v = true ∧ Scoped 0 v))
                          (fun h' v => Footprints.Closed.top.Holds s.h h' ∧
                            HeapKnowledge.Holds na.st.stepOut ε (push v ρm) h')
                          (fun h' => Footprints.Closed.top.Holds s.h h')
                          s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
                        have h1 : SafePostExc (excOf G) (meaning G na.c.type)
                            (fun h' _ => Footprints.Closed.top.Holds s.h h')
                            (fun h' => Footprints.Closed.top.Holds s.h h')
                            s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
                          SafePostExc.weaken (fun _ _ h => Footprints.Closed.holds_top.mpr h.2)
                            (fun _ h => Footprints.Closed.holds_top.mpr h.2)
                            (SafePostExc.grow (Nat.le_refl _) (SafePostExcV.iff_lift.mp
                              (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_cb)))
                        have h2 : SafePostExc (excOf G) (meaning G na.c.type)
                            (fun h' v => HeapKnowledge.Holds na.st.stepOut ε (push v ρm) h')
                            (fun _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
                          SafePostExc.of_post (fun _ => trivial) hsafe_stab
                        exact SafePostExc.consequence_below' (fun _ _ _ _ h => h)
                          (fun _ _ _ _ hv => ⟨hv, by simp [PromiseCalls.YieldsOk, hys_nil], fun hf => by cases hf⟩)
                          (fun _ _ h => h) (fun _ h => h.1) (safePostExc_and_both h1 h2)
                      have hnf : StepNonFresh na.node na.entry na.st :=
                        ⟨by simp [hexpr], by simp [hexpr, GraphCode.ArgumentRegionGraph.allocSpine],
                         by rw [hder2]; simp [hd2_sel]; left; rfl⟩
                      rw [← hexpr, ← hsp_cb]
                      refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_comb)
                        (fun s' v k hadm hv _ _ hout => by
                          obtain ⟨hF0, _⟩ := hpush_cb s' v hadm hv hout
                          exact ⟨hF0, hout, .inr hnf⟩)
                        (fun s' hadm => hthrow_cb s' hadm)
                        (fun _ _ _ _ _ _ _ hex => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at hex)
                        (fun s' v k hv hsteps hkn _ _ => by
                          obtain ⟨_, _, hbh, hint', hsame'⟩ := safePostExcV_run_post hsafe_cb hsteps hkn hv
                          refine ⟨(fun _ hci' => by rw [hci_none] at hci'; cases hci'),
                            (fun sp' cb' _ hsp' hcb' => by
                              have h1 : sp' = sp := Option.some.inj (hsp'.symm.trans hsp_cb)
                              subst h1
                              rw [hcb_f] at hcb'; cases hcb'
                              exact ⟨hwf_b, hpub_b, hbh⟩),
                            (fun {sp'} hsp' => by
                              have h1 : sp' = sp := Option.some.inj (hsp'.symm.trans hsp_cb)
                              subst h1
                              refine ⟨hst_prev.owned, hst_prev.ownedGe,
                                fun loc ho => Nat.lt_of_lt_of_le (hst_prev.ownedLt loc ho) (steps_length_le_poly hsteps),
                                fun _ h => h,
                                (fun _ _ _ hfl => by rw [hnot_fl] at hfl; cases hfl),
                                (fun t p hmem hnext _ _ => by
                                  rw [hsp_cb] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                                  obtain ⟨_, hcb_all, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                                  have hcontra := List.all_eq_true.mp hcb_all cb (List.mem_of_find?_eq_some hcb_f)
                                  simp at hcontra),
                                hint', hsame'⟩)⟩)
                        (fun _ _ _ _ _ _ hself_n _ => by rw [hsp_cb] at hself_n; cases hself_n)
                    | _ => rw [hse1] at hse_cond; cases hse_cond
        | _ => cases hce
      | makeAt cc ns xs =>
        rw [hexpr] at hce
        cases cc <;> try cases hce
        rename_i kd rst _
        cases kd <;> try cases hce
        cases rst <;> try cases hce
        obtain ⟨hmk_se, _⟩ := hite_opt hce
        simp only [Bool.and_eq_true] at hmk_se
        exfalso
        rcases hord with ⟨_, hcp, _⟩ | ⟨_, effect, _, hacc_o, _⟩
        · simp [copiedOf, hexpr] at hcp
        · rcases hacc_o with h1 | ⟨_, _, _, h1⟩
          · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
            · rw [hef] at hmk_se; simp at hmk_se
            · cases hf
            · rw [hef] at hmk_se; simp at hmk_se
          · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
            · rw [hef] at hmk_se; simp at hmk_se
            · cases hf
            · rw [hef] at hmk_se; simp at hmk_se
      | _ => rw [hexpr] at hce; cases hce
  · -- Branch 2: `.inr (.inl ...)` (polymorphic call)
    cases hci_f : g.callInsts.find? (·.node == l) with
    | none =>
      rw [hci_f] at hinst_ok; dsimp only at hinst_ok
      rw [hdrv] at hinst_ok; dsimp only at hinst_ok
      rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
      rw [hpe_p] at hinst_ok; cases hinst_ok
    | some ci =>
      have hres_f : resScoped = false := by
        have hite_opt0 : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
            (if b = true then x else none) = some y → b = true ∧ x = some y := by
          intro α b x y hb
          cases b with
          | false => simp at hb
          | true => exact ⟨rfl, by simpa using hb⟩
        unfold ScopedCallbacks.checkScopedExpr at hce
        dsimp only at hce
        cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
        | false =>
          dsimp only [S] at hm_b; rw [hm_b] at hce
          simp only [Bool.not_false, ↓reduceIte] at hce
          cases hmk_b : (g.scopedMkNodes.find? (fun p => p.1 == l)).isSome with
          | true =>
            rw [hmk_b] at hce; simp only [↓reduceIte] at hce
            obtain ⟨hmk_se, _⟩ := hite_opt0 hce
            simp only [Bool.and_eq_true] at hmk_se
            cases hx : na.node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk_se
            rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
          | false =>
            rw [hmk_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
            obtain ⟨_, hres⟩ := hite_opt0 hce
            cases hres; rfl
        | true =>
          dsimp only [S] at hm_b; rw [hm_b] at hce
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
          cases hx : na.node.expression with
          | invoke fn recv argTms =>
            rw [hx] at hce
            cases fn with
            | var fnSlot =>
              simp only [hci_f, Option.isSome_some, ↓reduceIte] at hce
              obtain ⟨_, hce2⟩ := hite_opt0 hce
              rw [hdrv, Option.bind_some, hsel_p] at hce2; dsimp only at hce2
              cases hp0 : eff_p.poly with
              | none => rw [hp0] at hpe_p; cases hpe_p
              | some _ =>
                rw [hp0] at hce2; dsimp only at hce2
                obtain ⟨_, hres⟩ := hite_opt0 hce2
                cases hres; rfl
            | _ => cases hce
          | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
      subst hres_f
      have hexpr_inv : ∃ fnSlot recv argTms, na.node.expression = .invoke (.var fnSlot) recv argTms := by
        cases hx : na.node.expression with
        | invoke fn recv argTms =>
          cases fn with
          | var fnSlot => exact ⟨fnSlot, recv, argTms, rfl⟩
          | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
        | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
      obtain ⟨fnSlot, recv, argTms, hexpr⟩ := hexpr_inv
      obtain ⟨hwf_c, hci_w, hpub_c, hnot_fl, hsafe_c⟩ := hcallInst_extra ci hci_f hkS
      have hys_nil : ys = [] := hY.yieldsEmpty ⟨by simp [hexpr], .inr (.inl (by simp [hdrv, hsel_p, hpe_p]))⟩
      have hsafe_top : SafePostExc (excOf G)
          (fun k U v => meaning G na.c.type k U v ∧ PromiseCalls.YieldsOk G ys ρm k U v ∧
            (false = true → isVal v = true ∧ Scoped 0 v))
          (fun h' _ => Footprints.Closed.top.Holds s.h h' ∧ True)
          (fun h' => Footprints.Closed.top.Holds s.h h')
          s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
        SafePostExc.consequence_below' (fun _ _ _ _ h => h)
          (fun _ _ _ _ hv => ⟨hv, by simp [PromiseCalls.YieldsOk, hys_nil], fun hf => by cases hf⟩)
          (fun _ _ h => ⟨Footprints.Closed.holds_top.mpr h.2, trivial⟩)
          (fun _ h => Footprints.Closed.holds_top.mpr h.2)
          (SafePostExc.grow (Nat.le_refl _) (SafePostExcV.iff_lift (Q := fun _ _ _ _ => True) (R := fun _ _ _ => True) |>.mp
            (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_c)))
      have hnf : StepNonFresh na.node na.entry na.st :=
        ⟨by simp [hexpr], by simp [hexpr, GraphCode.ArgumentRegionGraph.allocSpine],
         by simp [hdrv, hsel_p, hpe_p, hexpr]⟩
      refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_top)
        (fun s' v k hadm hv hkn hsteps _ => by
          obtain ⟨U_c, _, hUadm_c, hUok_c, _, _, _, hens_c⟩ := safePostExcV_run_post_world s.adm s.ok hsafe_c hsteps hkn hv
          have hk_pos : 0 < k := by
            generalize hh'_e : s'.h = h'_e at hsteps
            generalize ht_e : instantiate 0 ρ na.node.expression = t_e at hsteps
            cases hsteps with
            | refl => rw [← ht_e, hexpr] at hv; simp [instantiate, isVal] at hv
            | next _ _ => exact Nat.succ_pos _
          have hout := hord_holds v s'.h (hens_c (by omega) (Nat.sub_pos_of_lt hkn) hUadm_c hUok_c drv eff_p hdrv hsel_p)
          obtain ⟨hF0, _⟩ := hpush_poly s' v hadm hv (fun _ h => by rw [hexpr] at h; cases h)
            (fun _ _ h => by rw [hexpr] at h; cases h) hout
          exact ⟨hF0, hO_poly ▸ hout, .inr hnf⟩)
        (fun s' hadm => hthrow_poly s' hadm)
        (fun s' v k hv hsteps hkn sp_ex hex => by
          obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
          simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
          exact ⟨CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩)
        (fun s' v k hv hsteps hkn _ _ => by
          obtain ⟨_, _, hres_h, hsp_fin, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
          refine ⟨fun ci' hci' => ?_, fun _ _ hc _ _ => ?_, fun {sp} hsp => ?_⟩
          · rw [hci_f] at hci'; cases hci'
            exact ⟨hwf_c, hci_w, hpub_c, CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, CallEffects.WorldPreds.fieldOk_ofWorld s.W, hres_h⟩
          · rw [hci_f] at hc; cases hc
          · obtain ⟨owned', hge', hlt', hsub', hbef', hint', hsame'⟩ := hsp_fin hsp
            refine ⟨owned', hge', hlt', hsub', fun _ _ _ hfl => ?_,
              fun t p hmem hnext hd_sp hm_sp => ?_, hint', hsame'⟩
            · rw [hnot_fl] at hfl; cases hfl
            · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
              obtain ⟨hbef_l, _, hci_all⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
              have hci_ok := List.all_eq_true.mp hci_all ci (List.mem_of_find?_eq_some hci_f)
              have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
              rw [hci_eq] at hci_ok; simp only [bne_self_eq_false, Bool.false_or] at hci_ok
              have hci_ok' : (ci.insts.all fun | .forwardVar .. | .joinInline .. => false | _ => true) = true :=
                List.all_eq_true.mpr fun x hx => by have := List.all_eq_true.mp hci_ok x hx; cases x <;> simp at this ⊢
              exact hbef' ⟨hbef_l, hci_ok'⟩ hd_sp hm_sp)
        (fun _ _ _ _ _ _ _ hex => by simp only [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex; cases hex)
  · -- Branch 3: `.inr (.inr ...)` (`isScopedMake`)
    have hexpr_mk : ∃ ar E K st caps comp ns xs,
        na.node.expression = .makeAt (.graph ar E K st caps .call false comp) ns xs ∧
        ns.all (· != arraySpineKey) = true ∧
        Purity.inspectTerm na.node.expression = true ∧
        checkScope na.c.context.length na.node.expression = true := by
      unfold PolyCalls.isScopedMake at hmk_step
      cases hx : na.node.expression with
      | makeAt cc ns xs =>
        cases cc with
        | graph ar E K st caps kd rst comp =>
          cases kd <;> try (rw [hx] at hmk_step; cases hmk_step)
          cases rst <;> try (rw [hx] at hmk_step; cases hmk_step)
          rw [hx] at hmk_step
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hmk_step
          have hns_ne : ns.all (· != arraySpineKey) = true := by
            rw [List.all_eq_true]; intro k hk
            have hk_ne := hmk_step.1.1.1.2 k hk
            simp only [bne_iff_ne, ne_eq] at hk_ne ⊢
            exact hk_ne
          have hxs_insp : xs.all Purity.inspectTerm = true :=
            List.all_eq_true.mpr fun y hy => by rcases hmk_step.1.1.2 y hy with rfl | rfl <;> rfl
          exact ⟨ar, E, K, st, caps, comp, ns, xs, rfl, hns_ne,
            by simp only [Purity.inspect_makeAt_iff, hxs_insp], hmk_step.1.2⟩
        | _ => rw [hx] at hmk_step; cases hmk_step
      | _ => rw [hx] at hmk_step; cases hmk_step
    obtain ⟨ar, E, K, st, caps, comp, ns, xs, hexpr, hns_ne, hmk_insp, hmk_scope⟩ := hexpr_mk
    have hres_t : resScoped = true := checkScopedExpr_of_isScopedMake hmk_step (heff_mk ▸ hce)
    subst hres_t
    have hci_none : g.callInsts.find? (·.node == l) = none := by
      cases hcf1 : g.callInsts.find? (·.node == l) with
      | none => rfl
      | some ci => rw [hcf1, hexpr] at hci_sc_ok; cases hci_sc_ok
    have hsafe_mk0 := ScopedCallbacks.isScopedMake_step_safe hmk_step hscoped_ρ s.adm s.ok hr
    have hys_nil : ys = [] := hY.yieldsEmpty ⟨by simp [hexpr], .inl (by simp [hder_mk])⟩
    have hsafe_mk : SafePostExc (excOf G)
        (fun k U v => meaning G na.c.type k U (ScopedCallbacks.maskVal v) ∧
          PromiseCalls.YieldsOk G ys ρm k U (ScopedCallbacks.maskVal v) ∧
          (true = true → isVal v = true ∧ Scoped 0 v))
        (fun h' _ => Footprints.Closed.top.Holds s.h h' ∧ s.h.IsPrefix h')
        (fun h' => Footprints.Closed.top.Holds s.h h')
        s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
      SafePostExc.consequence_below' (fun _ _ _ _ h => h)
        (fun _ _ _ _ ⟨hv1, hsc1, hm1⟩ => ⟨hm1, by simp [PromiseCalls.YieldsOk, hys_nil], fun _ => ⟨hv1, hsc1⟩⟩)
        (fun _ _ hpref => ⟨Footprints.Closed.holds_top.mpr hpref.length_le, hpref⟩)
        (fun _ hf => False.elim hf) (SafePostExcV.iff_lift.mp hsafe_mk0)
    have hnf : StepNonFresh na.node na.entry na.st := by
      refine ⟨by simp [hexpr], ?_, by rw [hder_mk]; rfl⟩
      simp only [hexpr, GraphCode.ArgumentRegionGraph.allocSpine]
      cases hc : ns.contains arraySpineKey with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp hns_ne arraySpineKey (List.contains_iff_mem.mp hc)
        simp at this
    refine hfinish_real_ex (Extra := fun _ _ _ => True) hkS (safePostExc_add_triv hsafe_mk)
      (fun s' v k hadm hv _ _ hpref => by
        have hF0 := hpush_mk s' (ScopedCallbacks.maskVal v) hadm hpref
        have hout0 : HeapKnowledge.Holds na.st.stepOut ε (push (ScopedCallbacks.maskVal v) ρm) s'.h := by
          rw [hO_mk]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
        exact ⟨hF0, hout0, .inr hnf⟩)
      (fun s' hadm => hthrow_mk s' hadm)
      (fun _ _ _ _ _ _ _ hex => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at hex)
      (fun s' v k hv hsteps hkn _ _ => by
        obtain ⟨_, _, hpref⟩ := safePostExcV_run_post hsafe_mk0 hsteps hkn hv
        refine ⟨(fun _ hci' => by rw [hci_none] at hci'; cases hci'),
          (fun sp cb _ hsp hcb_f => by
            rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
            unfold PolyCalls.checkCbNode at hself_ok
            cases na.st.stepDeriv <;> simp [hexpr] at hself_ok),
          (fun {sp} hsp => by
            let hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
            let owned' := fun loc => hst_prev.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
            have hkeep_pref : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
              intro loc hlt _; obtain ⟨vs, hvs⟩ := hpref; rw [← hvs, List.getElem?_append_left hlt]
            have hnoAF : sp.pe.bounds.all (fun B_j => B_j.entries.all fun (R, _) => R != .base .allFields) = true := by
              rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok
              cases hcb : sp.cbNodes.find? (·.node == l) with
              | some cb =>
                rw [hcb] at hself_ok; unfold PolyCalls.checkCbNode at hself_ok
                cases na.st.stepDeriv <;> simp [hexpr] at hself_ok
              | none =>
                rw [hcb] at hself_ok; unfold PolyCalls.checkOwnStep at hself_ok
                simpa [hmk_insp, hmk_scope] using hself_ok
            refine ⟨owned',
              (fun loc ho => by
                rcases ho with ho | ⟨hge, _⟩
                · exact hst_prev.ownedGe loc ho
                · exact Nat.le_trans hm₀ hge),
              (fun loc ho => by
                rcases ho with ho | ⟨_, hlt⟩
                · exact Nat.lt_of_lt_of_le (hst_prev.ownedLt loc ho) hpref.length_le
                · exact hlt),
              fun _ => .inl,
              fun loc hge hlt _ => .inr ⟨hge, hlt⟩,
              (fun t p hmem hnext hd_sp hm_sp loc hge0 hlt2 => by
                rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
                obtain ⟨hbef_l, _, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
                by_cases hlt1 : loc < s.h.length
                · exact .inl (hst_prev.beforeCb hbef_l hd_sp hm_sp loc hge0 hlt1)
                · exact .inr ⟨Nat.le_of_not_lt hlt1, hlt2⟩),
              hst_prev.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst_prev.privSub hpref.length_le hkeep_pref),
              boundsSame_of_prefix hpref hle_n hwext hρ₀ hnoAF hst_prev.boundsSame⟩)⟩)
      (fun _ _ _ _ _ _ _ _ => stepPlainFresh_of_non_alloc_non_call (by simp [hexpr, ProgramTyping.isPlainOwnAlloc]) (by simp [hexpr]))

/-- Extract `SafePostExc` carrying `Qres` on normal return directly from `NodesChecked`. -/
private theorem graph_postExc_of_nodesChecked {E : List Tm} {K : List (Continuation × Option Target)}
    {pre : Nat → Assertion} {Ξres Tres : Fam} {Qres Rres : Heap → Prop} {m : Nat}
    (hnodes : NodesChecked (GraphCode.program E K) pre Ξres Tres Qres Rres m)
    (hdown : AdminClosed pre m) :
    ∀ n (W : WorldT n) h ts st, GraphCode.Sim E K ts st → WorldAdm W → HeapOk n W h →
      (∀ e ∈ E, RefsOk W e) → StateRefs W st →
      GraphInv pre Ξres Tres Qres Rres m n W h st →
      SafePostExc Ξres Tres (fun h' _ => Qres h') (fun h' => Rres h') n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts st sim _ _ hE hr _; exact GraphCode.sim_refs sim hE hr
  | succ n ih =>
    intro W h ts st sim ha ho hE hr hinv
    refine ⟨GraphCode.sim_refs sim hE hr, ?_⟩
    rcases graph_step hnodes hdown ha ho (GraphCode.program_refs hE) hr hinv with
        (⟨v, rfl, hv, hTv⟩ | ⟨v, rfl, hsc, hΞ⟩) | ⟨U, h', st', hx, hu, tr, hh, hrs, hi⟩
    · cases sim
      exact .inl (.inl ⟨hv, hTv, (hinv (Nat.zero_lt_succ n)).2.2⟩)
    · cases sim with
      | raised hv hj =>
        exact .inl (.inr ⟨⟨v, .throwV hv hj, hsc, hΞ⟩, (hinv (Nat.zero_lt_succ n)).2.2⟩)
    · obtain ⟨ts', step, sim'⟩ := GraphCode.sim_step sim tr
      exact .inr ⟨U, h', ts', hx, hu, step, hh, ih U h' ts' st' sim' hu hh
        (fun e he => RefsOk_mono hx (RefsOk_trunc (Nat.le_succ n) (hE e he))) hrs hi⟩

/-- `NodesKeep` for `ensures` over `polyPreA` (handling ordinary, scoped-callback, and polymorphic call nodes,
and keeping framed facts at return nodes). -/
private theorem returnsEnsured_poly [Instantiates ι] {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {m : Nat}
    {goal : ControlFlow.Goal ι} {ens : List HeapKnowledge.IndexFact}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hpc_ok : (∃ cbPosts, pc = .ordinary cbPosts) ∨ ∃ body ord, pc = .qualified body ord)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (hpubEntry : ∀ sp, g.selfPoly = some sp →
      ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hmcl_empty : ∀ l, (conf.at l).modClosure = [])
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true (conf.at l).ownedArr,
      claims[l]? = some r.c ∧
      LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone r.st.stepEffect = true ∧
      PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
      ScopedCallbacks.checkGoalScopedNode G images codes sums claims polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv r.st.stepEffect = true ∧
      ReturnChecked r goal ens (SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l)) :
    NodesKeep P
      (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) sctx)
      (fun _ _ _ => True)
      (fun h' v => GraphCode.EnsuresAt ens ε h' (push v ε.env))
      (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let fr := SinglePass.combinedFramed conf (some g)
  intro l ρ s ⟨⟨hp, _⟩, hsc_at, ⟨hle_n, hwext⟩, hm₀, hroles, hold, hdir, hclos, Priv, hcf, hspSt_ne⟩ _
  let S := g.scopedSlots.at l
  let ρm := ScopedCallbacks.maskScoped S ρ
  obtain ⟨na, hcl, hchk_conf, hchk_goal, hchk_sc, hrc⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρm m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρm s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  have hρ_val_lt : ∀ i, i < na.c.context.length → isVal (ρ i) = true := by
    intro i hi
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).1
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]; exact ObjectMerge.meaning_isVal (he.2 i _ (List.getElem?_eq_getElem hi))
  have hscoped_ρ : ∀ i, Scoped 0 (ρ i) := by
    intro i
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).2
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]; exact he.1 i
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  obtain ⟨⟨⟨_, hsp_nparams⟩, _⟩, hinst_ok, hself_ok⟩ := hchk_goal
  have hchk_sc0 := hchk_sc
  simp only [ScopedCallbacks.checkGoalScopedNode, Bool.and_eq_true] at hchk_sc
  obtain ⟨⟨⟨hne_ok, hconfDisj⟩, hpre_ok⟩, hci_sc_ok⟩ := hchk_sc
  unfold ScopedCallbacks.checkScopedNode at hne_ok
  dsimp only at hne_ok
  have ⟨hS_own_b, hS_arr_b, hS_sp_b, hS_ff_b, hci_sp_sc, hcb_sp_sc, resScoped, hce, hcont_sc⟩ :
      (conf.at l).owned.all (!S.contains ·) = true ∧
      (conf.at l).ownedArr.all (!S.contains ·) = true ∧
      (conf.at l).ownedSpines.all (!S.contains ·) = true ∧
      (conf.at l).freshFields.all (!S.contains ·) = true ∧
      (match g.callInsts.find? (·.node == l) with
        | some ci => ScopedCallbacks.specMentionsNone S ci.resultSpec
        | none => true) = true ∧
      (match g.selfPoly with
        | some sp =>
          match sp.cbNodes.find? (·.node == l) with
          | some cbNode =>
            match sp.pe.bounds[cbNode.cbVar]?.bind (PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l)) with
            | some bAt => ScopedCallbacks.specMentionsNone S bAt
            | none => true
          | none => true
        | none => true) = true ∧
      ∃ resScoped, ScopedCallbacks.checkScopedExpr G g l na.c na.node na.st.stepDeriv na.st.stepEffect = some resScoped ∧
        ScopedCallbacks.checkScopedCont claims g.scopedSlots l na.node resScoped = true := by
    have hne_parts : ∀ {b1 b2 : Bool}, (if b1 then false else b2) = true → b1 = false ∧ b2 = true := by
      intro b1 b2 hb; cases b1 <;> simp_all
    obtain ⟨hbad, hcont_ne⟩ := hne_parts hne_ok
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hbad
    refine ⟨hbad.1.1.1.1.1.2, hbad.1.1.1.1.2, hbad.1.1.1.2, hbad.1.1.2, hbad.1.2, hbad.2, ?_⟩
    cases hce : ScopedCallbacks.checkScopedExpr G g l na.c na.node na.st.stepDeriv na.st.stepEffect with
    | none => rw [hce] at hcont_ne; cases hcont_ne
    | some rs => rw [hce] at hcont_ne; exact ⟨rs, rfl, hcont_ne⟩
  have hS_arr : ∀ x ∈ (conf.at l).ownedArr, S.contains x = false := fun x hx => by
    simpa using List.all_eq_true.mp hS_arr_b x hx
  refine ⟨na.node, na.hP, fun hr hρ k h' t' hst hk => ?_⟩
  refine ⟨fun hv => contKeeps_of (fun _ _ _ => trivial) fun hret => ?_, fun _ _ => by cases na.node.handler <;> trivial⟩
  have hres_f : resScoped = false := by
    simp only [ScopedCallbacks.checkScopedCont, hret, Bool.and_eq_true, Bool.not_eq_true'] at hcont_sc
    exact hcont_sc.1
  subst hres_f
  have hρ_m : RootsOk s.W ρm := ScopedCallbacks.rootsOk_maskScoped hρ
  have hcf_m : LocalConfinement.ConfinedWith conf widthFn l ρm ε.heap.length s.h Priv :=
    ScopedCallbacks.confinedWith_maskScoped hS_own_b hS_arr_b hS_sp_b hcf
  have hold_m : LocalConfinement.OldPublicAt conf l ρm W₀ ε.heap s.h :=
    ScopedCallbacks.oldPublicAt_maskScoped hS_ff_b hold
  have hdir_m : LocalConfinement.DirectPublicAt conf l ρm W₀ ε.heap :=
    ScopedCallbacks.directPublicAt_maskScoped hdir
  have hret_step : ∃ (s' : IndexedHeap), Admissible s s' ∧ s'.h = h' ∧
      meaning G na.c.type s'.n s'.W t' ∧
      HeapKnowledge.Holds na.st.stepK ε ρm s.h ∧
      StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l) startNames ε (push t' ρm) m s' ∧
      (∀ sp_ex, g.extraCallSpecAt l = some sp_ex →
        ∃ modLoc : CallEffects.WorldPreds, (∀ loc, loc < ε.heap.length → modLoc.modLoc loc = isConfined W₀ loc) ∧ sp_ex.Holds modLoc ρ s.h s'.h) ∧
      (∀ ci, g.callInsts.find? (·.node == l) = some ci →
        ci.resultSpec.wf = true ∧ ci.width = na.c.context.length ∧ ci.pubSlots.all (conf.at l).publicSlots.contains = true ∧
        ∃ modLoc : CallEffects.WorldPreds, (∀ loc, loc < ε.heap.length → modLoc.modLoc loc = isConfined W₀ loc) ∧ modLoc.FieldOk s.W ∧ ci.resultSpec.Holds modLoc ρ s.h s'.h) ∧
      (∀ sp cb, g.callInsts.find? (·.node == l) = none → g.selfPoly = some sp →
        sp.cbNodes.find? (·.node == l) = some cb →
        cb.boundAtNode.wf = true ∧ cb.pubSlots.all (conf.at l).publicSlots.contains = true ∧
        cb.boundAtNode.Holds (CallEffects.WorldPreds.ofWorld W₀) ρ s.h s'.h) := by
    rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
        hord | ⟨_, hkS, ⟨drv, eff_p, hdrv, hsel_p, hpe_p, _, hpush_poly, _, hord_holds⟩⟩ |
        ⟨_, _, hmk_step, _, _, _, heff_mk, _, _, _⟩
    · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
      | false =>
        have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
        obtain ⟨-, hkS, -, cn, ce, ⟨hj, hn, hx⟩⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
        have hex := (stepExits_of (hj (hinst_eq.symm ▸ hr) hρ_m) hn hx).2
        obtain ⟨s', ha, hh, -, hT, -, hF⟩ := (hex k h' t' (hinst_eq.symm ▸ hst) hk).1 hv
        refine ⟨s', ha.1, hh, hT, hkS, hF, ?_, ?_, ?_⟩
        · intro sp_ex hex_s
          simp only [PolyCalls.Goal.extraCallSpecAt] at hex_s
          cases hci_f : g.callInsts.find? (·.node == l) with
          | none => rw [hci_f] at hex_s; cases hex_s
          | some ci =>
            rw [hci_f] at hex_s hinst_ok; simp only [Option.map_some, Option.some.injEq] at hex_s; subst hex_s
            have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
            subst hci_eq
            obtain ⟨_, _, _, _, hsafe_c⟩ := checkCallInst_sound sctx hci_f hinst_ok hchk_sc0
              hcodes hpolyCodes hsums hwl hok₀ hρ₀ he hkS hsc_at hρ hr
              hle_n hwext hm₀ hroles hcf hold hpubEntry hclos (fun hsp => Classical.choice (hspSt_ne hsp))
            obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c (hh ▸ hst) hk hv
            exact ⟨CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
        · intro ci hci_f
          have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
          subst hci_eq; rw [hci_f] at hinst_ok
          obtain ⟨hwf_c, hci_w, hpub_c, _, hsafe_c⟩ := checkCallInst_sound sctx hci_f hinst_ok hchk_sc0
            hcodes hpolyCodes hsums hwl hok₀ hρ₀ he hkS hsc_at hρ hr
            hle_n hwext hm₀ hroles hcf hold hpubEntry hclos (fun hsp => Classical.choice (hspSt_ne hsp))
          obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c (hh ▸ hst) hk hv
          exact ⟨hwf_c, hci_w, hpub_c, CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, CallEffects.WorldPreds.fieldOk_ofWorld s.W, hres_h⟩
        · intro sp cb hci_none hsp hcb_f
          have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
          subst hcb_eq
          rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok; rw [hsp] at hpre_ok
          have hcb_ns : ∀ fnSlot recv argTms, na.node.expression = .invoke (.var fnSlot) recv argTms →
              ScopedCallbacks.tmMentionsAny S 0 recv = false ∧ ScopedCallbacks.tmMentionsAnyList S 0 argTms = false := by
            intro fnSlot recv argTms hexpr; rw [hexpr] at hm_b
            simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at hm_b; exact ⟨hm_b.1.2, hm_b.2⟩
          obtain ⟨hwf_b, hpub_b, _, hsafe_cb⟩ := checkCbNode_sound hself_ok hcb_f hpre_ok hcb_ns
            hcodes hsums he hkS hρ hr hle_n hwext hm₀ hroles hcf hold (Classical.choice (hspSt_ne hsp))
          obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_cb (hh ▸ hst) hk hv
          exact ⟨hwf_b, hpub_b, hres_h⟩
      | true =>
        have hite_t_f : ∀ {b : Bool}, (if b = true then some true else none) = some false → False := by
          intro b hb; cases b <;> cases hb
        have hite_opt : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
            (if b = true then x else none) = some y → b = true ∧ x = some y := by
          intro α b x y hb
          cases b with
          | false => simp at hb
          | true => exact ⟨rfl, by simpa using hb⟩
        unfold ScopedCallbacks.checkScopedExpr at hce
        dsimp only at hce
        dsimp only [S] at hm_b
        rw [hm_b] at hce
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
        cases hexpr : na.node.expression with
        | var x => rw [hexpr] at hce; exact absurd hce hite_t_f
        | makeAt cc ns xs =>
          rw [hexpr] at hce; cases cc <;> try cases hce
          rename_i kd rst _; cases kd <;> try cases hce
          cases rst with
          | true => cases hce
          | false => exact absurd hce hite_t_f
        | test tag arg =>
          rw [hexpr] at hce
          cases arg with
          | var x =>
            obtain ⟨hxt, _⟩ := hite_opt hce
            simp only [Bool.and_eq_true] at hxt
            obtain ⟨hxS, htag_safe⟩ := hxt
            obtain ⟨hx_val, _⟩ := hsc_at x (List.contains_iff_mem.mp hxS)
            have hinst_r : instantiate 0 ρ na.node.expression = .test tag (ρ x) := by simp [hexpr, instantiate]
            have hinst_m : instantiate 0 ρm na.node.expression = .test tag (ScopedCallbacks.maskVal (ρ x)) := by
              simp only [hexpr, instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, ρm, ScopedCallbacks.maskScoped, S, hxS]
            have htag_eq := ScopedCallbacks.maskVal_tagHoldsIn (h := s.h) (v := ρ x) htag_safe
            have hstep_r : Step s.h (.test tag (ρ x)) s.h (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) := Step.testV hx_val
            have hstep_m : Step s.h (.test tag (ScopedCallbacks.maskVal (ρ x))) s.h
                (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) := by
              simpa [htag_eq] using Step.testV (h := s.h) (k := tag) (ScopedCallbacks.maskVal_isVal hx_val)
            rw [hinst_r] at hst
            have ⟨hk1, hh_eq, ht'_eq⟩ : k = 1 ∧ h' = s.h ∧ t' = (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) := by
              cases hst with
              | refl => cases hv
              | next hst1 hrest =>
                obtain ⟨rfl, rfl⟩ := Step_det hstep_r hst1
                cases hrest with
                | refl => exact ⟨rfl, rfl, rfl⟩
                | next hst2 _ =>
                  have hbv : isVal (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) = true := by split <;> rfl
                  exact absurd hst2 (value_no_step hbv)
            subst hk1; subst ht'_eq
            obtain ⟨-, hkS, -, _, _, ⟨hj, hn, hx⟩⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums (fun y hy => (hcf_m.2.2.2.1 y hy).2.2)
            have href_m : RefsOk s.W (instantiate 0 ρm na.node.expression) := by
              rw [hinst_m]; intro r hr0; simp [refs] at hr0; exact ScopedCallbacks.maskVal_refsOk (hρ x) r hr0
            have hex := (stepExits_of (hj href_m hρ_m) hn hx).2
            obtain ⟨s', ha, hh, -, hT, -, hF⟩ := (hex 1 h' _ (by rw [hinst_m, hh_eq]; exact Steps.next hstep_m Steps.refl) hk).1 hv
            have hci_none : g.callInsts.find? (·.node == l) = none := by
              cases hf : g.callInsts.find? (·.node == l) with
              | none => rfl | some _ => rw [hf, hexpr] at hci_sc_ok; cases hci_sc_ok
            exact ⟨s', ha.1, hh, hT, hkS, hF,
              (fun _ h => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at h),
              (fun _ h => by rw [hci_none] at h; cases h),
              (fun sp cb _ hsp hcb_f => by
                rw [hsp, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
                unfold PolyCalls.checkCbNode at hself_ok; cases na.st.stepDeriv <;> simp [hexpr] at hself_ok)⟩
          | _ => cases hce
        | invoke fn recv argTms =>
          rw [hexpr] at hce
          cases fn with
          | var fnSlot =>
            cases hci_f_b : (g.callInsts.find? (fun (ci : PolyCalls.CallInst) => ci.node == l)).isSome with
            | true =>
              exfalso
              rw [hci_f_b] at hce; simp only [↓reduceIte] at hce
              obtain ⟨hcond, _⟩ := hite_opt hce
              simp only [Bool.and_eq_true] at hcond
              have hse_poly := hcond.2
              cases hse : na.st.stepEffect with
              | none => rw [hse] at hse_poly; cases hse_poly
              | some se =>
                cases se with
                | ordinary d1 =>
                  rw [hse] at hse_poly; dsimp only at hse_poly
                  cases hsel1 : ExpressionEffects.selectedEffect d1 with
                  | none => rw [hsel1] at hse_poly; cases hse_poly
                  | some eff1 =>
                    rw [hsel1] at hse_poly; simp only [Option.any_some] at hse_poly
                    exact stepChecked_poly_not_ordinary hord hpc_ok hexpr hse hsel1 hse_poly
                | _ => rw [hse] at hse_poly; cases hse_poly
            | false =>
              rw [hci_f_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
              obtain ⟨hcb_some_b, hce_cb⟩ := hite_opt hce
              have hci_none : g.callInsts.find? (·.node == l) = none := by
                cases hf : g.callInsts.find? (·.node == l) with
                | none => rfl | some _ => rw [hf] at hci_f_b; simp at hci_f_b
              cases hsp_cb : g.selfPoly with
              | none => rw [hsp_cb] at hcb_some_b; cases hcb_some_b
              | some sp =>
                rw [hsp_cb] at hcb_some_b; dsimp only at hcb_some_b
                cases hcb_f : sp.cbNodes.find? (fun cn => cn.node == l) with
                | none => rw [hcb_f] at hcb_some_b; cases hcb_some_b
                | some cb =>
                  obtain ⟨hcb_cond, _⟩ := hite_opt hce_cb
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb_cond
                  obtain ⟨⟨⟨⟨hrecv_ns, hargs_ns⟩, _⟩, hder_cond⟩, hse_cond⟩ := hcb_cond
                  cases hder2 : na.st.stepDeriv with
                  | none => rw [hder2] at hder_cond; cases hder_cond
                  | some d2 =>
                    rw [hder2] at hder_cond; simp only [Bool.and_eq_true, beq_iff_eq] at hder_cond
                    obtain ⟨⟨hd2_ty, _⟩, _⟩ := hder_cond
                    cases hse1 : na.st.stepEffect with
                    | none => rw [hse1] at hse_cond; cases hse_cond
                    | some se =>
                      cases se with
                      | ordinary d1 =>
                        rw [hse1] at hse_cond; simp only [Bool.and_eq_true, beq_iff_eq] at hse_cond
                        obtain ⟨hd1_sel, _⟩ := hse_cond
                        obtain ⟨_, hkS, he_j, hk_whole, hO_cb, hpush_cb, _⟩ :=
                          stepChecked_cbCall_ordinary hord hpc_ok hexpr hse1 hd1_sel hS na.wf na.below he na.sums
                        have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
                        subst hcb_eq
                        rw [hsp_cb, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok; rw [hsp_cb] at hpre_ok
                        obtain ⟨hwf_b, hpub_b, _, hsafe_cb0⟩ :=
                          checkCbNode_sound hself_ok hcb_f hpre_ok
                            (fun _ _ _ hx => by rw [hexpr] at hx; injection hx with _ h1 h2; subst h1 h2; exact ⟨hrecv_ns, hargs_ns⟩)
                            hcodes hsums he hkS hρ hr hle_n hwext hm₀ hroles hcf hold (Classical.choice (hspSt_ne hsp_cb))
                        have hsafe_cb := SafePostExcV.consequence_below' (fun _ _ _ _ h => h)
                          (fun k' _ U' u hu => hd2_ty ▸ hu d2 hder2)
                          (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) hsafe_cb0
                        have hsafe_stab := cbCall_stepOut_safePost hexpr he_j hk_whole hρ_m
                          (by simp only [jOf]; exact refsOk_instantiate_maskScoped hr hρ)
                          hO_cb (SafePostExcV.post (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_cb))
                        obtain ⟨U, hUext, hUadm, hUok, hT, hbh, _, _⟩ := safePostExcV_run_post_world s.adm s.ok hsafe_cb hst hk hv
                        have hout_cb : HeapKnowledge.Holds na.st.stepOut ε (push t' ρm) h' :=
                          GraphCode.returnsPost_of_safePost hsafe_stab k h' t' hk hst hv
                        let s' : IndexedHeap := ⟨s.n - k, U, h', Nat.sub_pos_of_lt hk, hUadm, hUok⟩
                        have hadm : Admissible s s' := ⟨Nat.sub_le _ _, hUext⟩
                        refine ⟨s', hadm, rfl, hT, hkS, (hpush_cb s' t' hadm hv hout_cb).1,
                          (fun _ h => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at h),
                          (fun _ h => by rw [hci_none] at h; cases h),
                          (fun sp' cb' _ hsp' hcb' => by
                            cases hsp'; rw [hcb_f] at hcb'; cases hcb'; exact ⟨hwf_b, hpub_b, hbh⟩)⟩
                      | _ => rw [hse1] at hse_cond; cases hse_cond
          | _ => cases hce
        | _ => rw [hexpr] at hce; cases hce
    · cases hci_f : g.callInsts.find? (·.node == l) with
      | none =>
        rw [hci_f] at hinst_ok; dsimp only at hinst_ok
        rw [hdrv] at hinst_ok; dsimp only at hinst_ok
        rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
        rw [hpe_p] at hinst_ok; cases hinst_ok
      | some ci =>
        have hexpr_inv : ∃ fnSlot recv argTms, na.node.expression = .invoke (.var fnSlot) recv argTms := by
          cases hx : na.node.expression with
          | invoke fn recv argTms =>
            cases fn with
            | var fnSlot => exact ⟨fnSlot, recv, argTms, rfl⟩
            | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
          | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
        obtain ⟨fnSlot, recv, argTms, hexpr⟩ := hexpr_inv
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq; rw [hci_f] at hinst_ok
        obtain ⟨hwf_c, hci_w, hpub_c, _, hsafe_c⟩ := checkCallInst_sound sctx hci_f hinst_ok hchk_sc0
          hcodes hpolyCodes hsums hwl hok₀ hρ₀ he hkS hsc_at hρ hr
          hle_n hwext hm₀ hroles hcf hold hpubEntry hclos (fun hsp => Classical.choice (hspSt_ne hsp))
        obtain ⟨U, hUext, hUadm, hUok, hT, hres_h, _, hens_c⟩ := safePostExcV_run_post_world s.adm s.ok hsafe_c hst hk hv
        have hk_pos : 0 < k := by
          generalize ht_e : instantiate 0 ρ na.node.expression = t_e at hst
          cases hst with
          | refl => rw [← ht_e, hexpr] at hv; simp [instantiate, isVal] at hv
          | next _ _ => exact Nat.succ_pos _
        let s' : IndexedHeap := ⟨s.n - k, U, h', Nat.sub_pos_of_lt hk, hUadm, hUok⟩
        have hadm : Admissible s s' := ⟨Nat.sub_le _ _, hUext⟩
        have hF := (hpush_poly s' t' hadm hv (fun _ h => by rw [hexpr] at h; cases h)
          (fun _ _ h => by rw [hexpr] at h; cases h)
          (hord_holds t' h' (hens_c (by omega) (Nat.sub_pos_of_lt hk) hUadm hUok drv eff_p hdrv hsel_p))).1
        refine ⟨s', hadm, rfl, hT, hkS, hF,
          fun sp_ex hex_s => by
            simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex_s; subst hex_s
            exact ⟨CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩,
          fun ci' hci' => by
            cases hci'
            exact ⟨hwf_c, hci_w, hpub_c, CallEffects.WorldPreds.ofWorld s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, CallEffects.WorldPreds.fieldOk_ofWorld s.W, hres_h⟩,
          fun _ _ hc _ _ => by cases hc⟩
    · -- `isScopedMake` has `resScoped = true`, contradicting `resScoped = false`!
      exact absurd (checkScopedExpr_of_isScopedMake hmk_step (heff_mk ▸ hce)) (by decide)
  obtain ⟨s', hadm, hh, hT, hkS, hF, hsp_ex, hci_sp, hcb_sp⟩ := hret_step
  obtain ⟨start, argName, yields, debugNode, answers, hr'⟩ := hrc hret
  have he' := envOk_admissible hadm he
  have he_push : EnvOk G (na.c.type :: na.c.context) (push t' ρm) s'.n s'.W := he'.push hT
  have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
  have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
    htbP na.node (List.mem_of_getElem? na.hP)
  have hsteps : Steps k s.h (instantiate 0 ρ na.node.expression) s'.h t' := hh ▸ hst
  have hinert_v : LocalConfinement.inertTy G na.c.type = true → TolerantFrames.Reach.Inert TolerantFrames.Reach.allC t' :=
    fun hi => LocalConfinement.inertTy_sound hi hT
  have hCallKeep_gen : LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      Confinement.OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) := by
    intro hcc
    cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
    | true =>
      dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hconfDisj
      rw [hconfDisj.1.1.1] at hcc; cases hcc
    | false =>
      have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
      unfold LocalConfinement.confinedCallNormal at hcc
      cases hd : na.st.stepDeriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc; simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρm (ProgramCertificates.claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρm (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρm (ProgramCertificates.claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h t' hk (hinst_eq.symm ▸ hsteps) hv
          have hcf_call : (∀ m, m < s.h.length → ¬ Priv m → s'.h[m]? = s.h[m]?) ∧
              Confinement.OwnedArrays s'.h ρm (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) := by
            rcases Bool.or_eq_true_iff.mp hfc with hfr | hsp
            · have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
              exact LocalConfinement.frameConfined_sound hfr hpf s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
            · cases hcs : PromiseCalls.callerSpec eff na.node.expression with
              | none => rw [hcs] at hsp; cases hsp
              | some sp =>
                rw [hcs] at hsp
                simp only [Option.any_some, LocalConfinement.specConfined] at hsp
                cases hconv : LocalConfinement.specToFootprint sp with
                | none => rw [hconv] at hsp; cases hsp
                | some Φ =>
                  rw [hconv] at hsp
                  have hholds := PromiseCalls.callerSpec_holds hcs hcp
                  exact LocalConfinement.frameConfined_sound hsp (LocalConfinement.specToFootprint_post hconv hholds) s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
          refine ⟨hcf_call.1, fun x hx => ?_⟩
          have hmx : ρm x = ρ x := ScopedCallbacks.maskScoped_not_mem (hS_arr x hx)
          exact ⟨fun loc hloc => (hcf_call.2 x hx).1 loc (hmx ▸ hloc),
                 fun loc hloc => (hcf_call.2 x hx).2.1 loc (hmx ▸ hloc),
                 hmx ▸ (hcf_call.2 x hx).2.2⟩
  have hFreshArr_gen : LocalConfinement.freshArrCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      Confinement.OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
      (∀ loc, HeapKnowledge.elementsOf t' = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, some loc ∈ Footprints.spineCells s'.h t' → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      Footprints.NoNonIndexOwnFields t' := by
    intro hfa
    cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
    | true =>
      dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hconfDisj
      have hcc_f := hconfDisj.1.1.1
      unfold LocalConfinement.freshArrCallNormal at hfa
      unfold LocalConfinement.confinedCallNormal at hcc_f
      cases hd : na.st.stepDeriv with
      | none => rw [hd] at hfa; cases hfa
      | some d =>
        rw [hd] at hfa hcc_f; dsimp only at hcc_f; simp only [Bool.and_eq_true] at hfa
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfa; cases hfa.2
        | some eff =>
          rw [heff] at hfa hcc_f; simp only [Bool.and_eq_true] at hfa
          simp [hfa.1.1, hfa.1.2, hfa.2.1] at hcc_f
    | false =>
      have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
      unfold LocalConfinement.freshArrCallNormal at hfa
      cases hd : na.st.stepDeriv with
      | none => rw [hd] at hfa; cases hfa
      | some d =>
        rw [hd] at hfa; simp only [Bool.and_eq_true] at hfa
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hfa
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc; simp only [Bool.and_eq_true] at hfc
          obtain ⟨hfc, hfr⟩ := hfc
          simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρm (ProgramCertificates.claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρm (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρm (ProgramCertificates.claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact hinst_eq.symm ▸ hr)
                (fun x hx => (hcf_m.2.2.2.1 x hx).2.2)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h t' hk (hinst_eq.symm ▸ hsteps) hv
          have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          have hcf_call := LocalConfinement.frameConfined_sound hfc hpf s.ok s'.ok hcf_m.2.2.1 hcf_m.2.2.2.1 hρ_m (RootsOk.admissible hadm hρ_m)
          obtain ⟨hel_v, hcells_v, hclean_v⟩ := LocalConfinement.freshArrResult_owned hfr hsafe (hinst_eq.symm ▸ hsteps) hv hk
          refine ⟨hcf_call.1, fun x hx => ?_, hel_v, hcells_v, hclean_v⟩
          have hmx : ρm x = ρ x := ScopedCallbacks.maskScoped_not_mem (hS_arr x hx)
          exact ⟨fun loc hloc => (hcf_call.2 x hx).1 loc (hmx ▸ hloc),
                 fun loc hloc => (hcf_call.2 x hx).2.1 loc (hmx ▸ hloc),
                 hmx ▸ (hcf_call.2 x hx).2.2⟩
  have hNoPrivLeak_gen : LocalConfinement.noPrivLeakCall G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
      Confinement.ClosedOut s'.h Priv := by
    intro hnplc
    cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
    | true =>
      dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hconfDisj
      rw [hconfDisj.2.2] at hnplc; cases hnplc
    | false =>
      have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
      exact LocalConfinement.noPrivLeakCall_sound hnplc hcodes hsums he hkS
        (fun loc hp => (hcf_m.1 loc hp).2) hcf_m.2.1 (hwl ▸ hcf_m.2.2.2.2.2.1)
        hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hk
  obtain ⟨hfr_cf, hout_cf, _, _, _, _, _⟩ :=
    LocalConfinement.checkNode_sound_normal_with_gen hchk_conf hwl hρ_val_lt hscoped_ρ hinert_v
      hρ hρ' hm₀ htb hcf hv hsteps hCallKeep_gen
      (fun _ sp_ex hsp => by obtain ⟨modLoc, _, hholds⟩ := hsp_ex sp_ex hsp; exact ⟨modLoc, hholds⟩)
      hFreshArr_gen hNoPrivLeak_gen
  have hK : framedK (ε := ε) (HeapExpressionRules.framedReadContext G na.c.context) (HeapExpressionRules.directTypeSpineQuery G na.c.context) (framedFOf fr) (framedSOf fr) l na.st.stepK (push t' ρm) s'.h := by
    intro hFl
    unfold framedFOf at hFl
    cases hfa : SinglePass.framedAt fr l with
    | none => rw [hfa] at hFl; cases hFl
    | some Ss =>
      have hsupp : ∀ fs ∈ framedSOf fr l, fs.SupportedIn na.st.stepK ρm s.h s'.h := by
        intro fs hSmem
        simp only [framedSOf, hfa, Option.getD_some] at hSmem
        rcases framedAt_combined hfa fs hSmem with
            ⟨hmem_fr, rfl⟩ | ⟨w0, hmem_out, rfl⟩ | ⟨sp0, hmem_mod, hne, rfl⟩ |
            ⟨ci0, hci_find, hci_s⟩ | ⟨sp0, cb0, hci_none, hsp0, hcb_find, rfl⟩ |
            ⟨sp0, spMod, hci_none, hsp0, hcb_none, hmem_mod, rfl⟩
        · exact supported_maskScoped (hfr_cf hmem_fr)
        · intro T hT; exact supported_maskScoped (hout_cf w0 hmem_out na.st.stepK T hT)
        · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
          | true =>
            dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              List.all_eq_true, bne_iff_ne] at hconfDisj
            exact absurd rfl (hconfDisj.1.2 (l, sp0) hmem_mod)
          | false =>
            have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
            have hmod_m := LocalConfinement.checkNode_sound_directPublic_mod hchk_conf hcodes hsums hok₀ hle_n hwext he
              hρ_m hkS hroles ⟨Priv, hcf_m⟩ hold_m hdir_m (LocalConfinement.modClosureAt_empty (hmcl_empty l))
              hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hk
            exact hmod_m sp0 hmem_mod hne
        · obtain ⟨hwf_c, hci_w, hpub_c, modLoc, hmod_c, hwp_c, hsp_c⟩ := hci_sp ci0 hci_find
          rw [hci_find] at hci_sp_sc
          have hsp_cm := (specMentionsNone_holds_maskScoped hci_sp_sc _ _ _).mpr hsp_c
          rcases hci_s with rfl | ⟨hpo, rfl⟩
          · exact modSpec_supportedIn_of_holds hwf_c hsp_cm hmod_c hwp_c hpub_c hkS hρ_m hcf_m hold_m
          · rw [hci_w, ← hwl]; exact outside_supportedIn_of_privOwned hpo hsp_cm hcf_m na.st.stepK
        · obtain ⟨hwf_b, hpub_b, hsp_b⟩ := hcb_sp sp0 cb0 hci_none hsp0 hcb_find
          rw [hsp0] at hcb_sp_sc; dsimp only at hcb_sp_sc; rw [hcb_find] at hcb_sp_sc
          have hcb_ns_sp : ScopedCallbacks.specMentionsNone S cb0.boundAtNode = true := by
            rw [hsp0, hci_none] at hself_ok; dsimp only at hself_ok; rw [hcb_find] at hself_ok
            unfold PolyCalls.checkCbNode at hself_ok
            cases hder : na.st.stepDeriv with
            | none => rw [hder] at hself_ok; cases hself_ok
            | some d =>
              rw [hder] at hself_ok
              cases hx : na.node.expression with
              | invoke fn _ _ =>
                cases fn with
                | var _ =>
                  rw [hx] at hself_ok; dsimp only at hself_ok; simp only [Bool.and_eq_true] at hself_ok
                  have hrest := hself_ok.2
                  cases h1 : sp0.cbEntrySlots.find? (·.1 == cb0.cbVar) <;> rw [h1] at hrest
                  · cases hrest
                  cases h2 : sp0.pe.bounds[cb0.cbVar]? <;> rw [h2] at hrest
                  · cases hrest
                  rename_i B_e; simp only [Bool.and_eq_true, beq_iff_eq] at hrest
                  have hmap := hrest.1.1.1.2
                  have hcb_eq : cb0.node = l := by simpa using List.find?_some hcb_find
                  rw [hcb_eq] at hmap; dsimp only at hcb_sp_sc; rw [h2] at hcb_sp_sc; simp only [Option.bind_some, hmap] at hcb_sp_sc
                  exact hcb_sp_sc
                | _ => rw [hx] at hself_ok; cases hself_ok
              | _ => rw [hx] at hself_ok; cases hself_ok
          have hsp_bm := (specMentionsNone_holds_maskScoped hcb_ns_sp _ _ _).mpr hsp_b
          exact modSpec_supportedIn_of_holds hwf_b hsp_bm (fun _ _ => rfl) (worldPreds_fieldOk_of_roles_eq hok₀ hroles) hpub_b hkS hρ_m hcf_m hold_m
        · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
          | true =>
            dsimp only [S] at hm_b; rw [hm_b] at hconfDisj
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              List.all_eq_true, bne_iff_ne] at hconfDisj
            exact absurd rfl (hconfDisj.1.2 (l, spMod) hmem_mod)
          | false =>
            have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
            have hnp0 : sp0.nParams ≤ inputs.length := by
              rw [hsp0] at hsp_nparams; exact of_decide_eq_true hsp_nparams
            let hst0 : SelfPolyState (hsp0 ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp0)
            have hkept_m : ∀ x acc loc, (x, acc) ∈ sp0.keptPublicReachesAt conf l →
                CallEffects.reachMem acc ρm s.h x loc = true → ModuleOwnership.OldPublic W₀ ε.heap loc := by
              intro x acc loc hmem_kr hrm_m
              have hk_sp := PolyCalls.SelfPoly.keptPublicReachesAt_sound hmem_kr
              have hk_in := PolyCalls.isKeptPublicReach_mono_nEntry hnp0 hk_sp
              exact interleaved_keptReach_oldPublic hok₀ hρ₀ (hpubEntry sp0 hsp0) hst0.links hst0.interleaved hk_in
                (reachMem_maskScoped_imp hrm_m)
            have hmod_m := checkNode_sound_directPublic_mod_kept hchk_conf hcodes hsums hok₀ hle_n hwext he
              hρ_m hkS hroles ⟨Priv, hcf_m⟩ hold_m hdir_m (LocalConfinement.modClosureAt_empty (hmcl_empty l))
              hkept_m hv (hinst_eq.symm ▸ hr) (hinst_eq.symm ▸ hsteps) hk
            exact hmod_m spMod hmem_mod
      exact framedKept_holds (HeapExpressionRules.framedReadContext_holds he hρ_m hadm) hkS s.ok hρ_m hsupp
        (HeapExpressionRules.directTypeSpineQuery_sound_or_eq he s.ok hρ_m hsteps hk)
  have hF_kept : StateHolds G ⟨na.st.result :: na.entry.names,
      (SinglePass.keptStep (HeapExpressionRules.framedReadContext G na.c.context)
        (HeapExpressionRules.directTypeSpineQuery G na.c.context)
        (SinglePass.framedAt fr l) na.entry na.st).store, na.entry.fresh⟩
      (w.implies l) startNames ε (push t' ρm) m s' :=
    stateHolds_keep hF (keptHolds_of_framedK hK)
  rcases returnCheck_ensures hr' with hnil | hempty | hctxe | hc
  · subst hnil; intro F hF'; cases hF'
  · exact (ExpressionEffects.emptyType_sound hempty hT).elim
  · obtain ⟨A, hA, hnil⟩ := List.any_eq_true.mp hctxe
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    exact (ExpressionEffects.emptyType_sound hnil (he'.2 i A hi)).elim
  · rw [← hh]
    exact pass_return_ensures hF_kept he' passTracked_names hc

/-- Unpack `checkWalkEffectSpec` with `extraSpec` at a visited node. -/
private theorem checkNode_of_walkEffectSpec_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {es : EffectSpecCheck.Goal} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec}
    (h : SinglePass.checkWalkEffectSpec G I codes sums P claims start es w extraSpec = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    es.spec.wf = true ∧
    EffectSpecCheck.checkStartEntry es.table start es.confined = true ∧
    ∃ cl, claims[l]? = some cl ∧
      EffectSpecCheck.checkNode G I codes sums es.spec es.onThrow es.freshRegion es.table l
        node cl st.stepK st.stepDeriv (fun _ => false) (extraSpec l) (freshObj := es.freshObj) (freshArrFields := es.freshArrFields)
        (extraInert := SinglePass.entrySlotInert (lw.entry.getD { names := [] })) = true := by
  simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at h
  obtain ⟨⟨hwf, hstart⟩, hall⟩ := h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have h1 := List.all_eq_true.mp hall l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at h1
  cases hcl : claims[l]? with
  | none => rw [hcl] at h1; cases h1
  | some cl =>
    rw [hcl] at h1
    exact ⟨hwf, hstart, cl, rfl, h1⟩

/-- `NodesCheckedV` for checked closed `EffectSpec` + world-monotone `PlainFreshAt`
on a polymorphic caller (`g.selfPoly = none`). -/
private theorem effectSpecCheckedV_poly {k₀ : Nat} {G : NormalGraph ι} {images images_es : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {stepOf : Nat → Option (Stepped ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {es : EffectSpecCheck.Goal}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam}
    (hnone : g.selfPoly = none)
    (hpc_ok : (∃ cbPosts, pc = .ordinary cbPosts) ∨ ∃ body ord, pc = .qualified body ord)
    (hwf : es.spec.wf = true)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hsums_es : SummariesSound G images_es sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ ε.env)
    (hwalk : NodesCheckedPolyPF images_es codes sums P claims stepOf g
      (polyPreA G w startNames W₀ inputs [] .nul ε ctx stated g conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) (by rw [hnone]; exact PUnit.unit))
      (excOf G) Tres (fun _ => True) (fun _ => True) ε.heap.length)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true (conf.at l).ownedArr,
      claims[l]? = some r.c ∧
      stepOf l = some r.st ∧
      PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
      ScopedCallbacks.checkGoalScopedNode G images codes sums claims polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv r.st.stepEffect = true ∧
      EffectSpecCheck.checkNode G images_es codes sums es.spec es.onThrow es.freshRegion es.table l
        r.node r.c r.st.stepK r.st.stepDeriv (fun _ => false) (g.extraCallSpecAt l) (freshObj := es.freshObj) (freshArrFields := es.freshArrFields)
        (extraInert := SinglePass.entrySlotInert r.entry) = true) :
    NodesCheckedV P
      (fun l ρ m s =>
        polyPreA G w startNames W₀ inputs [] .nul ε ctx stated g conf
          (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) (by rw [hnone]; exact PUnit.unit) l ρ m s ∧
        EffectSpecCheck.RolesPreserved W₀ s.W ∧
        RootsOk s.W ρ ∧
        EffectSpecCheck.SpecAt es.spec W₀ es.table ε.env ε.heap l ρ s.h ∧
        EffectSpecCheck.PlainFreshAt s.W es.table l ρ s.h)
      (excOf G) Tres
      (fun _ V h' v => es.spec.Holds (CallEffects.WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
        (es.freshRegion = true → ModuleOwnership.PlainFreshRegionAt V ε.heap.length h' v) ∧
        (es.freshObj = true → ModuleOwnership.PlainFreshObjectAt V ε.heap.length v) ∧
        (es.freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt V ε.heap.length h' v))
      (fun _ _ h' _ => es.onThrow = true → es.spec.Holds (CallEffects.WorldPreds.ofWorld W₀) ε.env ε.heap h')
      ε.heap.length := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let sctx0 : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs [] .nul sp :=
    by rw [hnone]; exact PUnit.unit
  have hρ_nil : RootsOk W₀ (envOf [] .nul) := fun _ r hr => by simp [envOf, refs] at hr
  intro l ρ s ⟨hpolyA, hroles, hρ_inv, hsat, hpf⟩
  obtain ⟨node0, hP0, hck0⟩ := hwalk l ρ s hpolyA
  obtain ⟨⟨hp, _⟩, hsc_at, ⟨hle_n, hwext⟩, hm₀, hroles_w, hold, _, hclos, Priv, hcf, _⟩ := hpolyA
  let S := g.scopedSlots.at l
  let ρm := ScopedCallbacks.maskScoped S ρ
  obtain ⟨na, hcl, hst_of, hchk_goal, hchk_sc, hchk_es⟩ := hacc l hp.1.1.1
  have hnode_eq : node0 = na.node := by
    have h1 := na.hP; rw [hP0] at h1; exact Option.some.inj h1
  subst hnode_eq
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρm ε.heap.length s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρm s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  have hρ_val_lt : ∀ i, i < na.c.context.length → isVal (ρ i) = true := by
    intro i hi
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).1
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]; exact ObjectMerge.meaning_isVal (he.2 i _ (List.getElem?_eq_getElem hi))
  have hscoped_ρ : ∀ i, Scoped 0 (ρ i) := by
    intro i
    by_cases hmem : i ∈ S
    · exact (hsc_at i hmem).2
    · have hmeq : ρm i = ρ i := by
        simp [ρm, ScopedCallbacks.maskScoped, hmem]
      rw [← hmeq]; exact he.1 i
  refine ⟨na.node, na.hP, fun href hρ => ?_⟩
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  have hinst_ok := hchk_goal.2.1
  have hchk_sc0 := hchk_sc
  simp only [ScopedCallbacks.checkGoalScopedNode, Bool.and_eq_true] at hchk_sc
  obtain ⟨⟨⟨hne_ok, _⟩, _⟩, hci_sc_ok⟩ := hchk_sc
  unfold ScopedCallbacks.checkScopedNode at hne_ok
  dsimp only at hne_ok
  have ⟨hS_lt, hS_arr_b, resScoped, hce⟩ : (∀ x ∈ S, x < na.c.context.length) ∧
      ((conf.at l).ownedArr.all fun x => !S.contains x) = true ∧
      ∃ resScoped, ScopedCallbacks.checkScopedExpr G g l na.c na.node na.st.stepDeriv na.st.stepEffect = some resScoped := by
    have hne_parts : ∀ {b1 b2 : Bool}, (if b1 then false else b2) = true → b1 = false ∧ b2 = true := by
      intro b1 b2 hb
      cases b1 with
      | false => exact ⟨rfl, by simpa using hb⟩
      | true => simp at hb
    obtain ⟨hbad, hcont_ne⟩ := hne_parts hne_ok
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hbad
    refine ⟨by simpa [List.all_eq_true, decide_eq_true_eq] using hbad.1.1.1.1.1.1, hbad.1.1.1.1.2, ?_⟩
    cases hce : ScopedCallbacks.checkScopedExpr G g l na.c na.node na.st.stepDeriv na.st.stepEffect with
    | none => rw [hce] at hcont_ne; cases hcont_ne
    | some rs => exact ⟨rs, rfl⟩
  have hclean_m : ∀ x ∈ (conf.at l).ownedArr, Footprints.NoNonIndexOwnFields (ρm x) := fun x hx => by
    have hns : S.contains x = false := by simpa using List.all_eq_true.mp hS_arr_b x hx
    have hmeq : ρm x = ρ x := ScopedCallbacks.maskScoped_not_mem hns
    rw [hmeq]; exact (hcf.2.2.2.1 x hx).2.2
  have hite_opt : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
      (if b = true then x else none) = some y → b = true ∧ x = some y := by
    intro α b x y hb
    cases b with
    | false => simp at hb
    | true => exact ⟨rfl, by simpa using hb⟩
  have hρ_m : RootsOk s.W ρm := ScopedCallbacks.rootsOk_maskScoped hρ
  have hnonPure_normal : g.extraCallSpecAt l = none →
      (Purity.inspectTerm na.node.expression && checkScope na.c.context.length na.node.expression) = false →
      instantiate 0 ρm na.node.expression = instantiate 0 ρ na.node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G na.c.context na.st.stepK na.node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G na.c.context na.node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G na.c.context na.node.expression = some (i, δ) → ρm i = ρ i) := by
    intro hex_none hnp
    have hnot_m : ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false := by
      cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
      | false => rfl
      | true =>
        exfalso
        unfold ScopedCallbacks.checkScopedExpr at hce
        dsimp only at hce; dsimp only [S] at hm_b
        rw [hm_b] at hce
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
        cases hx : na.node.expression with
        | var x =>
          rw [hx] at hce
          obtain ⟨hxS, _⟩ := hite_opt hce
          have hlt : x < na.c.context.length := hS_lt x (List.contains_iff_mem.mp hxS)
          simp [hx, Purity.inspectTerm, checkScope, hlt] at hnp
        | test tag arg =>
          rw [hx] at hce
          cases arg with
          | var x =>
            obtain ⟨hxt, _⟩ := hite_opt hce
            simp only [Bool.and_eq_true] at hxt
            have hlt : x < na.c.context.length := hS_lt x (List.contains_iff_mem.mp hxt.1)
            simp [hx, Purity.inspectTerm, checkScope, hlt] at hnp
          | _ => cases hce
        | invoke fn recv argTms =>
          rw [hx] at hce
          cases fn with
          | var fnSlot =>
            cases hci_is : (g.callInsts.find? (fun (ci : PolyCalls.CallInst) => ci.node == l)).isSome with
            | true =>
              cases hci_f : g.callInsts.find? (·.node == l) with
              | none => rw [hci_f] at hci_is; cases hci_is
              | some _ => simp [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex_none
            | false =>
              rw [hci_is] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
              rw [hnone] at hce; simp at hce
          | _ => cases hce
        | makeAt cc ns xs =>
          rw [hx] at hce
          cases cc with
          | graph _ _ _ _ _ kd rst _ =>
            cases kd with
            | call =>
              cases rst with
              | true => cases hce
              | false =>
                obtain ⟨hmk_se, _⟩ := hite_opt hce
                simp only [Bool.and_eq_true] at hmk_se
                have hmk := hmk_se.2
                unfold PolyCalls.isScopedMake at hmk
                simp only [hx, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hmk
                have hxs_insp : xs.all Purity.inspectTerm = true :=
                  List.all_eq_true.mpr fun y hy => by
                    rcases (by simpa [beq_iff_eq] using hmk.1.1.2 y hy : y = .nul ∨ y = .undef) with rfl | rfl <;> rfl
                have hsc_e : checkScope na.c.context.length na.node.expression = true := by
                  rw [hx]; exact hmk.1.2
                rw [hx] at hnp hsc_e
                simp only [Purity.inspect_makeAt_iff, hxs_insp, hsc_e, Bool.and_self] at hnp
                cases hnp
            | _ => cases hce
          | _ => cases hce
        | _ => rw [hx] at hce; cases hce
    refine ⟨instantiate_maskScoped_of_not_mentions (ρ := ρ) hnot_m, ?_, ?_, ?_⟩
    · intro i hdw
      unfold ExpressionEffects.denseWriteSlot at hdw
      split at hdw
      · simp only [Option.map_eq_some_iff] at hdw
        obtain ⟨⟨f0, i0, j0, k0⟩, hev, rfl⟩ := hdw
        have hx := ExpressionEffects.elemVarWriteSlots_eq hev
        rw [hx] at hnot_m
        simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff, Nat.sub_zero,
          Nat.zero_le, decide_true, Bool.true_and] at hnot_m
        exact ScopedCallbacks.maskScoped_not_mem hnot_m.1
      · cases hdw
    · intro i f hfw
      unfold ExpressionEffects.fieldWriteStep at hfw
      cases hws : HeapExpressionRules.writeSlots na.node.expression with
      | none => rw [hws] at hfw; cases hfw
      | some p =>
        obtain ⟨f0, i0, k0⟩ := p
        rw [hws] at hfw; dsimp only at hfw
        obtain ⟨_, hfw2⟩ := hite_opt hfw
        cases hfw2
        have hx : na.node.expression = .writeAt f (.var i) (.var k0) := by
          unfold HeapExpressionRules.writeSlots at hws
          cases he : na.node.expression with
          | writeAt fk e1 e2 =>
            rw [he] at hws; cases e1 with
            | var vi =>
              cases e2 with
              | var vk => simp at hws; obtain ⟨rfl, rfl, rfl⟩ := hws; rfl
              | _ => simp at hws
            | _ => simp at hws
          | _ => rw [he] at hws; simp at hws
        rw [hx] at hnot_m
        simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff, Nat.sub_zero,
          Nat.zero_le, decide_true, Bool.true_and] at hnot_m
        exact ScopedCallbacks.maskScoped_not_mem hnot_m.1
    · intro i δ hew
      rcases ExpressionEffects.elemWriteStep_cases hew with ⟨_, _, _, hx, _⟩ | ⟨_, _, _, _, _, hx, _⟩
      · rw [hx] at hnot_m
        simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff, Nat.sub_zero,
          Nat.zero_le, decide_true, Bool.true_and] at hnot_m
        exact ScopedCallbacks.maskScoped_not_mem hnot_m.1
      · rw [hx] at hnot_m
        simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff, Nat.sub_zero,
          Nat.zero_le, decide_true, Bool.true_and] at hnot_m
        exact ScopedCallbacks.maskScoped_not_mem hnot_m.1
  have hnonPure_handler : g.extraCallSpecAt l = none →
      (Purity.inspectTerm na.node.expression && checkScope na.c.context.length na.node.expression) = false →
      EffectSpecCheck.isPureThrow na.c.context.length na.node.expression = false →
      instantiate 0 ρm na.node.expression = instantiate 0 ρ na.node.expression :=
    fun hex_none hnp _ => (hnonPure_normal hex_none hnp).1
  have hstep_info :
      ∃ (hkS : HeapKnowledge.Holds na.st.stepK ε ρm s.h)
        (hsafe : Safe (excOf G) (fun k U v => meaning G na.c.type k U (if resScoped then ScopedCallbacks.maskVal v else v))
          s.n s.W s.h (instantiate 0 ρ na.node.expression)),
      ∀ (j : Nat) (h' : Heap) (v : Val), isVal v = true →
        Steps j s.h (instantiate 0 ρ na.node.expression) h' v → j < s.n →
        ∀ csp, g.extraCallSpecAt l = some csp → csp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h' := by
    rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
        hord | ⟨_, hkS, ⟨drv, eff_p, hdrv, hsel_p, hpe_p, _⟩⟩ | ⟨_, hkS, hmk_step, _, _, _, heff_mk, _, _, _⟩
    · cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
      | false =>
        have hres_f : resScoped = false := by
          unfold ScopedCallbacks.checkScopedExpr at hce
          dsimp only at hce
          dsimp only [S] at hm_b; rw [hm_b] at hce
          simp only [Bool.not_false, ↓reduceIte] at hce
          cases hmk_b : (g.scopedMkNodes.find? (fun p => p.1 == l)).isSome with
          | true =>
            rw [hmk_b] at hce; simp only [↓reduceIte] at hce
            obtain ⟨hmk_se, _⟩ := hite_opt hce
            simp only [Bool.and_eq_true] at hmk_se
            exfalso
            rcases hord with ⟨_, hcp, _⟩ | ⟨_, effect, _, hacc_o, _⟩
            · cases hx : na.node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk_se
              simp [copiedOf, hx] at hcp
            · rcases hacc_o with h1 | ⟨_, _, _, h1⟩
              · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                · rw [hef] at hmk_se; simp at hmk_se
                · cases hf
                · rw [hef] at hmk_se; simp at hmk_se
              · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                · rw [hef] at hmk_se; simp at hmk_se
                · cases hf
                · rw [hef] at hmk_se; simp at hmk_se
          | false =>
            rw [hmk_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
            obtain ⟨_, hres⟩ := hite_opt hce
            cases hres; rfl
        have hinst_eq := instantiate_maskScoped_of_not_mentions (ρ := ρ) hm_b
        obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums hclean_m
        refine ⟨hkS, ?_, fun j h' v hv hsteps hjn csp hcsp => ?_⟩
        · rw [hres_f, ← hinst_eq]
          exact SafePostW.erase (SafePostExc.post (hparts.1 (hinst_eq.symm ▸ href) hρ_m))
        · simp only [PolyCalls.Goal.extraCallSpecAt] at hcsp
          cases hci_f : g.callInsts.find? (·.node == l) with
          | none => rw [hci_f] at hcsp; cases hcsp
          | some ci =>
            rw [hci_f] at hcsp hinst_ok; simp only [Option.map_some, Option.some.injEq] at hcsp; subst hcsp
            have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
            subst hci_eq
            obtain ⟨_, _, _, _, hsafe_c⟩ := checkCallInst_sound sctx0 hci_f hinst_ok hchk_sc0
              hcodes hpolyCodes hsums hwl hok₀ hρ_nil he hkS hsc_at hρ href
              hle_n hwext hm₀ hroles_w hcf hold (fun _ hsp => by rw [hnone] at hsp; cases hsp) hclos (fun hsp => by rw [hnone] at hsp; cases hsp)
            obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c hsteps hjn hv
            exact hres_h
      | true =>
        obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts_clean hord hS na.wf na.below na.width he hcodes na.sums hclean_m
        unfold ScopedCallbacks.checkScopedExpr at hce
        dsimp only at hce
        dsimp only [S] at hm_b
        rw [hm_b] at hce
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
        cases hx : na.node.expression with
        | var x =>
          rw [hx] at hce
          obtain ⟨hxS, hres_eq⟩ := hite_opt hce
          cases hres_eq
          obtain ⟨hx_val, _⟩ := hsc_at x (List.contains_iff_mem.mp hxS)
          have hinst_r : instantiate 0 ρ na.node.expression = ρ x := by simp [hx, instantiate]
          have hinst_m : instantiate 0 ρm na.node.expression = ScopedCallbacks.maskVal (ρ x) := by
            simp only [hx, instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, ρm, ScopedCallbacks.maskScoped, S, hxS]
          have href_m : RefsOk s.W (instantiate 0 ρm na.node.expression) := by
            rw [hinst_m]; exact ScopedCallbacks.maskVal_refsOk (hρ x)
          have hci_none : g.callInsts.find? (·.node == l) = none := by
            cases hf : g.callInsts.find? (·.node == l) with
            | none => rfl | some _ => rw [hf, hx] at hci_sc_ok; cases hci_sc_ok
          refine ⟨hkS, ?_, fun _ _ _ _ _ _ _ h => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at h⟩
          simp only [instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte]
          rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
          cases sn with
          | zero => exact hρ x
          | succ n' =>
            have hT_m := safe_value_mem (ScopedCallbacks.maskVal_isVal hx_val)
              (hinst_m ▸ SafePostW.erase (SafePostExc.post (hparts.1 href_m hρ_m)))
            exact value_safe _ (n' + 1) sW sh (ρ x) hx_val hT_m (hρ x)
        | test tag arg =>
          rw [hx] at hce
          cases arg with
          | var x =>
            obtain ⟨hxt, hres_eq⟩ := hite_opt hce
            cases hres_eq
            simp only [Bool.and_eq_true] at hxt
            obtain ⟨hxS, htag_safe⟩ := hxt
            obtain ⟨hx_val, _⟩ := hsc_at x (List.contains_iff_mem.mp hxS)
            have hinst_r : instantiate 0 ρ na.node.expression = .test tag (ρ x) := by simp [hx, instantiate]
            have hinst_m : instantiate 0 ρm na.node.expression = .test tag (ScopedCallbacks.maskVal (ρ x)) := by
              simp only [hx, instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte, ρm, ScopedCallbacks.maskScoped, S, hxS]
            have href_m : RefsOk s.W (instantiate 0 ρm na.node.expression) := by
              rw [hinst_m]; intro r hr0; simp [refs] at hr0; exact ScopedCallbacks.maskVal_refsOk (hρ x) r hr0
            have hsm := SafePostW.erase (SafePostExc.post (hparts.1 href_m hρ_m))
            have htag_eq := ScopedCallbacks.maskVal_tagHoldsIn (h := s.h) (v := ρ x) htag_safe
            have hstep_r : Step s.h (.test tag (ρ x)) s.h (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) := Step.testV hx_val
            have hstep_m : Step s.h (.test tag (ScopedCallbacks.maskVal (ρ x))) s.h
                (if tagHoldsIn s.h tag (ρ x) then .tru else .fls) := by
              simpa [htag_eq] using Step.testV (h := s.h) (k := tag) (ScopedCallbacks.maskVal_isVal hx_val)
            have hci_none : g.callInsts.find? (·.node == l) = none := by
              cases hf : g.callInsts.find? (·.node == l) with
              | none => rfl | some _ => rw [hf, hx] at hci_sc_ok; cases hci_sc_ok
            refine ⟨hkS, ?_, fun _ _ _ _ _ _ _ h => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at h⟩
            simp only [instantiate, Nat.not_lt_zero, Nat.sub_zero, ↓reduceIte]
            rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
            cases sn with
            | zero => exact hinst_r ▸ href
            | succ n' =>
              rw [hinst_m] at hsm
              rcases hsm.2 with (⟨hv0, _⟩ | ⟨_, hth0, _⟩) | ⟨U1, h1, t1, hx1, hu1, st1, hh1, hn1⟩
              · exact absurd hstep_m (value_no_step hv0)
              · exact absurd hstep_m (raises_no_step hth0)
              · obtain ⟨rfl, rfl⟩ := Step_det hstep_m st1
                exact ⟨hinst_r ▸ href, .inr ⟨U1, sh, _, hx1, hu1, hstep_r, hh1, by simpa using hn1⟩⟩
          | _ => cases hce
        | invoke fn recv argTms =>
          rw [hx] at hce
          cases fn with
          | var fnSlot =>
            cases hci_is : (g.callInsts.find? (fun (ci : PolyCalls.CallInst) => ci.node == l)).isSome with
            | true =>
              exfalso
              rw [hci_is] at hce; simp only [↓reduceIte] at hce
              obtain ⟨hcond, _⟩ := hite_opt hce
              simp only [Bool.and_eq_true] at hcond
              have hse_poly := hcond.2
              cases hse : na.st.stepEffect with
              | none => rw [hse] at hse_poly; cases hse_poly
              | some se =>
                cases se with
                | ordinary d1 =>
                  rw [hse] at hse_poly; dsimp only at hse_poly
                  cases hsel1 : ExpressionEffects.selectedEffect d1 with
                  | none => rw [hsel1] at hse_poly; cases hse_poly
                  | some eff1 =>
                    rw [hsel1] at hse_poly; simp only [Option.any_some] at hse_poly
                    exact stepChecked_poly_not_ordinary hord hpc_ok hx hse hsel1 hse_poly
                | _ => rw [hse] at hse_poly; cases hse_poly
            | false =>
              rw [hci_is] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
              rw [hnone] at hce; simp at hce
          | _ => cases hce
        | makeAt cc ns xs =>
          rw [hx] at hce
          cases cc with
          | graph _ _ _ _ _ kd rst _ =>
            cases kd with
            | call =>
              cases rst with
              | true => cases hce
              | false =>
                obtain ⟨hmk_se, _⟩ := hite_opt hce
                simp only [Bool.and_eq_true] at hmk_se
                exfalso
                rcases hord with ⟨_, hcp, _⟩ | ⟨_, effect, _, hacc_o, _⟩
                · simp [copiedOf, hx] at hcp
                · rcases hacc_o with h1 | ⟨_, _, _, h1⟩
                  · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                    · rw [hef] at hmk_se; simp at hmk_se
                    · cases hf
                    · rw [hef] at hmk_se; simp at hmk_se
                  · rcases h1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
                    · rw [hef] at hmk_se; simp at hmk_se
                    · cases hf
                    · rw [hef] at hmk_se; simp at hmk_se
            | _ => cases hce
          | _ => cases hce
        | _ => rw [hx] at hce; cases hce
    · cases hci_f : g.callInsts.find? (·.node == l) with
      | none =>
        rw [hci_f] at hinst_ok; dsimp only at hinst_ok
        rw [hdrv] at hinst_ok; dsimp only at hinst_ok
        rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
        rw [hpe_p] at hinst_ok; cases hinst_ok
      | some ci =>
        have hres_f : resScoped = false := by
          unfold ScopedCallbacks.checkScopedExpr at hce
          dsimp only at hce
          cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
          | false =>
            dsimp only [S] at hm_b; rw [hm_b] at hce
            simp only [Bool.not_false, ↓reduceIte] at hce
            cases hmk_b : (g.scopedMkNodes.find? (fun p => p.1 == l)).isSome with
            | true =>
              rw [hmk_b] at hce; simp only [↓reduceIte] at hce
              obtain ⟨hmk_se, _⟩ := hite_opt hce
              simp only [Bool.and_eq_true] at hmk_se
              cases hx : na.node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk_se
              rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
            | false =>
              rw [hmk_b] at hce; simp only [Bool.false_eq_true, ↓reduceIte] at hce
              obtain ⟨_, hres⟩ := hite_opt hce
              cases hres; rfl
          | true =>
            dsimp only [S] at hm_b; rw [hm_b] at hce
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
            cases hx : na.node.expression with
            | invoke fn recv argTms =>
              rw [hx] at hce; cases fn with
              | var fnSlot =>
                simp only [hci_f, Option.isSome_some, ↓reduceIte] at hce
                obtain ⟨_, hce2⟩ := hite_opt hce
                rw [hdrv, Option.bind_some, hsel_p] at hce2; dsimp only at hce2
                cases hp0 : eff_p.poly with
                | none => rw [hp0] at hpe_p; cases hpe_p
                | some _ =>
                  rw [hp0] at hce2; dsimp only at hce2
                  obtain ⟨_, hres⟩ := hite_opt hce2
                  cases hres; rfl
              | _ => cases hce
            | _ => rw [hci_f, hx] at hci_sc_ok; cases hci_sc_ok
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq; rw [hci_f] at hinst_ok
        obtain ⟨_, _, _, _, hsafe_c⟩ := checkCallInst_sound sctx0 hci_f hinst_ok hchk_sc0
          hcodes hpolyCodes hsums hwl hok₀ hρ_nil he hkS hsc_at hρ href
          hle_n hwext hm₀ hroles_w hcf hold (fun _ hsp => by rw [hnone] at hsp; cases hsp) hclos (fun hsp => by rw [hnone] at hsp; cases hsp)
        refine ⟨hkS, by simpa [hres_f] using SafePostW.erase (SafePostExcV.post hsafe_c),
          fun j h' v hv hsteps hjn csp hcsp => ?_⟩
        simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hcsp; subst hcsp
        obtain ⟨_, _, hres_h, _, _⟩ := safePostExcV_run_post hsafe_c hsteps hjn hv
        exact hres_h
    · have hres_t : resScoped = true := checkScopedExpr_of_isScopedMake hmk_step (heff_mk ▸ hce)
      have hci_none : g.callInsts.find? (·.node == l) = none := by
        cases hx : na.node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk_step
        cases hf : g.callInsts.find? (·.node == l) with
        | none => rfl | some _ => rw [hf, hx] at hci_sc_ok; cases hci_sc_ok
      have hsafe_mk0 := ScopedCallbacks.isScopedMake_step_safe hmk_step hscoped_ρ s.adm s.ok href
      refine ⟨hkS, ?_, fun _ _ _ _ _ _ _ h => by simp [PolyCalls.Goal.extraCallSpecAt, hci_none] at h⟩
      simpa [hres_t] using SafePostW.erase (SafePostExcV.post
        (SafePostExcV.consequence_below' (fun _ _ _ _ h => h) (fun _ _ _ _ ⟨_, _, hm⟩ => hm)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) hsafe_mk0))
  obtain ⟨hkS, hsafe, hextra_h⟩ := hstep_info
  obtain ⟨Ξ0, T0, cn, ce_cl, Qn0, Qe0, hsaf0, hobl0, hExtra0⟩ := hck0 href hρ
  have hread_m : ∀ f i, na.node.expression = .readAt (.str f) (.var i) → ρm i = ρ i := by
    intro f j0 hx
    have hnot_m : ScopedCallbacks.tmMentionsAny S 0 na.node.expression = false := by
      cases hm_b : ScopedCallbacks.tmMentionsAny S 0 na.node.expression with
      | false => rfl
      | true =>
        unfold ScopedCallbacks.checkScopedExpr at hce; dsimp only at hce; dsimp only [S] at hm_b
        rw [hm_b] at hce; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hce
        rw [hx] at hce; cases hce
    rw [hx] at hnot_m
    simp only [ScopedCallbacks.tmMentionsAny, Nat.zero_le, decide_true, Nat.sub_zero, Bool.true_and] at hnot_m
    exact ScopedCallbacks.maskScoped_not_mem hnot_m
  have hff_m : ∀ j0 f0, (HeapExpressionRules.stableFirst G na.c.context j0 f0 || ArgumentRegionFresh.nullishSlot G na.c.context j0) = true → ρm j0 = ρ j0 := by
    intro j0 f0 hk
    have hrm_eq : ∀ {v0 : Val}, (v0 = .nul ∨ v0 = .undef ∨ ∃ fs oid, v0 = .objAt fs .absent oid) → ρm j0 = v0 → ρm j0 = ρ j0 := by
      intro v0 hv0 heq
      simp only [ρm, ScopedCallbacks.maskScoped] at heq ⊢
      cases hct : S.contains j0 with
      | false => rfl
      | true =>
        rw [hct] at heq
        simp only [↓reduceIte] at heq ⊢
        cases hr : ρ j0 with
        | objAt fs cd oid =>
          cases cd with
          | absent => rfl
          | _ =>
            rw [hr] at heq
            simp only [ScopedCallbacks.maskVal, ScopedCallbacks.loopFnAt] at heq
            rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ <;> cases heq
        | _ => rfl
    rcases Bool.or_eq_true_iff.mp hk with hsf | hnl
    · unfold HeapExpressionRules.stableFirst at hsf
      cases hA : na.c.context[j0]? with
      | none => rw [hA] at hsf; cases hsf
      | some A =>
        rw [hA] at hsf
        obtain hv0 | hv0 | ⟨flds, oid, hv0, _⟩ := HeapExpressionRules.stableFieldPresent_at hsf (he.2 j0 A hA)
        · exact hrm_eq (.inl rfl) hv0
        · exact hrm_eq (.inr (.inl rfl)) hv0
        · exact hrm_eq (.inr (.inr ⟨flds, oid, rfl⟩)) hv0
    · rcases ArgumentRegionFresh.nullishSlot_at hnl he with h0 | h0
      · exact hrm_eq (.inl rfl) h0
      · exact hrm_eq (.inr (.inl rfl)) h0
  have hinert_m : ∀ j0, EffectSpecCheck.isInertSlot G na.c.context na.st.stepK (SinglePass.entrySlotInert na.entry) j0 = true →
      fieldsOf (ρ j0) = [] ∧ HeapKnowledge.descriptorSpine (ρ j0) = none := by
    have hunmask_vs : ∀ (j0 : Nat) {V : ValueSets.ValueSet}, V.arr = false → V.obj = none → V.mem (ρm j0) = true →
        fieldsOf (ρ j0) = [] ∧ HeapKnowledge.descriptorSpine (ρ j0) = none := by
      intro j0 V harr hobj hmem
      have heq : ρm j0 = ρ j0 := by
        simp only [ρm, ScopedCallbacks.maskScoped] at hmem ⊢
        cases hct : S.contains j0 with
        | false => rfl
        | true =>
          rw [hct] at hmem; simp only [↓reduceIte] at hmem ⊢
          cases hr : ρ j0 with
          | objAt fs cd oid =>
            cases cd with
            | absent => rfl
            | _ =>
              rw [hr] at hmem
              simp [ScopedCallbacks.maskVal, ScopedCallbacks.loopFnAt, ValueSets.ValueSet.mem, ValueSets.Obj.mem, hobj] at hmem
          | _ => rfl
      exact EffectSpecCheck.valueSet_inert_sound harr hobj (heq ▸ hmem)
    intro j0 hin
    simp only [EffectSpecCheck.isInertSlot, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hin
    obtain ⟨hlt, (hty | hex) | hvs⟩ := hin
    · rw [List.getElem?_eq_getElem hlt] at hty
      simp only [Option.any_some] at hty
      have hm := he.2 j0 na.c.context[j0] (List.getElem?_eq_getElem hlt)
      simp only [ρm, ScopedCallbacks.maskScoped] at hm
      split at hm
      · exact EffectSpecCheck.inert_fields_view (ScopedCallbacks.inertTy_maskVal hty hm).1
      · exact EffectSpecCheck.inert_fields_view (LocalConfinement.inertTy_sound hty hm)
    · obtain ⟨V, harr, hobj, hmem⟩ := entrySlotInert_sound hS hex
      exact hunmask_vs j0 harr hobj hmem
    · obtain ⟨f, hfm, hpred⟩ := List.any_eq_true.mp hvs
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hpred
      obtain ⟨⟨rfl, harr⟩, hobj⟩ := hpred
      exact hunmask_vs f.slot harr hobj (hkS.2.1 f hfm)
  have hsaf_st := safePostExc_with_steps_both hsaf0
  refine ⟨fun j U e => Ξ0 j U e ∧ RefsOk U e ∧ ∃ k h' t', k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' t' ∧ Raises t' e,
    fun j U u => T0 j U u ∧ RefsOk U u,
    cn, ce_cl,
    fun h' v => Qn0 h' v ∧ ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v,
    fun h' => Qe0 h' ∧ ∃ k t' e, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' t' ∧ Raises t' e,
    SafePostExc.weaken (fun h' v ⟨⟨hc1, hq1⟩, hst1⟩ => ⟨hc1, hq1, hst1⟩)
      (fun h' ⟨⟨hc1, hq1⟩, hst1⟩ => ⟨hc1, hq1, hst1⟩) hsaf_st,
    ⟨fun j U h' v hv hT hcn ⟨hQn, _⟩ => hobl0.shape j U h' v hv hT.1 hcn hQn, ?_, ?_⟩⟩
  -- Normal exit
  · intro s' v hact hv ⟨U, hU, hT_U, hvref_U⟩ ⟨hQn, j, hjn, hsteps⟩
    have hnorm0 := hobl0.normal s' v hact hv ⟨U, hU, hT_U⟩ hQn
    have hroles' : EffectSpecCheck.RolesPreserved W₀ s'.W := by
      intro loc r hl
      have hrl := hroles loc r hl
      have htr : roleAt (trunc s'.n hact.1.1 s.W) loc = some r := by simp [roleAt_trunc, hrl]
      exact WExt_roleAt hact.1.2 htr
    have hρ' : RootsOk s'.W ρ := fun i => RefsOk_mono hact.1.2 (RefsOk_trunc hact.1.1 (hρ i))
    have hvref' : RefsOk s'.W v := hU ▸ RefsOk_trunc (Nat.le_succ _) hvref_U
    have hmap_r : ∀ (m0 : PointClaims.Mapping) (ρ0 : Env), RootsOk s'.W ρ0 → RootsOk s'.W (PointClaims.mapEnv m0 ρ0) :=
      fun _ _ hr0 i => hr0 _
    have hpush_r : RootsOk s'.W (push v ρ) := fun i => by cases i with | zero => exact hvref' | succ k' => exact hρ' k'
    obtain ⟨hholds', hret', hexits'⟩ := EffectSpecCheck.checkNode_sound_normal_extra_gen
      hchk_es hwf hcodes hsums_es hok₀ hρ₀ hroles ⟨hle_n, hwext⟩ he hρ hkS hinert_m hρ_val_lt hscoped_ρ hnonPure_normal (fun _ => hread_m) hff_m hsat
      (fun {mU U' w} hTw hin => by
        cases resScoped with
        | false => exact EffectSpecCheck.inert_fields_view (LocalConfinement.inertTy_sound hin hTw)
        | true => exact EffectSpecCheck.inert_fields_view (ScopedCallbacks.inertTy_maskVal hin hTw).1)
      hsafe href hv hsteps hjn (hextra_h j s'.h v hv hsteps hjn)
    obtain ⟨mU, _, U', _, _, _, _, hT_ty⟩ := EffectSpecCheck.safe_steps_val hjn s.adm s.ok hsteps hsafe hv
    have hT_inert' : True → LocalConfinement.inertTy G na.c.type = true →
        fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := fun _ hin => by
      cases resScoped with
      | false => exact EffectSpecCheck.inert_fields_view (LocalConfinement.inertTy_sound hin hT_ty)
      | true => exact EffectSpecCheck.inert_fields_view (ScopedCallbacks.inertTy_maskVal hin hT_ty).1
    have hs_triv : Safe (excOf G) (fun _ _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
      Safe_mono s.n (fun _ _ _ _ _ => trivial) s.W s.h _ hsafe
    have hstep_pf := fun hex => hExtra0 na.c na.st hcl hst_of s' v hact.1 hv ⟨j, hjn, hsteps⟩ ⟨U, hU, hT_U⟩ hnone hex
    obtain ⟨_, hpf_ok⟩ := EffectSpecCheck.checkNode_sound_plainFresh_gen
      (G := G) (images := images_es) (codes := codes) (sums := sums)
      (mU := s'.n) (hmU := hact.1.1) (U := s'.W) (T := fun _ _ _ => True)
      hchk_es hcodes hsums_es hok₀ he hρ hkS hρ_val_lt hinert_m hnonPure_normal hread_m hsat hpf hT_inert'
      hs_triv href hv hsteps hjn hact.1.2 s'.ok trivial
      (fun hex => (hstep_pf hex).1) (fun hex => (hstep_pf hex).2)
    obtain ⟨hret_pf, hexits_pf⟩ := hpf_ok (fun h => by cases h.1)
    cases hk : na.node.continuation with
    | ret =>
      rw [hk] at hnorm0
      obtain ⟨hfr1, hfo1, hfaf1⟩ := hret' hk
      obtain ⟨hfr2, hfo2, hfaf2⟩ := hret_pf hk
      exact ⟨hnorm0.1, hholds', fun h => ⟨hfr1 h, hfr2 h⟩, fun h => ⟨hfo1 h, hfo2 h⟩, fun h => ⟨hfaf1 h, hfaf2 h⟩⟩
    | bind tgt =>
      rw [hk] at hnorm0
      exact ⟨hnorm0, hroles', hmap_r _ _ hpush_r,
        hexits' tgt true (by simp [LocalConfinement.normalExits, hk]),
        hexits_pf tgt true (by simp [LocalConfinement.normalExits, hk])⟩
    | effect tgt =>
      rw [hk] at hnorm0
      exact ⟨hnorm0, hroles', hmap_r _ _ hρ',
        hexits' tgt false (by simp [LocalConfinement.normalExits, hk]),
        hexits_pf tgt false (by simp [LocalConfinement.normalExits, hk])⟩
    | branch y n =>
      rw [hk] at hnorm0
      rcases hnorm0 with ⟨rfl, hy⟩ | ⟨rfl, hn⟩
      · exact .inl ⟨rfl, hy, hroles', hmap_r _ _ hρ',
          hexits' y false (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf y false (by simp [LocalConfinement.normalExits, hk])⟩
      · exact .inr ⟨rfl, hn, hroles', hmap_r _ _ hρ',
          hexits' n false (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf n false (by simp [LocalConfinement.normalExits, hk])⟩
    | branchBind y n =>
      rw [hk] at hnorm0
      rcases hnorm0 with ⟨rfl, hy⟩ | ⟨rfl, hn⟩
      · exact .inl ⟨rfl, hy, hroles', hmap_r _ _ hpush_r,
          hexits' y true (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf y true (by simp [LocalConfinement.normalExits, hk])⟩
      · exact .inr ⟨rfl, hn, hroles', hmap_r _ _ hpush_r,
          hexits' n true (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf n true (by simp [LocalConfinement.normalExits, hk])⟩
    | tagBind tag y n =>
      rw [hk] at hnorm0
      rcases hnorm0 with ⟨ht, hy⟩ | ⟨ht, hn⟩
      · exact .inl ⟨ht, hy, hroles', hmap_r _ _ hpush_r,
          hexits' y true (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf y true (by simp [LocalConfinement.normalExits, hk])⟩
      · exact .inr ⟨ht, hn, hroles', hmap_r _ _ hpush_r,
          hexits' n true (by simp [LocalConfinement.normalExits, hk]),
          hexits_pf n true (by simp [LocalConfinement.normalExits, hk])⟩
  -- Raise / handler exit
  · intro s' e hact hsc ⟨U, hU, hΞ_U, href_eU, k₂, h₂, t₂, _, hst₂, hraise₂⟩ ⟨hQe, j, t', e', hjn, hsteps, hraise⟩
    obtain ⟨_, _, he_eq⟩ := steps_raises_det hsteps hraise hst₂ hraise₂
    subst he_eq
    have hraise0 := hobl0.raise s' e' hact hsc ⟨U, hU, hΞ_U⟩ hQe
    have hroles' : EffectSpecCheck.RolesPreserved W₀ s'.W := by
      intro loc r hl
      have hrl := hroles loc r hl
      have htr : roleAt (trunc s'.n hact.1.1 s.W) loc = some r := by simp [roleAt_trunc, hrl]
      exact WExt_roleAt hact.1.2 htr
    have hρ' : RootsOk s'.W ρ := fun i => RefsOk_mono hact.1.2 (RefsOk_trunc hact.1.1 (hρ i))
    have href_e' : RefsOk s'.W e' := hU ▸ RefsOk_trunc (Nat.le_succ _) href_eU
    have hpush_e : RootsOk s'.W (push e' ρ) := fun i => by cases i with | zero => exact href_e' | succ k' => exact hρ' k'
    obtain ⟨hexc', hhand'⟩ := EffectSpecCheck.checkNode_sound_handler_extra_gen
      hchk_es hwf hcodes hsums_es hok₀ hρ₀ hroles he hρ hkS hinert_m hρ_val_lt hnonPure_handler hff_m hsat hsafe href hraise hsteps hjn
    cases hh : na.node.handler with
    | none =>
      rw [hh] at hraise0
      exact ⟨hraise0.1, fun hot => hexc' (.inl hot)⟩
    | some tgt =>
      rw [hh] at hraise0
      have hpf_h := EffectSpecCheck.checkNode_sound_handler_plainFresh
        (G := G) (images := images_es) (codes := codes) (sums := sums)
        (mU := s'.n) (hmU := hact.1.1) (U := s'.W) (h' := s'.h) (e := e')
        hchk_es hρ hpf hact.1.2 tgt hh
      have hpf' : EffectSpecCheck.PlainFreshAt s'.W es.table tgt.label (PointClaims.mapEnv tgt.mapping (push e' ρ)) s'.h := by
        rcases hpf_h with ⟨hfalse, _, _⟩ | hpf'
        · cases hfalse
        · exact hpf'
      exact ⟨hraise0, hroles', (fun i => hpush_e _), hhand' tgt hh, hpf'⟩

end PolyWalk

section PolySound
variable {ι : Type} [Labels ι]

/-- **THE GRAPH THEOREM for an effect-polymorphic run**: when `c.poly = some g`,
`c.confinement = some conf`, `c.regional = none`, `c.bound = none`, and
`c.AcceptsWalk after`, `SinglePass.run` checked `c.framed = combinedFramed conf (some g)`,
`checkWalkConfinement`, `checkWalkPoly`, and (when present) `checkWalkEffectSpec`.
Delivers `Target.GraphGuarantee` when `g.selfPoly = none` and
`Target.PolyGraphGuarantee` when `g.selfPoly = some sp`. -/
theorem run_sound_checked_poly (hrun : RunTraversedC ι) (hyield : NodesYield ι) (hnear : LinearNearFuelEq)
    {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    (hacc : c.AcceptsWalk after) (hpoly : c.poly = some g) (hconf : c.confinement = some conf)
    (hreg : c.regional = none) (_hbound : c.bound = none)
    (hscope : Target.CheckerScope G I c.passChecker admits)
    (hcodes : CodesSound G c.codes)
    (hpolyCodes : PolyCalls.PolyCodesSound G c.polyCodes)
    (hsums : SummariesSound G I after.summaries.toList) :
    match g.selfPoly with
    | none =>
        Target.GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.assertions none c.ensures none (Target.specOf c.effectSpec) conf.modHolders
    | some sp =>
        Target.PolyGraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.ensures sp conf.modHolders := by
  have hfields : ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true := by
    intro _ _ _ hr; rw [hreg] at hr; cases hr
  have hp : RunPremises G I c after admits := ⟨hacc, hscope, hcodes, hsums, hfields⟩
  obtain ⟨r, hchk⟩ := hrun G I c after hacc hsums
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  obtain ⟨hfr_eq, hwc⟩ := confinement_of_accepts hacc hconf hw
  have hstart_dir := startDirectPublic_of_accepts_any hacc hconf hw
  obtain ⟨hassert_gate, hwp⟩ := poly_of_accepts hacc hpoly hconf hw
  simp only [hpoly, Option.isSome_some, ↓reduceIte] at hfr_eq hwc
  have hpt : c.poly.isSome = true := by simp [hpoly]
  have hstart_conf := start_ok_of_walkConfinement_extra hwc
  obtain ⟨hstart_poly, hstart_sc, hmcl_empty⟩ := start_ok_of_walkPoly hwp
  have hbyLabel_mem : ∀ {α : Type} (n : Nat) (xs : List (Nat × α)) (t : Nat) (v : α),
      (CertificateProducer.byLabel n xs)[t]?.getD none = some v → (t, v) ∈ xs := by
    intro α n xs t v hv
    unfold CertificateProducer.byLabel at hv
    have hfold : ∀ (ys : List (Nat × α)) (acc : Array (Option α)),
        (∀ u, (acc[t]?.getD none) = some u → (t, u) ∈ xs) →
        (∀ p ∈ ys, p ∈ xs) →
        ((ys.foldl (fun acc (p : Nat × α) => if p.1 < n then acc.set! p.1 (some p.2) else acc) acc)[t]?.getD none) = some v →
        (t, v) ∈ xs := by
      intro ys
      induction ys with
      | nil => intro acc hacc _ h; exact hacc v h
      | cons hd tl ih =>
        intro acc hacc hsub h
        apply ih _ _ (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) h
        intro u hu
        by_cases hlt : hd.1 < n
        · simp only [hlt, ↓reduceIte] at hu
          by_cases heq : hd.1 = t
          · by_cases hsz : t < acc.size
            · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hu
              simp only [heq, ↓reduceIte, hsz, Option.getD_some, Option.some.injEq] at hu
              subst hu; rw [← heq]; exact hsub hd (List.mem_cons_self ..)
            · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hu
              simp only [heq, ↓reduceIte, hsz, Option.getD_none] at hu
              cases hu
          · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hu
            simp only [heq, ↓reduceIte] at hu
            exact hacc u hu
        · simp only [hlt, ↓reduceIte] at hu
          exact hacc u hu
    apply hfold xs.reverse (Array.replicate n none)
    · intro u hu
      by_cases ht : t < n <;> simp [ht] at hu
    · intro p hp; exact List.mem_reverse.mp hp
    · exact hv
  have hassert_sc : (∀ t k, r.stated t = some k →
        ScopedCallbacks.knowledgeDisjointFrom (r.ctx t).length (g.scopedSlots.at t) k = true) ∨
      (g.scopedSlots.slots.all (·.isEmpty) = true ∧ g.scopedMkNodes.isEmpty = true) := by
    simp only [ScopedCallbacks.assertionsDisjointFrom, Bool.or_eq_true, Bool.and_eq_true,
      List.all_eq_true] at hassert_gate
    rcases hassert_gate with hsc | hall_a
    · exact .inr hsc
    · left; intro t k hk
      rw [r.stated_eq] at hk
      have hmem := hbyLabel_mem c.P.toArray.size c.assertions t k hk
      have hd := hall_a (t, k) hmem
      have hctx_t : (r.ctx t).length = ((c.claims[t]?).map (·.context.length) |>.getD 0) := by
        rw [r.ctx_eq]
        unfold passCtx
        cases c.claims[t]? <;> rfl
      rwa [hctx_t]
  let widthFn : Nat → Nat := fun lbl => ((c.claims[lbl]?).map (·.context.length)).getD 0
  have hnode_checks : ∀ l (hl : r.w.visited l),
      c.claims[l]? = some (r.node l hl).c ∧
      LocalConfinement.checkNode G I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone (r.node l hl).st.stepEffect = true ∧
      PolyCalls.checkGoalNode G I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv = true ∧
      ScopedCallbacks.checkGoalScopedNode G I c.codes after.summaries.toList c.claims c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (r.node l hl).st.stepEffect = true := by
    intro l hl
    have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
    obtain ⟨lw, hlw, hvis⟩ := hl'
    have hstep_rec := hst_eq l hl
    simp only [hlw, Option.bind_some] at hstep_rec
    obtain ⟨_, cl, hcl, hchk_c⟩ := checkNode_of_walkConfinement_extra hwc hlw hvis (r.node l hl).hP hstep_rec
    obtain ⟨_, _, cl2, hcl2, hchk_g, hchk_s⟩ := checkNode_of_walkPoly hwp hlw hvis (r.node l hl).hP hstep_rec
    rw [hcl] at hcl2; cases hcl2
    obtain ⟨_, _, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
    have hlt : l < c.claims.length := (List.getElem?_eq_some_iff.mp hcl).1
    have hcl_eq : cl = (r.node l hl).c := by
      have h1 : c.claims[l] = cl := (List.getElem?_eq_some_iff.mp hcl).2
      rw [hrc, hclaimed]; simpa [hlt] using h1.symm
    subst hcl_eq
    exact ⟨hcl, hchk_c, hchk_g, hchk_s⟩
  have hpc_of_scope : ∀ (η : MixedAssignment ι) (hη : admits η),
      ∃ pc', PassCheckerReassign G η I c.passChecker pc' ∧ ((∃ cbPosts, pc' = .ordinary cbPosts) ∨ ∃ body ord, pc' = .qualified body ord) := by
    have haux : ∀ {pc0} (_ : Target.CheckerScope G I pc0 admits) (η : MixedAssignment ι) (_ : admits η),
        ∃ pc', PassCheckerReassign G η I pc0 pc' ∧ ((∃ cbPosts, pc' = .ordinary cbPosts) ∨ ∃ body ord, pc' = .qualified body ord) := by
      intro pc0 hsc η hη
      cases hsc with
      | @ordinary cbPosts =>
        exact ⟨.ordinary cbPosts, passCheckerReassign_ordinary G η I cbPosts, .inl ⟨cbPosts, rfl⟩⟩
      | qualified q =>
        obtain ⟨θ, As, hlen, hall, hb, rfl⟩ := hη
        exact ⟨_, passCheckerReassign_qualified G _ I q.body
          (lexicalBodySubtyping G I q.source q.domain q.aliases q.aliases_sound θ As hlen hall hb)
          q.check_eq.symm q.ordinary, .inr ⟨_, _, rfl⟩⟩
    exact haux hscope
  have hwalk_of_pf : ∀ (η : MixedAssignment ι), admits η →
      ∀ (images_pf : InstanceImageCheck (reassign G η)),
      ProgramCertificates.SummariesSound (reassign G η) images_pf after.summaries.toList →
      ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState) (m : Nat)
      (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ ε.heap c.inputs L d sp),
      HeapOk k₀ W₀ ε.heap → RootsOk W₀ (envOf L d) →
      (∀ sp, g.selfPoly = some sp → ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length (envOf L d) W₀ ε.heap) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesCheckedPolyPF images_pf c.codes after.summaries.toList c.P c.claims
        (fun l => (σ.walk.labels[l]?).bind (·.stepped)) g
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W₀ c.inputs L d ε r.ctx r.stated g conf widthFn sctx)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (polyQres sctx) (fun _ => True) m := by
    intro η hη images_pf hsums_pf k₀ W₀ L d ε m sctx hok₀ hρ₀ hpubE htbP
    obtain ⟨pc', hpc, hpc_ok⟩ := hpc_of_scope η hη
    refine nodesChecked_poly (pc := pc') (images_pf := images_pf) sctx hpc_ok hassert_sc
      (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (polyCodesSound_at hpolyCodes η)
      (Parametricity.summariesSound_reassign G η I hsums) hsums_pf hok₀ hρ₀ hpubE htbP hmcl_empty fun l hl => ?_
    obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
      ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
    obtain ⟨hcl, hchk_c, hchk_g, hchk_s⟩ := hnode_checks l hl
    refine ⟨((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt).castOwnedArr (by simp [hconf, Target.ownedArrAt]), ys, ?_, hcl, hst_eq l hl, ?_, ?_, ?_⟩
    · rw [hfr_eq] at hY; exact hY
    · exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone (r.node l hl).st.stepEffect).trans hchk_c
    · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
    · exact (ScopedCallbacks.checkGoalScopedNode_reassign G η I c.codes after.summaries.toList c.claims c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (r.node l hl).st.stepEffect).trans hchk_s
  have hwalk_of : ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState) (m : Nat)
      (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ ε.heap c.inputs L d sp),
      HeapOk k₀ W₀ ε.heap → RootsOk W₀ (envOf L d) →
      (∀ sp, g.selfPoly = some sp → ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length (envOf L d) W₀ ε.heap) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W₀ c.inputs L d ε r.ctx r.stated g conf widthFn sctx)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (polyQres sctx) (fun _ => True) m :=
    fun η hη _ W₀ L d ε m sctx hok₀ hρ₀ hpubE htbP =>
      NodesCheckedPolyPF.toNodesChecked (hwalk_of_pf η hη (I.reassign η)
        (Parametricity.summariesSound_reassign G η I hsums)
        W₀ L d ε m sctx hok₀ hρ₀ hpubE htbP)
  have hens_of : ∀ (η : MixedAssignment ι), admits η → c.ensures ≠ [] → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState) (m : Nat)
      (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ ε.heap c.inputs L d sp),
      HeapOk k₀ W₀ ε.heap → RootsOk W₀ (envOf L d) →
      (∀ sp, g.selfPoly = some sp →
        ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length (envOf L d) W₀ ε.heap) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesKeep c.P
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W₀ c.inputs L d ε r.ctx r.stated g conf widthFn sctx)
        (fun _ _ _ => True)
        (fun h' v => GraphCode.EnsuresAt c.ensures ε h' (push v ε.env))
        (fun _ => True) m := by
    intro η hη hne k₀ W₀ L d ε m sctx hok₀ hρ₀ hpubE htbP
    obtain ⟨pc', hpc, hpc_ok⟩ := hpc_of_scope η hη
    refine returnsEnsured_poly (pc := pc') (goal := c.goal) sctx hpc_ok (codesSound_reassign hcodes η)
      (polyCodesSound_at hpolyCodes η) (Parametricity.summariesSound_reassign G η I hsums) hok₀ hρ₀ hpubE htbP hmcl_empty fun l hl => ?_
    obtain ⟨hcl, hchk_c, hchk_g, hchk_s⟩ := hnode_checks l hl
    have hrc0 := ((hd l hl).1.ret hne).reassign hpc
    rw [hfr_eq] at hrc0
    refine ⟨((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt).castOwnedArr (by simp [hconf, Target.ownedArrAt]), hcl, ?_, ?_, ?_, ?_⟩
    · exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone (r.node l hl).st.stepEffect).trans hchk_c
    · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
    · exact (ScopedCallbacks.checkGoalScopedNode_reassign G η I c.codes after.summaries.toList c.claims c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (r.node l hl).st.stepEffect).trans hchk_s
    · exact fun hret => hrc0 hret
  have hclos_start : PolyCalls.checkClosureStart g.closures c.start = true := by
    simp only [PolyCalls.checkGoalStart, Bool.and_eq_true] at hstart_poly
    exact hstart_poly.1
  have hlabelled := assertionsLabelled_of_checked labelsChecked G I c after admits hp r
  cases hsp_case : g.selfPoly with
  | none =>
    have hsc_start_nil : g.scopedSlots.at c.start = [] := by
      simp only [ScopedCallbacks.checkScopedStart, hsp_case, Bool.and_eq_true, List.all_eq_true] at hstart_sc
      cases hst0 : g.scopedSlots.at c.start with
      | nil => rfl
      | cons x xs =>
        have h1 := hstart_sc.1.1.1.2 x (by rw [hst0]; simp)
        simp at h1
    let sctx0 : ∀ {η k₀} (W₀ : WorldT k₀) (h₀ : Heap),
        match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ h₀ c.inputs [] .nul sp :=
      fun _ _ => by rw [hsp_case]; exact PUnit.unit
    have hρ_nil : ∀ {k₀} (W₀ : WorldT k₀), RootsOk W₀ (envOf [] .nul) := fun _ _ r hr => by simp [envOf, refs] at hr
    have hstartA : ∀ (η : MixedAssignment ι) (_ : admits η) {ρ : Env} {m : Nat} {s : IndexedHeap},
        EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
        HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
        ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length ρ s.W s.h →
        m ≤ s.h.length →
        polyPreA (reassign G η) r.w (List.range c.inputs.length) s.W c.inputs [] .nul ⟨ρ, s.h⟩
          r.ctx r.stated g conf widthFn (sctx0 s.W s.h) c.start ρ m s := by
      intro η _ ρ m s hv hs hi hpub hm
      refine ⟨⟨by rw [hsc_start_nil, maskScoped_nil]; exact r.start.entered η ρ m s hv hs hi, hm⟩,
        (fun x hx => by rw [hsc_start_nil] at hx; cases hx),
        ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩,
        Nat.le_refl _, (fun _ _ => rfl),
        oldPublicAt_of_start_poly hstart_conf s.ok hpub,
        directPublicAt_of_start_poly hstart_dir s.ok hpub,
        PolyCalls.closureAt_of_start hclos_start,
        (fun _ => False), confinedWith_of_start hstart_conf,
        (fun hsp => by rw [hsp_case] at hsp; cases hsp)⟩
    exact
      { source := accepts_source hacc
        safe := fun η hη n W h ρ he hpub _ hPn hρ => by
          obtain ⟨hv, hs, hi, ha, ho⟩ := he
          cases n with
          | zero => exact hρ
          | succ n =>
            let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
            have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
              fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
            exact graph_safe_at (hwalk_of η hη W [] .nul ⟨ρ, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
              polyPreA_adminClosed (hstartA η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
        bounded := fun _ _ _ hb => by cases hb
        ensured := fun hne E K hP η hη n W h L d _ he hpub _ hgo => by
          obtain ⟨hv, hs, hi, ha, ho⟩ := he
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
          exact (keeps_postExc (hP ▸ hwalk_of η hη W [] .nul ⟨envOf L d, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
            polyPreA_adminClosed
            (hP ▸ hens_of η hη hne W [] .nul ⟨envOf L d, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
            (fun _ _ _ h => h) n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
            (fun hq ha' ho' => hstartA η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
            (by simp [StateKeeps])).post
        regionally := fun _ _ _ hr => by cases hr
        specd := fun sp onThrow freshRegion freshObj freshArrFields ce hsp E K hP η hη n W h L d _ he hpub hce _ hgo => by
          cases hes : c.effectSpec with
          | none => simp [Target.specOf, hes] at hsp
          | some es =>
            simp only [Target.specOf, hes] at hsp
            cases hsp
            obtain ⟨hv, hs, hi, ha, ho⟩ := he
            have hwes := effectSpec_of_accepts hacc hes hw
            simp only [hpoly] at hwes
            have hwf : es.spec.wf = true := by
              simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.1
            have hst_es : EffectSpecCheck.checkStartEntry es.table c.start es.confined = true := by
              simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.2
            have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
              fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
            obtain ⟨pc', hpc, hpc_ok⟩ := hpc_of_scope η hη
            have hq_true : polyQres (G := reassign G η) (sctx0 (η := η) W h) = fun _ => True := by
              funext _; simp [polyQres, hsp_case]
            have hsums_es := Parametricity.summariesSound_reassign G η (after.images I)
              (ProgramCertificates.summariesSound_knownExt (after.images_knownExt I) hsums)
            have hwalk_tr : NodesCheckedPolyPF ((after.images I).reassign η) c.codes after.summaries.toList c.P c.claims
                (fun l => (σ.walk.labels[l]?).bind (·.stepped)) g
                (polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs [] .nul ⟨envOf L d, h⟩
                  r.ctx r.stated g conf widthFn (sctx0 W h))
                (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
                (fun _ => True) (fun _ => True) h.length :=
              hq_true ▸ hwalk_of_pf η hη ((after.images I).reassign η) hsums_es W [] .nul ⟨envOf L d, h⟩ h.length (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP
            have hnodesV := effectSpecCheckedV_poly (pc := pc') (images_es := (after.images I).reassign η) (stated := r.stated) (W₀ := W) (ε := ⟨envOf L d, h⟩)
              hsp_case hpc_ok hwf (codesSound_reassign hcodes η) (polyCodesSound_at hpolyCodes η)
              (Parametricity.summariesSound_reassign G η I hsums) hsums_es
              ho (GraphCode.goto_refs hgo).2 hwalk_tr
              (fun l hl => by
                obtain ⟨hcl, _, hchk_g, hchk_s⟩ := hnode_checks l hl
                have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
                obtain ⟨lw, hlw, hvis⟩ := hl'
                have hstep_rec := hst_eq l hl
                simp only [hlw, Option.bind_some] at hstep_rec
                obtain ⟨_, _, cl, hcl2, hchk_es⟩ := checkNode_of_walkEffectSpec_extra hwes hlw hvis (r.node l hl).hP hstep_rec
                rw [hcl] at hcl2; cases hcl2
                refine ⟨((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt).castOwnedArr (by simp [hconf, Target.ownedArrAt]), hcl, hst_eq l hl, ?_, ?_, ?_⟩
                · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
                    (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
                · exact (ScopedCallbacks.checkGoalScopedNode_reassign G η I c.codes after.summaries.toList c.claims c.polyCodes g conf l
                    (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (r.node l hl).st.stepEffect).trans hchk_s
                · have hlw_entry : lw.entry.getD { names := [] } = (r.node l hl).entry := by
                    have h1 : (r.node l hl).entry = r.w.entry l := (r.node l hl).hentry
                    rw [h1, hweq]; simp [ofPass, hlw]
                  exact (EffectSpecCheck.checkNode_reassign G η (after.images I) c.codes after.summaries.toList
                    es.spec es.onThrow es.freshRegion es.table l (r.node l hl).node (r.node l hl).c
                    (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (fun _ => false) (g.extraCallSpecAt l) (freshObj := es.freshObj) (freshArrFields := es.freshArrFields)
                    (extraInert := SinglePass.entrySlotInert (r.node l hl).entry)).trans (hlw_entry ▸ hchk_es))
            have hdown_es : AdminClosed (fun l ρ m s =>
                polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs [] .nul ⟨envOf L d, h⟩
                  r.ctx r.stated g conf widthFn (sctx0 W h) l ρ m s ∧
                EffectSpecCheck.RolesPreserved W s.W ∧
                RootsOk s.W ρ ∧
                EffectSpecCheck.SpecAt es.spec W es.table (envOf L d) h l ρ s.h ∧
                EffectSpecCheck.PlainFreshAt s.W es.table l ρ s.h) h.length := by
              intro l ρ s s' hadm hh ⟨hp1, hrol, hρ_s, hsat_s, hpf_s⟩
              refine ⟨polyPreA_adminClosed l ρ s s' hadm hh hp1, ?_,
                fun i => RefsOk_mono hadm.2 (RefsOk_trunc hadm.1 (hρ_s i)),
                hh ▸ hsat_s, hh ▸ hpf_s.mono hadm.1 hadm.2 s.ok hρ_s⟩
              intro loc r0 hrl
              have h1 := hrol loc r0 hrl
              have htr : roleAt (trunc s'.n hadm.1 s.W) loc = some r0 := by simp [roleAt_trunc, h1]
              exact WExt_roleAt hadm.2 htr
            exact graph_safeV (hP ▸ hnodesV) hdown_es n W h _ _ .goto ha ho
              (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
              (fun hq ha' ho' => ⟨hstartA η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (Nat.le_refl _),
                fun _ _ hr => hr, (GraphCode.goto_refs hgo).2,
                EffectSpecCheck.specAt_start hst_es hce,
                EffectSpecCheck.PlainFreshAt.start hst_es⟩)
        asserted := fun η hη n W h ρ he hpub _ hPn hρ l k hl j h' ρ' hj hrun => by
          obtain ⟨hv, hs, hi, ha, ho⟩ := he
          cases n with
          | zero => omega
          | succ n =>
            let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
            have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
              fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
            obtain ⟨s', he', hp'⟩ := reached_pre
              (hwalk_of η hη W [] .nul ⟨ρ, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
              polyPreA_adminClosed (hstartA η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
              (transitions_of_reachesIn hrun) hj
            rcases hassert_sc with hdisj | ⟨hall_emp, _⟩
            · have hlab := hlabelled l k hl hp'.1.1.1.1.1
              have hA := hp'.1.1.2 k hlab
              exact he' ▸ ScopedCallbacks.knowledgeDisjointFrom_holds_congr (hdisj l k hlab)
                (fun x _ hcf => by
                  simp only [ScopedCallbacks.maskScoped]
                  split
                  · rename_i hxm; rw [hcf] at hxm; cases hxm
                  · rfl) hA
            · have hSl : g.scopedSlots.at l = [] := scopedAt_nil_of_all_empty hall_emp l
              have hA := hp'.1.1.2
              rw [hSl, maskScoped_nil] at hA
              exact he' ▸ hA k (hlabelled l k hl hp'.1.1.1.1.1)
        preservesPub := fun _ _ h => by cases h
        noPrivLeak := fun _ h => by cases h }
  | some sp =>
    have hsp_start : sp.pe.own.wf = true ∧ PolyCalls.specReadsNoHeap sp.pe.own = true ∧
        sp.pe.bounds.all (·.wf) = true ∧
        PolyCalls.checkEntryLinksStart sp.links c.start sp.confined = true := by
      simp only [PolyCalls.checkGoalStart, hsp_case, Bool.and_eq_true] at hstart_poly
      exact ⟨hstart_poly.2.1.1.1.1, hstart_poly.2.1.1.1.2, hstart_poly.2.1.1.2, hstart_poly.2.2⟩
    have hsc_start_sp :
        (∀ x ∈ g.scopedSlots.at c.start, x < ((c.claims[c.start]?).map (·.context) |>.getD []).length ∧
          PolyCalls.hasArrsClause G (((c.claims[c.start]?).map (·.context) |>.getD []).getD x []) = true) ∧
        (∀ x, x ∈ g.scopedSlots.at c.start ↔ x ∈ sp.scopedEntrySlots) ∧
        (∀ a ∈ c.entryIndices,
          (∀ s ∈ a.fact.slots, (g.scopedSlots.at c.start).contains s = false) ∧
          (∀ s ∈ a.fact.entrySlots, (g.scopedSlots.at c.start).contains s = false) ∧
          (∀ s, a.cond = some s → (g.scopedSlots.at c.start).contains s = false)) ∧
        (∀ F ∈ c.ensures,
          (∀ s ∈ F.slots, s = 0 ∨ (g.scopedSlots.at c.start).contains (s - 1) = false) ∧
          (∀ s ∈ F.entrySlots, (g.scopedSlots.at c.start).contains s = false)) ∧
        (∀ s, c.goal.slot = some s → (g.scopedSlots.at c.start).contains s = false) := by
      simp only [ScopedCallbacks.checkScopedStart, hsp_case, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hstart_sc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hstart_sc
      refine ⟨h1, fun x => ⟨h3 x, h2 x⟩,
        fun a ha => ⟨fun s hs => by simpa using (h4 a ha).1.1 s hs,
          fun s hs => by simpa using (h4 a ha).1.2 s hs,
          fun s hs => by have := (h4 a ha).2; rw [hs] at this; simpa using this⟩,
        fun F hF => ⟨fun s hs => by simpa using (h5 F hF).1 s hs,
          fun s hs => by simpa using (h5 F hF).2 s hs⟩,
        fun s hs => by rw [hs] at h6; simpa using h6⟩
    refine { source := accepts_source hacc, polySafe := ?_ }
    intro E K hP η hη n W h L d comp he hpub hce hgo cbSigs hcbSigs I hanch hbound_I hcbOk
    obtain ⟨hv_sc, hs, hi, ha, ho⟩ := he
    have hρ₀ : RootsOk W (envOf L d) := (GraphCode.goto_refs hgo).2
    have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
      fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
    let S0 := g.scopedSlots.at c.start
    let ρ0m := ScopedCallbacks.maskScoped S0 (envOf L d)
    have hstart_ctx_eq : ((c.claims[c.start]?).map (·.context) |>.getD []) = c.inputs := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hctx_st⟩ := r.start
      simpa [r.ctx_eq, passCtx] using hctx_st
    have hv_masked : EnvOk (reassign G η) c.inputs ρ0m n W := by
      refine ⟨fun x => ?_, fun i A hiA => ?_⟩
      · unfold ρ0m ScopedCallbacks.maskScoped
        split
        · exact ScopedCallbacks.maskVal_scoped (hv_sc.1 x)
        · exact hv_sc.1 x
      · unfold ρ0m ScopedCallbacks.maskScoped
        split
        · rename_i hiS
          have hi_in : i ∈ S0 := List.contains_iff_mem.mp hiS
          have harr0 := (hsc_start_sp.1 i hi_in).2
          rw [hstart_ctx_eq] at harr0
          have hget : c.inputs.getD i [] = A := by simp [List.getD_eq_getElem?_getD, hiA]
          rw [hget] at harr0
          have hsp_in : sp.scopedEntrySlots.contains i = true :=
            List.contains_iff_mem.mpr ((hsc_start_sp.2.1 i).mp hi_in)
          have hsc_i : CallEffects.ScopedArg (meaning (reassign G η) A) n W (envOf L d i) := by
            have := hv_sc.2 i A hiA; rw [hsp_in] at this; exact this
          exact ScopedCallbacks.maskVal_meaning_of_scopedArg harr0 hsc_i
        · rename_i hiNot
          have hsp_not : sp.scopedEntrySlots.contains i = false := by
            cases hc : sp.scopedEntrySlots.contains i with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mpr ((hsc_start_sp.2.1 i).mpr (List.contains_iff_mem.mp hc))) hiNot
          have := hv_sc.2 i A hiA; rw [hsp_not] at this; exact this
    have hsc_at_start : ScopedCallbacks.ScopedSlotsAt g.scopedSlots c.start (envOf L d) := by
      intro x hx
      have hlt : x < c.inputs.length := by rw [← hstart_ctx_eq]; exact (hsc_start_sp.1 x hx).1
      obtain ⟨A, hA⟩ : ∃ A, c.inputs[x]? = some A := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hsp_in : sp.scopedEntrySlots.contains x = true :=
        List.contains_iff_mem.mpr ((hsc_start_sp.2.1 x).mp hx)
      have hsc_x : CallEffects.ScopedArg (meaning (reassign G η) A) n W (envOf L d x) := by
        have := hv_sc.2 x A hA; rw [hsp_in] at this; exact this
      have hval_x : isVal (envOf L d x) = true := by
        rcases hsc_x with h1 | ⟨_, _, _, _, _, heq_x, _⟩
        · exact ObjectMerge.meaning_isVal h1
        · rw [heq_x]; rfl
      exact ⟨hval_x, hv_sc.1 x⟩
    have hs_masked : HeapSeparation.Holds c.entrySeparation ρ0m := by
      intro a ha
      obtain ⟨hslot, hpart⟩ := hs a ha
      refine ⟨hslot, fun p hp => ?_⟩
      obtain ⟨hp1, hap⟩ := hpart p hp
      refine ⟨hp1, fun g0 hg0 l1 l2 hl1 hl2 => ?_⟩
      have hAt_sub : ∀ F v loc, HeapSeparation.At F (ScopedCallbacks.maskVal v) loc → HeapSeparation.At F v loc := by
        intro F v loc hat
        cases v with
        | objAt fs cc oid =>
          cases cc with
          | absent => exact hat
          | _ =>
            simp only [ScopedCallbacks.maskVal, ScopedCallbacks.loopFnAt, HeapSeparation.At] at hat
            cases F with
            | none => simp at hat
            | some ks => obtain ⟨f, _, hf⟩ := hat; simp at hf
        | _ => exact hat
      have hl1' : HeapSeparation.At a.fields (envOf L d (c.entrySeparation.depth - 1 - a.slot)) l1 := by
        unfold ρ0m ScopedCallbacks.maskScoped at hl1; split at hl1; exact hAt_sub _ _ _ hl1; exact hl1
      have hl2' : HeapSeparation.At (some [g0]) (envOf L d (c.entrySeparation.depth - 1 - p.1)) l2 := by
        unfold ρ0m ScopedCallbacks.maskScoped at hl2; split at hl2; exact hAt_sub _ _ _ hl2; exact hl2
      exact hap g0 hg0 l1 l2 hl1' hl2'
    have hi_masked : HeapKnowledge.IndexHolds ⟨ρ0m, h⟩ c.entryIndices ρ0m h := by
      intro a ha hcond
      obtain ⟨hs_ns, he_ns, hc_ns⟩ := hsc_start_sp.2.2.1 a ha
      have hcond' : ∀ b, a.cond = some b → tagHolds .truthy (envOf L d b) = !a.negated := by
        intro b hb
        have hns := hc_ns b hb
        have := hcond b hb
        dsimp only [ρ0m, S0] at this
        rwa [ScopedCallbacks.maskScoped_not_mem hns] at this
      have hholds := hi a ha hcond'
      exact (HeapKnowledge.IndexFact.holdsAt_congr (ε := ⟨ρ0m, h⟩) (h := h)
        (fun s hs => ScopedCallbacks.maskScoped_not_mem (hs_ns s hs))).mpr
        ((HeapKnowledge.IndexFact.holdsAt_congr_entry (ε := ⟨envOf L d, h⟩) (ε' := ⟨ρ0m, h⟩) rfl
          (fun s hs => (ScopedCallbacks.maskScoped_not_mem (he_ns s hs)).symm)).mp hholds)
    have hgoal_eq : c.goal.argument ρ0m = c.goal.argument (envOf L d) := by
      cases hg : c.goal with
      | plain _ => rfl
      | guards _ s | asserts _ s =>
        have hns := hsc_start_sp.2.2.2.2 s (by simp [hg, ControlFlow.Goal.slot])
        simp only [ControlFlow.Goal.argument, ρ0m, S0]
        exact ScopedCallbacks.maskScoped_not_mem hns
    let sctx_sp : SelfPolyCtx (reassign G η) W h c.inputs L d sp :=
      { cbSigs := cbSigs
        hcbSigs := hcbSigs
        I_outer := I
        hanch := hanch
        hbound := hbound_I
        hcbOk := hcbOk
        hownNh := hsp_start.2.1 }
    let Pctx : Option PolyCalls.SelfPoly → Type := fun o =>
      match o with | none => PUnit | some sp' => SelfPolyCtx (reassign G η) W h c.inputs L d sp'
    let sctx : Pctx g.selfPoly := hsp_case.symm ▸ (sctx_sp : Pctx (some sp))
    have hsctx_eq : (hsp_case ▸ sctx : Pctx (some sp)) = sctx_sp :=
      (fun {a b : Option PolyCalls.SelfPoly} (heq : a = b) (x : Pctx b) => by
        subst heq; rfl : ∀ {a b : Option PolyCalls.SelfPoly} (heq : a = b) (x : Pctx b),
          (heq ▸ (heq.symm ▸ x : Pctx a) : Pctx b) = x) hsp_case sctx_sp
    have hstartP : ∀ (hq : 0 < n) (ha' : WorldAdm W) (ho' : HeapOk n W h),
        polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs L d ⟨ρ0m, h⟩
          r.ctx r.stated g conf widthFn sctx c.start (envOf L d) h.length ⟨n, W, h, hq, ha', ho'⟩ := by
      intro hq ha' ho'
      refine ⟨⟨r.start.entered η ρ0m h.length ⟨n, W, h, hq, ha', ho'⟩ hv_masked hs_masked hi_masked, Nat.le_refl _⟩,
        hsc_at_start,
        ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩,
        Nat.le_refl _, fun _ _ => rfl,
        oldPublicAt_of_start_poly hstart_conf ho' hpub,
        directPublicAt_of_start_poly hstart_dir ho' hpub,
        PolyCalls.closureAt_of_start hclos_start,
        fun _ => False, confinedWith_of_start hstart_conf,
        fun {sp'} hsp' => by
          have heq_sp : sp' = sp := by rw [hsp_case] at hsp'; exact Option.some.inj hsp'.symm
          subst heq_sp
          exact ⟨{
            links := PolyCalls.linksAt_of_start hce hsp_start.2.2.2
            owned := fun _ => False
            ownedGe := fun _ hf => False.elim hf
            ownedLt := fun _ hf => False.elim hf
            privSub := fun _ hf => False.elim hf
            beforeCb := fun _ _ _ _ h1 h2 => by dsimp only at h1 h2; omega
            interleaved := .refl
            boundsSame := fun B _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
          }⟩⟩
    have hnodes : NodesChecked c.P
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs L d ⟨ρ0m, h⟩
          r.ctx r.stated g conf widthFn sctx)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (polyQres sctx) (fun _ => True) h.length := by
      rw [← hgoal_eq]
      exact hwalk_of η hη W L d ⟨ρ0m, h⟩ h.length sctx ho hρ₀ (fun _ _ => hpub) htbP
    have hsafe_int := graph_postExc_of_nodesChecked (hP ▸ hnodes) polyPreA_adminClosed n W h
      (.goto E K c.start L d comp) (.at c.start (envOf L d)) .goto ha ho
      (GraphCode.goto_refs hgo).1 hρ₀ hstartP
    by_cases hne : c.ensures = []
    · exact SafePostExcV.weaken
        (fun _ _ h' v hq => ⟨by simpa [hsctx_eq, sctx_sp] using hq hsp_case, fun h => absurd hne h⟩)
        (fun _ _ _ _ _ => trivial) (SafePostExcV.iff_lift.mpr hsafe_int)
    · have hsafe_ens := keeps_postExc (hP ▸ hnodes) polyPreA_adminClosed
        (hP ▸ hens_of η hη hne W L d ⟨ρ0m, h⟩ h.length sctx ho hρ₀ (fun _ _ => hpub) htbP)
        (fun _ _ _ h => h) n W h (.goto E K c.start L d comp) (.at c.start (envOf L d)) .goto ha ho
        (GraphCode.goto_refs hgo).1 hρ₀ hstartP (by simp [StateKeeps])
      have hens_congr : ∀ h' v, GraphCode.EnsuresAt c.ensures ⟨ρ0m, h⟩ h' (push v ρ0m) →
          GraphCode.EnsuresAt c.ensures ⟨envOf L d, h⟩ h' (push v (envOf L d)) := by
        intro h' v hens' F hF
        obtain ⟨hs_ns, he_ns⟩ := hsc_start_sp.2.2.2.1 F hF
        exact (HeapKnowledge.IndexFact.holdsAt_congr (ε := ⟨envOf L d, h⟩) (h := h')
          (fun s hs => by
            cases s with
            | zero => rfl
            | succ k =>
              have hns := (hs_ns (k + 1) hs).resolve_left (Nat.succ_ne_zero k)
              simpa [push] using ScopedCallbacks.maskScoped_not_mem (ρ := envOf L d) hns)).mp
          ((HeapKnowledge.IndexFact.holdsAt_congr_entry (ε := ⟨ρ0m, h⟩) (ε' := ⟨envOf L d, h⟩) rfl
            (fun s hs => ScopedCallbacks.maskScoped_not_mem (he_ns s hs))).mp (hens' F hF))
      exact SafePostExcV.weaken
        (fun _ _ h' v ⟨hq1, hq2⟩ => ⟨by simpa [hsctx_eq, sctx_sp] using hq1 hsp_case, fun _ => hens_congr h' v hq2⟩)
        (fun _ _ _ _ _ => trivial)
        (SafePostExcV.iff_lift.mpr (safePostExc_and_both hsafe_int hsafe_ens))

/-- **THE POLYMORPHIC GRAPH THEOREM of the single pass**: proves `Target.RunSoundPoly ι`
from `RecordsSound`, `RecordsChecked`, `NodesYield`, and `LinearNearFuelEq`. -/
theorem run_sound_pass_poly (hrec : RecordsSound ι) (hchk : RecordsChecked ι)
    (hyield : NodesYield ι) (hnear : LinearNearFuelEq) : Target.RunSoundPoly ι :=
  fun _ _ _ _ _ _ _ hacc hpoly hconf hreg hbound hscope hcodes hpolyCodes hsums =>
    run_sound_checked_poly (run_traversedC hrec hchk) hyield hnear
      hacc hpoly hconf hreg hbound hscope hcodes hpolyCodes hsums

end PolySound

end Verification.TolerantFrames
