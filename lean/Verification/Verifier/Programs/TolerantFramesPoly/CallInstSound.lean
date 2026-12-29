module

public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstBounds
public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstCallbacks

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 4: `checkCallInst` Soundness (Rule Inst + Callback-Inv + Callback-Pre)

Assembles `checkCallInst_sound` from the modular sub-proofs:
- `CallInstHelpers`: shared mapEffectSpec / confinement / closure lemmas
- `CallInstCtx`: `CallInstEnv`, `I_inner`, `cbSigs`, and `checkCallInstVar` unpackers
- `CallInstEmbed`: `embedOwnStep`, `joinInline_embed`, `run_props`
- `CallInstBounds`: `anch_inner`, `closed_fresh`, `bound_inner`
- `CallInstCallbacks`: `cbOk_inner`
-/

section CallInstSound

variable {ι : Type} [DecidableEq ι]

/-- **Soundness of `checkCallInst` (Rule Inst + Callback-Inv + Callback-Pre)**. -/
theorem checkCallInst_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)} {g : PolyCalls.Goal}
    {conf : LocalConfinement.Table} {widthFn : Nat → Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {stepEffect : Option (HeapExpressionRules.StepEvidence ι)}
    {ci : PolyCalls.CallInst}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : IndexedHeap} {Priv : Nat → Prop}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hci_find : g.callInsts.find? (·.node == ci.node) = some ci)
    (hchk : PolyCalls.checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci = true)
    (hscoped : ScopedCallbacks.checkGoalScopedNode G images codes sums claims polyCodes g conf ci.node node c stepK deriv stepEffect = true)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hwl : widthFn ci.node = c.context.length)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) s.h)
    (hS : ScopedCallbacks.ScopedSlotsAt g.scopedSlots ci.node ρ)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn ci.node ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf ci.node ρ W₀ ε.heap s.h)
    (hpubEntry : ∀ sp, g.selfPoly = some sp →
      ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (hclos : PolyCalls.ClosureAt g.closures ci.node ρ)
    (hspSt : ∀ {sp} (hsp : g.selfPoly = some sp), SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv) :
    ci.resultSpec.wf = true ∧
    ci.width = c.context.length ∧
    ci.pubSlots.all (conf.at ci.node).publicSlots.contains = true ∧
    ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
      LocalConfinement.isConfArrElemWrite c.context.length (conf.at ci.node) node.expression ||
      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at ci.node)) = false ∧
    SafePostExcV (excOf G) (meaning G c.type)
      (fun k' U' h' u =>
        ci.resultSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h' ∧
        (∀ {sp} (hsp : g.selfPoly = some sp),
          ∃ owned',
            (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
            (∀ loc, owned' loc → loc < h'.length) ∧
            (∀ loc, (hspSt hsp).owned loc → owned' loc) ∧
            ((sp.isBeforeCb ci.node = true ∧
              ci.insts.all (fun | .forwardVar .. | .joinInline .. => false | _ => true) = true) →
              sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
              ∀ loc, ε.heap.length ≤ loc → loc < h'.length → owned' loc) ∧
            CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
              (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' h' ∧
            ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h') ∧
        (0 < s.n - 1 → 0 < k' → WorldAdm U' → HeapOk k' U' h' →
          ∀ (drv' : ProgramCertificates.Evidence ι) (eff' : CallEffects.Effect),
            deriv = some drv' → ExpressionEffects.selectedEffect drv' = some eff' →
            HeapKnowledge.IndexHolds ε (PromiseCalls.ensuresAtoms eff' node.expression)
              (push u (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ)) h'))
      (fun _ _ _ _ => True) s.n s.W s.h (instantiate 0 ρ node.expression) := by
  let S := g.scopedSlots.at ci.node
  let ρm := ScopedCallbacks.maskScoped S ρ
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := by
    intro i hi
    by_cases hmem : i ∈ S
    · exact (hS i hmem).1
    · have hns : S.contains i = false := by
        cases hc : S.contains i with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hmem
      have h := ObjectMerge.meaning_isVal (he.2 i _ (List.getElem?_eq_getElem hi))
      rwa [ScopedCallbacks.maskScoped_not_mem hns] at h
  have hscoped_ρ : ∀ i, Scoped 0 (ρ i) := by
    intro i
    by_cases hmem : i ∈ S
    · exact (hS i hmem).2
    · have hns : S.contains i = false := by
        cases hc : S.contains i with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hmem
      have h := he.1 i
      rwa [ScopedCallbacks.maskScoped_not_mem hns] at h
  cases hder : deriv with
  | none => rw [hder] at hchk; cases hchk
  | some drv =>
    rw [hder] at hchk hscoped
    unfold PolyCalls.checkCallInst at hchk
    cases hexpr : node.expression with
    | invoke fn recvTm argTms =>
      cases fn with
      | var fnSlot =>
        rw [hexpr] at hchk href
        dsimp only at hchk
        split at hchk; · cases hchk
        rename_i hderiv_not_false
        have hderivOk : ((claim drv).term == .invoke (.var fnSlot) recvTm argTms &&
            (claim drv).type == c.type &&
            PromiseCalls.intRefines G c.context (claim drv).context stepK.indices &&
            PolyCalls.polyTree G images stepK codes sums drv) = true := by
          cases h : ((claim drv).term == .invoke (.var fnSlot) recvTm argTms &&
            (claim drv).type == c.type &&
            PromiseCalls.intRefines G c.context (claim drv).context stepK.indices &&
            PolyCalls.polyTree G images stepK codes sums drv) with
          | true => rfl
          | false => simp [h] at hderiv_not_false
        simp only [Bool.and_eq_true, beq_iff_eq] at hderivOk
        obtain ⟨⟨⟨hterm_eq, hty_eq⟩, hint_ref⟩, hpt⟩ := hderivOk
        cases hsel : ExpressionEffects.selectedEffect drv with
        | none => rw [hsel] at hchk; cases hchk
        | some eff =>
          cases hptys : PolyCalls.polyDerivParamTys drv with
          | none => rw [hsel, hptys] at hchk; cases hchk
          | some paramTys =>
            rw [hsel, hptys] at hchk
            dsimp only at hchk
            cases hpe : eff.poly with
            | none => rw [hpe] at hchk; cases hchk
            | some calleePe =>
              rw [hpe] at hchk
              dsimp only at hchk
              split at hchk; · cases hchk
              rename_i hlen_insts
              have hlen_eq : ci.insts.length = calleePe.bounds.length := by simpa using hlen_insts
              split at hchk; · cases hchk
              rename_i hci_w
              have hci_width : ci.width = c.context.length := by simpa using hci_w
              split at hchk; · cases hchk
              rename_i hcbs_lt
              have hcbs_lt' : calleePe.callbacks.all (fun cb => cb.effectVar < calleePe.bounds.length) = true := by
                simpa using hcbs_lt
              split at hchk; · cases hchk
              rename_i hpub_ok
              have hpub_sub : ci.pubSlots.all (conf.at ci.node).publicSlots.contains = true := by
                simpa using hpub_ok
              cases hown_map : PolyCalls.mapCallEffectSpec G c.context (.invoke (.var fnSlot) recvTm argTms) calleePe.own with
              | none => rw [hown_map] at hchk; cases hchk
              | some ownAtCaller =>
                rw [hown_map] at hchk
                dsimp only at hchk
                have hown_bnd_eq : ∀ modLoc' h' l,
                    ownAtCaller.bnd modLoc' ρ h' l =
                    calleePe.own.bnd modLoc' (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) h' l := by
                  intro modLoc' h' l
                  refine PolyCalls.mapEffectSpecWithEmpty_bnd hown_map (fun _ _ hs => callArgSlotOf_env hs) modLoc' h' l ?_
                  intro pos hempty r hrt
                  have hmask_null : ∀ s, (ρm s = .undef ∨ ρm s = .nul) → (ρ s = .undef ∨ ρ s = .nul) := by
                    intro s htm
                    by_cases hsm : s ∈ S
                    · have : ScopedCallbacks.maskVal (ρ s) = .undef ∨ ScopedCallbacks.maskVal (ρ s) = .nul := by
                        simpa [ρm, ScopedCallbacks.maskScoped, hsm] using htm
                      cases hρs : ρ s <;> simp [ScopedCallbacks.maskVal, ScopedCallbacks.loopFnAt, hρs] at this
                      · exact .inr rfl
                      · exact .inl rfl
                      · rename_i cc _; cases cc <;> simp at this
                    · have : ρm s = ρ s := ScopedCallbacks.maskScoped_not_mem (by
                        cases hc : S.contains s with
                        | false => rfl
                        | true => exact absurd (List.contains_iff_mem.mp hc) hsm)
                      rwa [this] at htm
                  have hce_null : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) pos = .undef ∨
                      callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) pos = .nul := by
                    have hcheck : ∀ t, (match t with
                        | .nul | .undef => true
                        | .var s =>
                          let T := c.context.getD s []
                          s < c.context.length && (T.all fun i => G.plain i) && PolyCalls.isUndefOrNulTy G T
                        | _ => false) = true →
                        instantiate 0 ρ t = .undef ∨ instantiate 0 ρ t = .nul := by
                      intro t ht
                      cases t with
                      | nul => exact .inr rfl
                      | undef => exact .inl rfl
                      | var s =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                        obtain ⟨⟨hs, hpl⟩, hnu⟩ := ht
                        have hty := he.2 s _ (List.getElem?_eq_getElem hs)
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hpl hnu
                        exact hmask_null s (PolyCalls.isUndefOrNulTy_sound hpl hnu hty)
                      | _ => simp at ht
                    cases pos with
                    | zero =>
                      simp only [PolyCalls.callArgIsEmpty] at hempty
                      simpa [CallEffects.callEnv] using hcheck recvTm hempty
                    | succ i =>
                      simp only [PolyCalls.callArgIsEmpty] at hempty
                      cases hget : argTms[i]? with
                      | none => simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget]
                      | some t =>
                        rw [hget] at hempty
                        have hgetm : (argTms.map (instantiate 0 ρ))[i]? = some (instantiate 0 ρ t) := by simp [hget]
                        simpa [CallEffects.callEnv, List.getD_eq_getElem?_getD, hgetm] using hcheck t hempty
                  exact PolyCalls.rootedRegion_mem_false_of_nullish hrt hce_null modLoc' h' l
                have ⟨hown_dflt_eq, hown_mod_eq⟩ := PolyCalls.mapEffectSpecWithEmpty_dflt_hasModState_iff hown_map
                have ⟨hownEmbed, hchk⟩ := (show ∀ {b e : Bool}, (if (!b) = true then false else e) = true → b = true ∧ e = true from
                  fun {b e} h => by cases b <;> simp at h ⊢; exact h) hchk
                split at hchk
                · cases hchk
                · rename_i varSpecs hmapM
                  obtain ⟨hchk, hpres_same⟩ := Bool.and_eq_true_iff.mp hchk
                  obtain ⟨hchk, hres_wf⟩ := Bool.and_eq_true_iff.mp hchk
                  obtain ⟨hchk, hres_eq⟩ := Bool.and_eq_true_iff.mp hchk
                  obtain ⟨hchk, hmodGuardAll⟩ := Bool.and_eq_true_iff.mp hchk
                  obtain ⟨hchk, hfreshAnchAll⟩ := Bool.and_eq_true_iff.mp hchk
                  obtain ⟨hnotConfCall, hensNonScoped⟩ := Bool.and_eq_true_iff.mp hchk
                  have hnotConfCall : LocalConfinement.confinedCallNormal G images codes sums c node stepK (some drv) (conf.at ci.node) = false :=
                    Bool.not_eq_true' _ |>.mp hnotConfCall
                  have hres_eq : ci.resultSpec = varSpecs.foldl combineSpecs ownAtCaller := beq_iff_eq.mp hres_eq
                  simp only [ScopedCallbacks.checkGoalScopedNode] at hscoped
                  obtain ⟨hscoped, hciScopedOk⟩ := Bool.and_eq_true_iff.mp hscoped
                  obtain ⟨hscoped, _⟩ := Bool.and_eq_true_iff.mp hscoped
                  obtain ⟨hneOk, _⟩ := Bool.and_eq_true_iff.mp hscoped
                  simp only [hci_find, hexpr, Option.bind_some, hsel, hpe] at hciScopedOk
                  have hneOk' := hneOk
                  unfold ScopedCallbacks.checkScopedNode at hneOk'
                  dsimp only at hneOk'
                  simp only [hci_find] at hneOk'
                  have hslotsOk : (S.all (· < c.context.length) &&
                      (conf.at ci.node).owned.all (!S.contains ·) &&
                      (conf.at ci.node).ownedArr.all (!S.contains ·) &&
                      (conf.at ci.node).ownedSpines.all (!S.contains ·) &&
                      (conf.at ci.node).freshFields.all (!S.contains ·)) = true ∧
                      ScopedCallbacks.specMentionsNone S ci.resultSpec = true ∧
                      ∃ resS, ScopedCallbacks.checkScopedExpr G g ci.node c node (some drv) stepEffect = some resS := by
                    have hne_parts : ∀ {b1 b2 : Bool}, (if b1 then false else b2) = true → b1 = false ∧ b2 = true := by
                      intro b1 b2 hb; cases b1 with | true => cases hb | false => exact ⟨rfl, hb⟩
                    obtain ⟨hbad, hcont_ne⟩ := hne_parts hneOk'
                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
                    refine ⟨hbad.1.1, hbad.1.2, ?_⟩
                    cases hce : ScopedCallbacks.checkScopedExpr G g ci.node c node (some drv) stepEffect with
                    | none => rw [hce] at hcont_ne; cases hcont_ne
                    | some resS => exact ⟨resS, rfl⟩
                  obtain ⟨hdisj_all, hres_ns, resS, hce_some⟩ := hslotsOk
                  simp only [Bool.and_eq_true] at hdisj_all
                  obtain ⟨⟨⟨⟨_, hdisj_o⟩, hdisj_a⟩, hdisj_sp⟩, hdisj_ff⟩ := hdisj_all
                  have hcf_m : LocalConfinement.ConfinedWith conf widthFn ci.node ρm ε.heap.length s.h Priv :=
                    ScopedCallbacks.confinedWith_maskScoped hdisj_o hdisj_a hdisj_sp hcf
                  have hold_m : LocalConfinement.OldPublicAt conf ci.node ρm W₀ ε.heap s.h :=
                    ScopedCallbacks.oldPublicAt_maskScoped hdisj_ff hold
                  have hρ_m : RootsOk s.W ρm := ScopedCallbacks.rootsOk_maskScoped hρ
                  have ⟨hfn_ns, hrecv_ns, hargs_sc, hpre_sc⟩ :
                      ScopedCallbacks.tmMentionsAny S 0 (.var fnSlot) = false ∧
                      ScopedCallbacks.tmMentionsAny S 0 recvTm = false ∧
                      (∀ i a, argTms[i]? = some a → ScopedCallbacks.tmMentionsAny S 0 a = false ∨
                        ∃ s, a = .var s ∧ calleePe.callbacks.any (fun cb => cb.param == i && cb.nonEscaping) = true) ∧
                      eff.pre.all (fun F => (F.slots ++ F.entrySlots).all fun pos =>
                        pos == 0 || match argTms[pos - 1]? with | some t => !ScopedCallbacks.tmMentionsAny S 0 t | none => true) = true := by
                    cases htm : ScopedCallbacks.tmMentionsAny S 0 (.invoke (.var fnSlot) recvTm argTms) with
                    | false =>
                      simp only [ScopedCallbacks.tmMentionsAny, Bool.or_eq_false_iff] at htm
                      have hargs_f : ∀ a ∈ argTms, ScopedCallbacks.tmMentionsAny S 0 a = false := by
                        have hgen : ∀ ts : List Tm, ScopedCallbacks.tmMentionsAnyList S 0 ts = false →
                            ∀ a ∈ ts, ScopedCallbacks.tmMentionsAny S 0 a = false := by
                          intro ts; induction ts with
                          | nil => intro _ _ ha; cases ha
                          | cons x xs ih =>
                            intro h a ha
                            simp only [ScopedCallbacks.tmMentionsAnyList, Bool.or_eq_false_iff] at h
                            rcases List.mem_cons.mp ha with rfl | ha'
                            · exact h.1
                            · exact ih h.2 a ha'
                        exact hgen argTms htm.2
                      refine ⟨htm.1.1, htm.1.2, fun i a ha => .inl (hargs_f a (List.mem_of_getElem? ha)), ?_⟩
                      rw [List.all_eq_true]; intro F _; rw [List.all_eq_true]; intro pos _
                      cases pos with
                      | zero => rfl
                      | succ idx =>
                        simp only [show (idx + 1 == 0) = false from rfl, Bool.false_or, Nat.add_sub_cancel]
                        cases hg : argTms[idx]? with
                        | none => rfl
                        | some a => simp [hargs_f a (List.mem_of_getElem? hg)]
                    | true =>
                      unfold ScopedCallbacks.checkScopedExpr at hce_some
                      dsimp only at hce_some
                      rw [hexpr] at hce_some
                      dsimp only [S] at htm
                      rw [htm] at hce_some
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        hci_find, Option.isSome_some, Option.bind_some, hsel, hpe] at hce_some
                      have hite_opt : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
                          (if b then x else none) = some y → b = true ∧ x = some y := by
                        intro α b x y hb; cases b with | false => cases hb | true => exact ⟨rfl, hb⟩
                      obtain ⟨hfr_ok, hce_in⟩ := hite_opt hce_some
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfr_ok
                      obtain ⟨hap_ok, _⟩ := hite_opt hce_in
                      simp only [Bool.and_eq_true] at hap_ok
                      refine ⟨by simpa [ScopedCallbacks.tmMentionsAny, S] using hfr_ok.1.1, hfr_ok.1.2, ?_, hap_ok.2⟩
                      intro i a ha
                      have hmem_z : (a, i) ∈ argTms.zipIdx := by
                        rw [List.mem_iff_getElem]
                        have hi := (List.getElem?_eq_some_iff.mp ha).1
                        exact ⟨i, by simp [hi], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp ha).2]⟩
                      have h1 := List.all_eq_true.mp hap_ok.1 (a, i) hmem_z
                      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
                      rcases h1 with hnm | hvar
                      · exact .inl hnm
                      · cases a with
                        | var s' => exact .inr ⟨s', rfl, hvar⟩
                        | _ => cases hvar
                  have hnot_flag : ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
                      LocalConfinement.isConfArrElemWrite c.context.length (conf.at ci.node) node.expression ||
                      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at ci.node)) = false := by
                    rw [hder, hexpr]
                    unfold LocalConfinement.isConfArrElemWrite
                    simp [Purity.inspectTerm, isVal, hnotConfCall]
                  refine ⟨hres_wf, hci_width, hpub_sub, by rwa [hder, hexpr] at hnot_flag, ?_⟩
                  obtain ⟨_, hvs_get⟩ := list_zipIdx_mapM_getElem? hmapM
                  have heR : EnvOk G (claim drv).context ρm s.n s.W :=
                    PromiseCalls.envOk_intRefines hint_ref he hkS.2.2.2.2.2
                  obtain ⟨fnV, rV, argsV, hinv_eq, hfnV, _, _, _, _, _, hpolyRun⟩ :=
                    polyTree_sound hpt hsel hpe hptys hcodes hsums heR hkS hS
                      (by rw [hterm_eq]; exact hfn_ns)
                      (by rw [hterm_eq]; exact hrecv_ns)
                      (by rw [hterm_eq]; exact hargs_sc)
                      (by rw [hterm_eq]; exact hpre_sc)
                      s.adm s.ok (hterm_eq.symm ▸ href)
                  have hinv_expr : instantiate 0 ρ (.invoke (.var fnSlot) recvTm argTms) = .invoke fnV rV argsV := by
                    rw [← hterm_eq]; exact hinv_eq
                  have hparts_eq : fnV = ρ fnSlot ∧ rV = instantiate 0 ρ recvTm ∧ argsV = argTms.map (instantiate 0 ρ) := by
                    simp only [instantiate, instantiateArgs_eq_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
                      Tm.invoke.injEq] at hinv_expr
                    exact ⟨hinv_expr.1.symm, hinv_expr.2.1.symm, hinv_expr.2.2.symm⟩
                  obtain ⟨rfl, rfl, rfl⟩ := hparts_eq
                  let E : CallInstEnv k₀ ι :=
                    { G, images, codes, sums, claims, inputs, polyCodes, g, conf, widthFn, node, c, stepK, ci,
                      W₀, L, d, ε, ρ, s, Priv, sctx, drv, fnSlot, recvTm, argTms, eff, paramTys, calleePe,
                      ownAtCaller, varSpecs, hci_find, hexpr, hsel, hpe, hpolyCodes, hwl, hok₀, hρ₀, he, hkS,
                      hS, hρ, hle_n, hwext, hm₀, hroles, hcf, hold, hpubEntry, hclos, hspSt, hval_lt, hscoped_ρ,
                      hfnV, hlen_eq, hci_width, hcbs_lt', hpub_sub, hown_bnd_eq, hown_dflt_eq, hown_mod_eq,
                      hownEmbed := by
                        cases hsp : g.selfPoly with
                        | none => rfl
                        | some sp => rw [hsp] at hownEmbed; exact hownEmbed
                      hfreshAnchAll, hmodGuardAll, hres_eq, hres_wf, hpres_same, hciScopedOk,
                      hres_ns, hcf_m, hold_m, hρ_m, hvs_get }
                  have hrun_safe := hpolyRun E.I_inner E.cbSigs E.hcbSigs E.anch_inner E.bound_inner E.cbOk_inner
                  rw [← hty_eq, ← hterm_eq, hres_eq]
                  refine SafePostExcV.weaken (fun k' V' h' u ⟨hcallPost, ⟨owned_fin, hrun_fin⟩⟩ => ?_)
                    (fun _ _ _ _ _ => trivial) hrun_safe
                  obtain ⟨htot_fin, hsp_fin⟩ := E.run_props hrun_fin
                  refine ⟨htot_fin, (fun {sp} hsp => ?_), fun hn' hk' hV' hh' drv' eff' hdrv' hsel' => ?_⟩
                  · obtain ⟨owned', hge', hlt', hsub', _, hbef', hint', hsame'⟩ := hsp_fin hsp
                    exact ⟨owned', hge', hlt', fun loc ho => hsub' loc (.inl ho), hbef', hint', hsame'⟩
                  · cases hdrv'; rw [hsel] at hsel'; cases hsel'
                    rw [hterm_eq]
                    have hcp := hcallPost hn' hk' hV' hh'
                    have hens_real : HeapKnowledge.IndexHolds ε (PromiseCalls.ensuresAtoms eff (.invoke (.var fnSlot) recvTm argTms)) (push u ρ) h' :=
                      PromiseCalls.ensuresAtoms_holds (fun F hF hne => by
                        simpa [ExpressionEffects.receiverOf, ExpressionEffects.actualsOf, instantiate, instantiateArgs_eq_map] using
                          (HeapKnowledge.IndexFact.holdsAt_entry hne _).mp (CallEffects.Effect.callPost_ensures hF hcp))
                    intro a ha _
                    have hcond_none : a.cond = none := by
                      have haux : ∀ (e0 : CallEffects.Effect) (t0 : Tm) (x0 : HeapKnowledge.IndexAtom),
                          x0 ∈ PromiseCalls.ensuresAtoms e0 t0 → x0.cond = none := by
                        intro e0 t0 x0 hx0
                        unfold PromiseCalls.ensuresAtoms at hx0
                        split at hx0
                        · simp only [HeapKnowledge.mapIndices, List.mem_filterMap, List.mem_map, List.mem_filter] at hx0
                          obtain ⟨_, ⟨F0, _, rfl⟩, hmap⟩ := hx0
                          unfold HeapKnowledge.mapIndex at hmap
                          dsimp only at hmap
                          cases hmf : F0.mapM (PromiseCalls.ensuresSlot _ _) with
                          | none => rw [hmf] at hmap; cases hmap
                          | some F1 => rw [hmf] at hmap; cases hmap; rfl
                        · cases hx0
                      exact haux eff _ a ha
                    have h1 := List.all_eq_true.mp hensNonScoped a ha
                    refine (HeapKnowledge.IndexFact.holdsAt_congr (fun sl hsl => ?_)).mp
                      (hens_real a ha (fun _ hb => by rw [hcond_none] at hb; cases hb))
                    have h2 := List.all_eq_true.mp h1 sl hsl
                    cases sl with
                    | zero => rfl
                    | succ sl' =>
                      simp only [show (sl' + 1 == 0) = false from rfl, Bool.false_or, Nat.add_sub_cancel,
                        Bool.not_eq_true'] at h2
                      exact (ScopedCallbacks.maskScoped_not_mem h2).symm
      | _ => rw [hexpr] at hchk; simp at hchk
    | _ => rw [hexpr] at hchk; simp at hchk

end CallInstSound

end Verification.TolerantFrames
