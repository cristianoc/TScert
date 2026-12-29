module

public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstEmbed

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 4e: Callback invocation soundness (`cbOk_inner`) -/

section CallInstCallbacks

variable {ι : Type} [DecidableEq ι] {k₀ : Nat}

namespace CallInstEnv

variable (E : CallInstEnv k₀ ι)

private theorem cbRowMatches_of_cbSig {param : Nat} {e : CodeEntry ι}
    {m' : Nat} {V' : WorldT m'} {r_c : Val} {args_c : List Val}
    (hmatch : (match extractCbArrowUnique E.G (E.paramTys.getD param []) with
      | some sig => PolyCalls.cbRowMatches E.G e sig
      | none => false) = true)
    (hr_sig : (E.cbSigs param).1 m' V' r_c)
    (ha_sig : (E.cbSigs param).2.1 m' V' args_c) :
    meaning E.G e.row.receiver m' V' r_c ∧
    ArgsShort (e.row.arguments.map (meaning E.G)) m' V' (args_c.take e.row.arguments.length) ∧
    (∀ k'' V'' u, meaning E.G e.row.result k'' V'' u → (E.cbSigs param).2.2 k'' V'' u) := by
  dsimp only [cbSigs] at hr_sig ha_sig ⊢
  cases hu0 : extractCbArrowUnique E.G (E.paramTys.getD param []) with
  | none => rw [hu0] at hmatch; cases hmatch
  | some sig =>
    rcases sig with ⟨rc_s, args_s, res_s⟩
    rw [hu0] at hmatch hr_sig ha_sig
    dsimp only at hmatch hr_sig ha_sig ⊢
    obtain ⟨hrc_m, hargs_m, hres_m⟩ := PolyCalls.cbRowMatches_result (G := E.G) hmatch
    exact ⟨hrc_m ▸ hr_sig.2, hargs_m m' V' args_c ha_sig, hres_m⟩

/-- Calling any callback of `E.calleePe` from an `Interleaved` state safely invokes the
instantiated callback (closed closure, forwarded outer callback, or inline wrapper) and
establishes `E.I_inner cb.effectVar`. -/
theorem cbOk_inner : ∀ cb ∈ E.calleePe.callbacks,
    let cbVal := E.callEnvInner (cb.param + 1)
    cbVal ≠ .undef → cbVal ≠ .nul →
    ∀ (m' : Nat) (hm' : m' < E.s.n) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') E.s.W) V' →
      WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cbVal →
        CallEffects.Interleaved E.calleePe.own E.I_inner E.calleePe.bounds.length
          (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h h₁
          (E.calleePe.noLeakOf (E.ρ E.fnSlot)) →
        (∀ B, E.calleePe.bounds[cb.effectVar]? = some B →
          B.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h h₁) →
        ∀ r_c, isVal r_c = true → (E.cbSigs cb.param).1 m' V' r_c → RefsOk V' r_c →
        ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
          (E.cbSigs cb.param).2.1 m' V' args_c →
          cb.PreHolds (E.argTms.map (instantiate 0 E.ρ)) r_c args_c h₁ →
          ∃ res_c, CallArguments.Invoke ⟨cbVal, r_c, args_c⟩ res_c ∧
            SafePostExcV (excOf E.G) (E.cbSigs cb.param).2.2
              (fun _ _ h₂ _ => E.I_inner cb.effectVar r_c args_c h₁ h₂)
              (fun _ _ _ _ => True) m' V' h₁ res_c := by
  intro cb hcb cbVal hne_u hne_n m' hm' V' hW' hadm' h₁ hok₁ hcbR ⟨owned_1, hrun_1⟩ hBsame
    r_c hr_val hr_sig hr_ref args_c ha_val ha_ref ha_sig hpre_c
  have hk_lt : cb.effectVar < E.ci.insts.length := by
    rw [E.hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp E.hcbs_lt' cb hcb)
  obtain ⟨ik, hik⟩ : ∃ ik, E.ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
  obtain ⟨vs_i, hvs_i, hcv⟩ := E.hvs_get cb.effectVar ik hik
  have hcb_in_k : cb ∈ E.calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
    List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
  have hcbs_ne : (E.calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty = false := by
    cases h : (E.calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty with
    | false => rfl
    | true => rw [List.isEmpty_iff.mp h] at hcb_in_k; cases hcb_in_k
  have hinert_cb : E.InertArgs cb.effectVar r_c args_c := by
    intro hall_in P
    have hin1 := List.all_eq_true.mp hall_in cb hcb_in_k
    dsimp only [cbSigs] at hr_sig ha_sig
    cases hu : extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
    | none => rw [hu] at hr_sig; exact False.elim hr_sig
    | some pair =>
      rw [hu] at hr_sig ha_sig
      have ⟨h1, h2⟩ := PolyCalls.isInertCbParam_sound hin1 (extractCbArrowUnique_exists hu) P
      exact ⟨h1 m' V' r_c hr_sig, h2 m' V' args_c ha_sig⟩
  have hsc_1 : CallEffects.HeapScoped h₁ := heapOk_scoped hok₁
  have hmod_V' : ∀ m, m < E.s.h.length → isConfined V' m = isConfined E.s.W m ∧ isFieldLoc V' m = isFieldLoc E.s.W m :=
    wext_worldPreds_eq E.s.ok hW'
  have hframed_supp : ∀ fs ∈ E.g.framedAt (some E.conf) E.ci.node, fs.SupportedIn E.stepK E.ρm E.s.h h₁ := by
    intro fs hfs
    have htot_m : E.ci.resultSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρm E.s.h h₁ :=
      (specMentionsNone_holds_maskScoped E.hres_ns _ _ _).mpr (E.hres_eq ▸ (E.run_props hrun_1).1)
    have hmod_c : ∀ loc, loc < E.ε.heap.length → isConfined E.s.W loc = isConfined E.W₀ loc :=
      fun loc hlt => isConfined_of_roles_eq E.hroles hlt
    unfold PolyCalls.Goal.framedAt at hfs
    simp only [E.hci_find] at hfs
    split at hfs
    · rename_i hpo
      simp only [List.mem_append, List.mem_singleton] at hfs
      rcases hfs with rfl | rfl
      · exact modSpec_supportedIn_of_holds E.hres_wf htot_m hmod_c (CallEffects.WorldPreds.fieldOk_ofWorld E.s.W) E.hpub_sub E.hkS E.hρ_m E.hcf_m E.hold_m
      · rw [E.hci_width, ← E.hwl]
        exact outside_supportedIn_of_privOwned hpo htot_m E.hcf_m E.stepK
    · simp only [List.mem_singleton] at hfs
      subst hfs
      exact modSpec_supportedIn_of_holds E.hres_wf htot_m hmod_c (CallEffects.WorldPreds.fieldOk_ofWorld E.s.W) E.hpub_sub E.hkS E.hρ_m E.hcf_m E.hold_m
  have hmem_zi : (ik, cb.effectVar) ∈ E.ci.insts.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨cb.effectVar, by simp [hk_lt], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp hik).2]⟩
  have hci_k_ok := List.all_eq_true.mp E.hciScopedOk (ik, cb.effectVar) hmem_zi
  dsimp only at hci_k_ok
  cases ik with
  | empty =>
    unfold checkCallInstVar at hcv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
    obtain ⟨_, _, _, _, hcv⟩ := hcv
    obtain ⟨hok_e, _⟩ := opt_ite_some_none hcv
    have h1 := List.all_eq_true.mp hok_e cb hcb_in_k
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    cases harg : E.argTms[cb.param]? with
    | none =>
      have hcb_u : cbVal = .undef := by
        simp [cbVal, callEnvInner, callEnv, List.getD_eq_getElem?_getD, harg]
      exact absurd hcb_u hne_u
    | some a =>
      rw [harg] at h2
      have hcb_a : cbVal = instantiate 0 E.ρ a := by
        simp [cbVal, callEnvInner, callEnv, List.getD_eq_getElem?_getD, harg]
      cases a with
      | undef => exact absurd (by simpa [instantiate] using hcb_a) hne_u
      | nul => exact absurd (by simpa [instantiate] using hcb_a) hne_n
      | var sl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨hsl, hpl⟩, huon⟩ := h2
        have hcb_sl : cbVal = E.ρ sl := by simpa [instantiate] using hcb_a
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl, Option.getD_some] at hpl huon
        rcases PolyCalls.isUndefOrNulTy_sound hpl huon (E.he.2 sl _ (List.getElem?_eq_getElem hsl)) with hu | hn
        · have hne_m : E.ρm sl ≠ .undef := by
            have hne_r : E.ρ sl ≠ .undef := hcb_sl ▸ hne_u
            unfold ρm ScopedCallbacks.maskScoped
            split
            · exact ScopedCallbacks.maskVal_ne_undef_iff.mpr hne_r
            · exact hne_r
          exact absurd hu hne_m
        · have hne_m : E.ρm sl ≠ .nul := by
            have hne_r : E.ρ sl ≠ .nul := hcb_sl ▸ hne_n
            unfold ρm ScopedCallbacks.maskScoped
            split
            · exact ScopedCallbacks.maskVal_ne_nul_iff.mpr hne_r
            · exact hne_r
          exact absurd hn hne_m
      | _ => cases h2
  | closed spec cbSlot polyCodeIdx =>
    obtain ⟨_, _, _, pce, codeSpec, orig, _, _, hpce, hpcek, _, horig, horigOk, hcbsOk, hmapCap, _⟩ :=
      E.unpack_closed hcv
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    simp only [hpce, horig, Bool.and_eq_true] at hci_k_ok
    obtain ⟨hcap_ns, hfacts_all⟩ := hci_k_ok
    have hfacts_ok := List.all_eq_true.mp hfacts_all cb hcb_in_k
    have hcb_eq : cbVal = E.ρ cbSlot :=
      (callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1)
        (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
    obtain ⟨fs, oid, hcl_eq⟩ := E.hclos cbSlot orig (List.mem_of_find?_eq_some horig)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
    obtain ⟨⟨⟨⟨⟨⟨⟨ha_eq, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, hzip_cap⟩ := horigOk
    have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
        pce.entry.start (orig.capSlots.map E.ρ) .call false orig.comp) oid := by
      rw [hcb_eq, hcl_eq, ha_eq, he_eq, hk_eq, hst_eq, hkd_eq, hrst_eq]
    have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
        (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
          (orig.capSlots.map E.ρ) cbVal false orig.comp r_c args_c) := by
      rw [hcb_obj]; exact .graph hr_val ha_val rfl
    refine ⟨_, hinv, ?_⟩
    have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
        pce.entry.start (orig.capSlots.map E.ρ) cbVal false orig.comp r_c args_c) :=
      graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
    have hzip_cap' : ∀ x ∈ orig.capSlots.zip pce.entry.captures,
        (decide (x.1 < E.c.context.length) && (E.c.context.getD x.1 [] == x.2)) = true := fun x hx => by
      have := hzip_cap x hx; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢; exact this
    have hcaps_val : ∀ c ∈ orig.capSlots.map E.ρ, isVal c = true :=
      closure_capSlots_vals E.hval_lt hlen_cap hzip_cap'
    have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map E.ρ).length),
        meaning E.G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map E.ρ)[i] := by
      intro i hi
      simp only [List.length_map] at hi
      have hi' : i < pce.entry.captures.length := by omega
      have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
      simp only [decide_eq_true_eq] at hz
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
      have hns_i : (E.g.scopedSlots.at E.ci.node).contains orig.capSlots[i] = false :=
        Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hcap_ns orig.capSlots[i] (List.getElem_mem hi))
      have hty_s := E.he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
      rw [ScopedCallbacks.maskScoped_not_mem hns_i] at hty_s
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
      rw [← hz.2]
      exact (meaning_adm E.G _).mono m' _ V' hW' _
        ((meaning_adm E.G _).down_le E.s.n m' (Nat.le_of_lt hm') E.s.W _ hty_s)
    have ⟨hr_e, ha_e, hres_sub⟩ := E.cbRowMatches_of_cbSig h1.2 hr_sig ha_sig
    have hpce_s := (E.hpolyCodes pce (List.mem_of_getElem? hpce)).2
    rw [hpcek] at hpce_s
    have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map E.ρ) cbVal orig.comp
      hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ E.hscoped_ρ cbSlot) hge_ref hr_e ha_e
      (by simp [hlen_cap]) hcaps_ty
      (ScopedCallbacks.checkScopedFactsAtCall_sound hfacts_ok E.hkS hframed_supp hpre_c)
    have hsafe_anch := invoke_anchored_safe hadm' hok₁ hinv hsafe_raw
    refine SafePostExcV.consequence_below' (fun _ _ _ u hu => hu)
      (fun k'' _ V'' u hu => hres_sub k'' V'' u hu)
      (fun k'' _ V'' h₂ u ⟨hspec_c, hlen_12, hanch_12⟩ => ?_)
      (fun _ _ _ _ _ _ => trivial) hsafe_anch
    dsimp only [I_inner]
    rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
    refine ⟨hinert_cb, hsc_1, hlen_12, ⟨CallEffects.WorldPreds.ofWorld V', hmod_V', ?_⟩, hcb_eq ▸ hanch_12⟩
    exact (mapEffectSpec_holds_iff hmapCap (fun _ _ hpos => closure_capSlots_env hpos)).mpr hspec_c
  | forwardVar outerVar cbLinkParam freshOwnedSlots =>
    obtain ⟨_, _, sp, B_out, B_outAt, es, oArr, _, _, hsp, hB_out, hB_outAt, _, hes, hoArr, _, hcbsOk⟩ :=
      E.unpack_forwardVar hcv
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    simp only [hsp] at hci_k_ok
    have hfwd_ok := List.all_eq_true.mp hci_k_ok cb hcb_in_k
    cases harg : E.argTms[cb.param]? with
    | none => rw [harg] at h1; cases h1
    | some a =>
      rw [harg] at h1
      cases a with
      | var s' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
        obtain ⟨⟨⟨rfl, hlink⟩, harr_eq⟩, _⟩ := h1
        let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
        have hcb_eq : cbVal = envOf E.L E.d es := by
          dsimp only [cbVal, callEnvInner]
          rw [← callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1) (s := s')
            (by simp [PolyCalls.callArgSlotOf, harg])]
          exact hst.links.1 s' es hlink
        have hes_mem := cbEntrySlots_mem_of_find hes
        obtain ⟨_, hsp_1⟩ := E.run_props hrun_1
        obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
        have hsig_eq : ((E.cbSigs cb.param).1 m' V' r_c ∧ (E.cbSigs cb.param).2.1 m' V' args_c →
            ((hsp ▸ E.sctx).cbSigs es).1 m' V' r_c ∧ ((hsp ▸ E.sctx).cbSigs es).2.1 m' V' args_c) ∧
            ((hsp ▸ E.sctx).cbSigs es).2.2 = (E.cbSigs cb.param).2.2 := by
          have hcb_out_sig := (hsp ▸ E.sctx).hcbSigs (outerVar, es) hes_mem
          obtain ⟨hrc_eq, harg_eq, hres_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
          refine ⟨fun ⟨hr1, ha1⟩ => ?_, ?_⟩
          · dsimp only [cbSigs] at hr1 ha1
            rw [harr_eq] at hr1 ha1
            rw [hrc_eq, harg_eq]; exact ⟨hr1, ha1⟩
          · dsimp only [cbSigs]; rw [harr_eq, hres_eq]
        obtain ⟨hr_o, ha_o⟩ := hsig_eq.1 ⟨hr_sig, ha_sig⟩
        have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' E.hle_n
        have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) E.W₀) V' :=
          WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') E.hwext) hW'
        have hpre_out : sp.cbPreHolds (outerVar, es) (Target.selfCallEnv sp.receiverless E.L E.d) r_c args_c h₁ := by
          intro c0 hc0 hev0 _
          exact ScopedCallbacks.checkForwardPre_sound hfwd_ok
            (fun pOut s0 hl0 => by
              have h1 := hst.links.1 s0 (if sp.receiverless then pOut else pOut + 1) hl0
              cases hr : sp.receiverless <;> simp [Target.selfCallEnv, hr] at h1 ⊢ <;> exact h1)
            hpre_c c0 hc0 hev0
        obtain ⟨res_c, hinv, hsafe⟩ := (hsp ▸ E.sctx).hcbOk (outerVar, es) hes_mem
          (hcb_eq ▸ hne_u) (hcb_eq ▸ hne_n) m' hm'_lt V' hW'_0 hadm' h₁ hok₁ (hcb_eq ▸ hcbR)
          ⟨owned_a, hint_a⟩ (fun B hB' => hsame_a B (List.mem_of_getElem? hB'))
          r_c hr_val hr_o hr_ref args_c ha_val ha_ref ha_o hpre_out
        have hsafe_st := PolyCalls.safePostExcV_with_steps hsafe
        rw [hsig_eq.2] at hsafe_st
        refine ⟨res_c, hcb_eq ▸ hinv, SafePostExcV.weaken (fun k'' V'' h₂ u ⟨hIo, _, _, hsteps⟩ => ?_)
          (fun _ _ _ _ _ => trivial) hsafe_st⟩
        dsimp only [I_inner]
        rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
        exact ⟨hinert_cb, sp, hsp, hIo, steps_length_le_poly hsteps⟩
      | _ => cases h1
  | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
    obtain ⟨_, _, sp, B_out, B_outAt, es, oArr, pce, codeExtra, capCbIdx, codeBound, capNonEscaping, orig, outerCbSlot,
      _, _, hsp, hB_out, hB_outAt, hvs_eq, hes, hoArr, hpce, hpcek, _, horig, houterCb,
      horigOk, hmapEx, hmapBd, hextraNh, hextraDflt, _, hembedOk, _, hcbsOk⟩ := E.unpack_joinInline hcv
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    simp only [hsp, hpce, horig, hpcek, Bool.and_eq_true] at hci_k_ok
    obtain ⟨houterPreEmpty, hcapOk, hfacts_all⟩ := hci_k_ok
    have hfacts_ok := List.all_eq_true.mp hfacts_all cb hcb_in_k
    have hcb_eq : cbVal = E.ρ cbSlot :=
      (callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1)
        (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    obtain ⟨fs, oid, hcl_eq⟩ := E.hclos cbSlot orig (List.mem_of_find?_eq_some horig)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at horigOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha_eq, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, _⟩, hzip_cap⟩, hlink_ocs⟩, hcap_arr⟩ := horigOk
    have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
        pce.entry.start (orig.capSlots.map E.ρ) .call false orig.comp) oid := by
      rw [hcb_eq, hcl_eq, ha_eq, he_eq, hk_eq, hst_eq, hkd_eq, hrst_eq]
    have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
        (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
          (orig.capSlots.map E.ρ) cbVal false orig.comp r_c args_c) := by
      rw [hcb_obj]; exact .graph hr_val ha_val rfl
    refine ⟨_, hinv, ?_⟩
    have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
        pce.entry.start (orig.capSlots.map E.ρ) cbVal false orig.comp r_c args_c) :=
      graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
    have hzip_cap' : ∀ x ∈ orig.capSlots.zip pce.entry.captures,
        (decide (x.1 < E.c.context.length) && (E.c.context.getD x.1 [] == x.2)) = true := fun x hx => by
      have := hzip_cap x hx; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢; exact this
    have hcaps_val : ∀ c ∈ orig.capSlots.map E.ρ, isVal c = true :=
      closure_capSlots_vals E.hval_lt hlen_cap hzip_cap'
    have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map E.ρ).length),
        if capNonEscaping && i == capCbIdx then
          CallEffects.ScopedArg (meaning E.G (pce.entry.captures.getD i [])) m' V' (orig.capSlots.map E.ρ)[i]
        else
          meaning E.G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map E.ρ)[i] := by
      intro i hi
      simp only [List.length_map] at hi
      have hi' : i < pce.entry.captures.length := by omega
      have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
      simp only [decide_eq_true_eq] at hz
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
      have hty_m : meaning E.G pce.entry.captures[i] m' V' (E.ρm orig.capSlots[i]) := by
        have hty_s := E.he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
        rw [← hz.2]
        exact (meaning_adm E.G _).mono m' _ V' hW' _
          ((meaning_adm E.G _).down_le E.s.n m' (Nat.le_of_lt hm') E.s.W _ hty_s)
      have hcap_i := List.all_eq_true.mp hcapOk (orig.capSlots[i], i) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by rw [List.getElem_zipIdx]; simp⟩)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcap_i
      cases hcs_in : (E.g.scopedSlots.at E.ci.node).contains orig.capSlots[i] with
      | false =>
        have hcs_nm : orig.capSlots[i] ∉ E.g.scopedSlots.at E.ci.node := fun hm => by
          rw [List.contains_iff_mem.mpr hm] at hcs_in; cases hcs_in
        have hty_r : meaning E.G pce.entry.captures[i] m' V' (E.ρ orig.capSlots[i]) := by
          simpa [CallInstEnv.ρm, CallInstEnv.S, ScopedCallbacks.maskScoped, hcs_nm] using hty_m
        split
        · exact .inl hty_r
        · exact hty_r
      | true =>
        rcases hcap_i with hbad | hsc_cap
        · rw [hcs_in] at hbad; cases hbad
        · have hsc_cap' : (capNonEscaping && i == capCbIdx) = true := by rw [Bool.and_comm]; exact hsc_cap
          rw [hsc_cap']; simp only [↓reduceIte]
          have hcs_m : orig.capSlots[i] ∈ E.g.scopedSlots.at E.ci.node := List.contains_iff_mem.mp hcs_in
          have hty_mv : meaning E.G pce.entry.captures[i] m' V' (ScopedCallbacks.maskVal (E.ρ orig.capSlots[i])) := by
            simpa [CallInstEnv.ρm, CallInstEnv.S, ScopedCallbacks.maskScoped, hcs_m] using hty_m
          exact scopedArg_of_maskVal hty_mv (E.hS orig.capSlots[i] hcs_m).2
    have ⟨hr_e, ha_e, hres_sub⟩ := E.cbRowMatches_of_cbSig h1.1.1.2 hr_sig ha_sig
    have hcap_cb_eq : (orig.capSlots.map E.ρ).getD capCbIdx .nul = envOf E.L E.d es := by
      have hlt_cb : capCbIdx < orig.capSlots.length := (List.getElem?_eq_some_iff.mp houterCb).1
      have hcb_el : orig.capSlots[capCbIdx] = outerCbSlot := (List.getElem?_eq_some_iff.mp houterCb).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt_cb]), Option.getD_some,
        List.getElem_map, hcb_el]
      exact hst.links.1 outerCbSlot es hlink_ocs
    have hes_mem := cbEntrySlots_mem_of_find hes
    have hmapCap_env : ∀ pos sl,
        (if pos ≥ 1 + pce.entry.arity then orig.capSlots[pos - (1 + pce.entry.arity)]? else none) = some sl →
        E.ρ sl = envOf (r_c :: CallArguments.parameters pce.entry.arity args_c ++
          (orig.capSlots.map E.ρ ++ [cbVal])) .nul pos :=
      fun _ _ hpos => closure_capSlots_env hpos
    let I_cb_w : Val → List Val → Heap → Heap → Prop := fun r a h_a h_b =>
      (hsp ▸ E.sctx).I_outer outerVar r a h_a h_b ∧
      h_a.length ≤ h_b.length ∧
      ((∀ pce', E.polyCodes[polyCodeIdx]? = some pce' →
          match pce'.kind with | .wrapper _ _ cb _ => cb ≠ ⟨[], .any⟩ | _ => True) →
        ∀ B_o B_oAt, sp.pe.bounds[outerVar]? = some B_o →
          mapEffectSpec (selfNodeSlot sp E.ci.node) B_o = some B_oAt →
          B_oAt.Same (CallEffects.WorldPreds.ofWorld V') E.ρ h₁ h_a) ∧
      (∀ es', (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es' →
        PolyCalls.isInertCbParam E.G (E.inputs.getD es' []) = true →
        ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)
    have hB_noMod := bnd_noMod_of_cfb h1.2
    have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < E.c.context.length :=
      closure_capSlots_lt hlen_cap hzip_cap'
    have hcomb_mem : combineSpecs extra B_outAt ∈ E.varSpecs := hvs_eq ▸ List.mem_of_getElem? hvs_i
    obtain ⟨htot_1, hsp_1⟩ := E.run_props hrun_1
    obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
    have hpce_s := (E.hpolyCodes pce (List.mem_of_getElem? hpce)).2
    rw [hpcek] at hpce_s
    have hcbSig_cap : cbSigOf E.G (meaning E.G) (pce.entry.captures.getD capCbIdx [])
        (interT undefT (meaning E.G oArr.1)) (ArgsShort (oArr.2.1.map (meaning E.G)))
        (meaning E.G oArr.2.2) :=
      PolyCalls.extractCbArrowUnique_exists hcap_arr
    have hnl_caps_iff : ∀ P,
        (∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (E.ρ orig.capSlots[i])) →
        ∀ (i : Nat) (hi : i < (orig.capSlots.map E.ρ).length), i ≠ capCbIdx →
          CallEffects.NoPrivRef P (orig.capSlots.map E.ρ)[i] := by
      intro P h i hi hne; rw [List.getElem_map]; exact h i (by simpa using hi) hne
    have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map E.ρ) cbVal orig.comp
      (interT undefT (meaning E.G oArr.1), ArgsShort (oArr.2.1.map (meaning E.G)), meaning E.G oArr.2.2) I_cb_w
      hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ E.hscoped_ρ cbSlot) hge_ref hr_e ha_e
      (by simp [hlen_cap]) hcaps_ty
      (ScopedCallbacks.checkScopedFactsAtCall_sound hfacts_ok E.hkS hframed_supp hpre_c) hcbSig_cap
      (by
        rw [hcap_cb_eq]
        intro P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo
        exact (hsp ▸ E.sctx).hanch (outerVar, es) hes_mem P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo.1)
      (by
        intro r_o args_o h_a h_b ⟨owned_w, hwrap_c⟩ hcbSame hIo
        have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
        obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
          E.joinInline_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod hembedOk hcaps_lt hmod_V'
            htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
        have hB_holds := (hsp ▸ E.sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
          ⟨owned_wa, hint_wa⟩ (hsame_wa B_out (List.mem_of_getElem? hB_out)) hIo.1
        rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
          rw [hcb_top.1.1]
          refine ⟨hB_holds.1, fun loc v hv => ?_⟩
          obtain ⟨v', hv', _⟩ := hB_holds.2 loc v hv
          exact ⟨v', hv', by simp [EffectSpec.bnd, EffectSpec.cov, Change.Holds]⟩
        · rw [beq_iff_eq] at hmapBd'
          refine (mapEffectSpec_holds_iff hmapBd' hmapCap_env).mp ?_
          refine ⟨hB_holds.1, fun loc v hv => ?_⟩
          obtain ⟨v', hv', hch⟩ := hB_holds.2 loc v hv
          rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs),
              bnd_modLoc_indep_of_noMod (modLoc₂ := CallEffects.WorldPreds.ofWorld V') hB_noMod] at hch
          exact ⟨v', hv', hch⟩)
      (by
        dsimp only; rw [hcap_cb_eq]
        intro hne_u' hne_n' m'' hm'' V'' hW'' hadm'' h_a hok_a hcbR_a ⟨owned_w, hwrap_c⟩ hcbSame
          r_o hr_val_o hr_sig_o hr_ref_o args_o ha_val_o ha_ref_o ha_sig_o
        have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
        obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
          E.joinInline_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod hembedOk hcaps_lt hmod_V'
            htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
        have hcb_out_sig := (hsp ▸ E.sctx).hcbSigs (outerVar, es) hes_mem
        obtain ⟨hrc_eq, harg_eq, hres_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
        have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' E.hle_n
        have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) E.W₀) V' :=
          WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') E.hwext) hW'
        have hm''_lt : m'' < k₀ := Nat.lt_trans hm'' hm'_lt
        have hW''_0 : WExt (trunc m'' (Nat.le_of_lt hm''_lt) E.W₀) V'' :=
          WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm'') hW'_0) hW''
        have hpre_out : sp.cbPreHolds (outerVar, es) (Target.selfCallEnv sp.receiverless E.L E.d) r_o args_o h_a := by
          intro c0 hc0 hev0 _
          have hn := List.all_eq_true.mp houterPreEmpty c0 (List.mem_filter.mpr ⟨hc0, beq_iff_eq.mpr hev0⟩)
          simp only [Option.isNone_iff_eq_none] at hn
          simp [PolyCalls.cbPreHoldsEnv, hn]
        obtain ⟨res_o, hinv_o, hsafe_o⟩ := (hsp ▸ E.sctx).hcbOk (outerVar, es) hes_mem
          hne_u' hne_n' m'' hm''_lt V'' hW''_0 hadm'' h_a hok_a hcbR_a
          ⟨owned_wa, hint_wa⟩ (fun B hB' => hsame_wa B (List.mem_of_getElem? hB'))
          r_o hr_val_o (hrc_eq.symm ▸ hr_sig_o) hr_ref_o
          args_o ha_val_o ha_ref_o (harg_eq.symm ▸ ha_sig_o) hpre_out
        have hsafe_ost := PolyCalls.safePostExcV_with_steps hsafe_o
        rw [hres_eq] at hsafe_ost
        refine ⟨res_o, hinv_o, SafePostExcV.weaken (fun k3 V3 h_b u3 ⟨hIo, _, _, hsteps_o⟩ => ?_)
          (fun _ _ _ _ _ => trivial) hsafe_ost⟩
        refine ⟨hIo, steps_length_le_poly hsteps_o, ?_, ?_⟩
        · intro hne_top B_o B_oAt hBo hBoAt
          rw [hB_out] at hBo; cases hBo
          rw [hB_outAt] at hBoAt; cases hBoAt
          rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
            exact absurd hcb_top.1.1 (by simpa [hpcek] using hne_top pce hpce)
          · rw [beq_iff_eq] at hmapBd'
            exact (mapEffectSpec_same_iff hmapBd' hmapCap_env).mpr hcbSame
        · intro es' hes' hinert_es P
          rw [hes] at hes'; cases hes'
          have ⟨h1, h2⟩ := PolyCalls.isInertCbParam_sound hinert_es (extractCbArrowUnique_exists hoArr) P
          exact ⟨h1 m'' V'' r_o hr_sig_o, h2 m'' V'' args_o ha_sig_o⟩)
    have hsafe_anch := invoke_anchored_safe hadm' hok₁ hinv hsafe_raw
    refine SafePostExcV.consequence_below' (fun _ _ _ u hu => hu)
      (fun k'' _ V'' u hu => hres_sub k'' V'' u hu)
      (fun k'' _ V'' h₂ u ⟨⟨owned_w, hwrap_fin⟩, hlen_12, hanch_12⟩ => ?_)
      (fun _ _ _ _ _ _ => trivial) hsafe_anch
    dsimp only [I_inner]
    rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
    refine ⟨hinert_cb, sp, hsp, ⟨m', V', hok₁, fun x => RefsOk_mono hW' (RefsOk_trunc (Nat.le_of_lt hm') (E.hρ x))⟩,
      hlen_12, ⟨CallEffects.WorldPreds.ofWorld V', orig, capCbIdx, horig,
        fun pce' hp' => by rw [hpce] at hp'; cases hp'; rw [hpcek],
        hmod_V', ⟨owned_w, ?_⟩⟩, hcb_eq ▸ hanch_12⟩
    exact interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_fin

end CallInstEnv

end CallInstCallbacks

end Verification.TolerantFrames
