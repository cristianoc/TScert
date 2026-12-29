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

/-! ## Section 4d: Anchoring, fresh-closure preservation, and callback bounds (`anch_inner`, `closed_fresh`, `bound_inner`) -/

section CallInstBounds

variable {ι : Type} [DecidableEq ι] {k₀ : Nat}

namespace CallInstEnv

variable (E : CallInstEnv k₀ ι)

/-- Every inner callback step preserves caller-private regions that are unreachable from the
callback closure and its arguments (`Anchored`). -/
theorem anch_inner : ∀ cb ∈ E.calleePe.callbacks,
    CallEffects.Anchored (E.I_inner cb.effectVar) (E.callEnvInner (cb.param + 1)) := by
  intro cb hcb P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI
  have hk_lt : cb.effectVar < E.ci.insts.length := by
    rw [E.hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp E.hcbs_lt' cb hcb)
  obtain ⟨ik, hik⟩ : ∃ ik, E.ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
  obtain ⟨_, _, hcv⟩ := E.hvs_get cb.effectVar ik hik
  have hcb_in_k : cb ∈ E.calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
    List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
  dsimp only [I_inner] at hI
  split at hI; · exact False.elim hI
  obtain ⟨_, hI⟩ := hI
  rw [hik] at hI
  cases ik with
  | empty => exact False.elim hI
  | closed spec cbSlot polyCodeIdx =>
    obtain ⟨_, _, _, hanch_ab⟩ := hI
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcbsOk, _⟩ := E.unpack_closed hcv
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hcb_eq : E.callEnvInner (cb.param + 1) = E.ρ cbSlot :=
      (callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1)
        (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
    rw [hcb_eq] at hPcb
    exact hanch_ab P hPlt hcl hPcb hPr hPargs
  | forwardVar outerVar cbLinkParam freshOwnedSlots =>
    obtain ⟨sp, hsp, hI_out, _⟩ := hI
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    obtain ⟨_, _, sp', _, _, es, _, _, _, hsp', _, _, _, hes, _, _, hcbsOk⟩ := E.unpack_forwardVar hcv
    have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    cases harg : E.argTms[cb.param]? with
    | none => rw [harg] at h1; cases h1
    | some a =>
      rw [harg] at h1
      cases a with
      | var s' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
        obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := h1
        have hcb_eq : E.callEnvInner (cb.param + 1) = envOf E.L E.d es := by
          dsimp only [callEnvInner]
          rw [← callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1) (s := s')
            (by simp [PolyCalls.callArgSlotOf, harg])]
          exact hst.links.1 s' es hlink
        rw [hcb_eq] at hPcb
        exact (hsp ▸ E.sctx).hanch (outerVar, es) (cbEntrySlots_mem_of_find hes) P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI_out
      | _ => cases h1
  | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
    obtain ⟨sp, hsp, _, _, _, hanch_ab⟩ := hI
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcbsOk⟩ :=
      E.unpack_joinInline hcv
    have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hcb_eq : E.callEnvInner (cb.param + 1) = E.ρ cbSlot :=
      (callArgSlotOf_env (fn := .var E.fnSlot) (recv := E.recvTm) (argTms := E.argTms) (pos := cb.param + 1)
        (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
    rw [hcb_eq] at hPcb
    exact hanch_ab P hPlt hcl hPcb hPr hPargs

/-- When any instantiation introduces fresh owned slots, caller-private plus callee-owned
locations stay closed against outside references across an inner `InterleavedAt` prefix. -/
theorem closed_fresh {owned_in : Nat → Prop} {h₁ : Heap}
    (hany : (E.ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true)
    (hfn_own : (E.calleePe.ownConfined && E.fnSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains E.fnSlot &&
      (E.ownAtCaller.dflt == .keep && E.ownAtCaller.entries.all fun (R, ch) =>
        ch.le .scalar || R == .modState || PolyCalls.isPrivOwnedRegion (E.conf.at E.ci.node).owned (E.conf.at E.ci.node).ownedArr R)) = true)
    (hrun : CallEffects.InterleavedAt E.calleePe.own E.I_inner E.calleePe.bounds.length
      (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h
      (E.calleePe.noLeakOf (E.ρ E.fnSlot)) owned_in h₁) :
    CallEffects.ClosedOutRef h₁ (fun l => E.Priv l ∨ owned_in l) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at hfn_own
  obtain ⟨⟨⟨hcc_conf, hfn_lt⟩, hfn_nh⟩, ⟨hown_dflt, hown_ents⟩⟩ := hfn_own
  have hrun_at : CallEffects.InterleavedAt E.ownAtCaller E.I_inner E.calleePe.bounds.length
      (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h (E.calleePe.noLeakOf (E.ρ E.fnSlot)) owned_in h₁ :=
    interleavedAt_mapOwn_gen E.hown_dflt_eq E.hown_mod_eq E.hown_bnd_eq (fun _ h => h) hrun
  have hcl0 : CallEffects.ClosedOutRef E.s.h E.Priv :=
    (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals E.s.ok)).mpr E.hcf_cl
  have hnl0 : E.calleePe.noLeakOf (E.ρ E.fnSlot) E.Priv := by
    simp only [CallEffects.PolyEffect.noLeakOf, hcc_conf, ↓reduceIte]
    have hnh' : E.fnSlot ∉ (E.conf.at E.ci.node).holders := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hfn_nh; cases hfn_nh
    exact (PolyCalls.noPrivRef_iff_noPriv E.hfnV).mpr (E.hcf_hl E.fnSlot hfn_lt hnh')
  have hcov0 : ∀ l, l < E.s.h.length → ¬ E.Priv l → isConfined E.s.W l = false →
      (E.ownAtCaller.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h l).le .scalar = true := by
    intro l _ hnp hnc
    have hall_s : ∀ c ∈ E.ownAtCaller.cov (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h l, c.le .scalar = true := by
      intro c hc
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
      rcases hown_ents (R, c') hmem with (hle_s | rfl) | hpr
      · exact hle_s
      · simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hRm
      · exact absurd (PolyCalls.privOwnedRegion_mem_priv E.hcf_of E.hcf_oa hpr hRm) hnp
    unfold EffectSpec.bnd
    cases hcv : E.ownAtCaller.cov (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h l with
    | nil => rw [hown_dflt]; rfl
    | cons c cs => exact maxChanges_le_of_all (fun x hx => hall_s x (by rw [hcv]; exact hx))
  refine PolyCalls.InterleavedAt.closedOut_preserved (fun l hp => (E.hcf_bd l hp).2)
    hcov0 hnl0 hcl0 E.hI_len (fun k' r_c args_c h_a h_b P hk' hPlt _ hPsub hcl_a hI => ?_) hrun_at
  have hk'_lt : k' < E.ci.insts.length := by rw [E.hlen_eq]; exact hk'
  obtain ⟨ik', hik'⟩ : ∃ ik', E.ci.insts[k']? = some ik' := ⟨_, List.getElem?_eq_getElem hk'_lt⟩
  dsimp only [I_inner] at hI
  split at hI; · exact False.elim hI
  rename_i hcbs'_ne
  obtain ⟨hinert', hI⟩ := hI
  rw [hik'] at hI
  obtain ⟨hfa_inert, hfa_slot⟩ := E.hfreshAnch_at hany hik' (Bool.eq_false_iff.mpr hcbs'_ne)
  obtain ⟨hPr, hPargs⟩ := hinert' hfa_inert P
  have hslot_np : ∀ sl, (sl < E.c.context.length && !(E.conf.at E.ci.node).holders.contains sl) = true →
      CallEffects.NoPrivRef P (E.ρ sl) := fun sl hsl => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsl
    exact E.slot_noPrivRef hsl.1 hsl.2 hPsub
  cases ik' with
  | empty => exact False.elim hI
  | closed spec cbSlot _ =>
    exact hI.2.2.2 P hPlt hcl_a (hslot_np cbSlot hfa_slot) hPr hPargs
  | joinInline _ _ cbSlot _ _ =>
    obtain ⟨_, _, _, _, _, hanch_ab⟩ := hI
    exact hanch_ab P hPlt hcl_a (hslot_np cbSlot hfa_slot) hPr hPargs
  | forwardVar outerVar cbLinkParam freshOwnedSlots =>
    obtain ⟨sp, hsp, hI_out, _⟩ := hI
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    obtain ⟨_, _, hcv'⟩ := E.hvs_get k' _ hik'
    obtain ⟨_, _, sp', _, _, es, _, _, _, hsp', _, _, _, hes, _, _, hcbsOk'⟩ := E.unpack_forwardVar hcv'
    have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
    have hne_list : E.calleePe.callbacks.filter (·.effectVar == k') ≠ [] := fun heq => by
      rw [heq] at hcbs'_ne; exact hcbs'_ne rfl
    obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
    have hc1 := List.all_eq_true.mp hcbsOk' cb0 hcb0
    cases harg : E.argTms[cb0.param]? with
    | none => rw [harg] at hc1; cases hc1
    | some a =>
      rw [harg] at hc1
      cases a with
      | var s' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
        obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := hc1
        have hnp_cb : CallEffects.NoPrivRef P (envOf E.L E.d es) := by
          rw [← hst.links.1 s' es hlink]; exact hslot_np s' hfa_slot
        exact (hsp ▸ E.sctx).hanch (outerVar, es) (cbEntrySlots_mem_of_find hes) P hnp_cb r_c args_c hPr hPargs h_a h_b hPlt hcl_a hI_out
      | _ => cases hc1

/-- Every `I_inner` step satisfies the callee's declared callback bound `calleePe.bounds[idx]`. -/
theorem bound_inner : ∀ idx B, E.calleePe.bounds[idx]? = some B →
    ∀ r_c args_c h₁ h₂,
      CallEffects.Interleaved E.calleePe.own E.I_inner E.calleePe.bounds.length
        (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h h₁
        (E.calleePe.noLeakOf (E.ρ E.fnSlot)) →
      B.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h h₁ →
      E.I_inner idx r_c args_c h₁ h₂ →
      B.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner h₁ h₂ := by
  intro idx B hB r_c args_c h₁ h₂ ⟨owned_1, hrun_1⟩ hBsame hI
  have hidx_lt : idx < E.ci.insts.length := by
    rw [E.hlen_eq]; exact (List.getElem?_eq_some_iff.mp hB).1
  obtain ⟨ik, hik⟩ : ∃ ik, E.ci.insts[idx]? = some ik := ⟨_, List.getElem?_eq_getElem hidx_lt⟩
  obtain ⟨vs_i, hvs_i, hcv⟩ := E.hvs_get idx ik hik
  dsimp only [I_inner] at hI
  split at hI; · exact False.elim hI
  rename_i hcbs_ne
  obtain ⟨hinert_i, hI⟩ := hI
  rw [hik] at hI
  cases ik with
  | empty => exact False.elim hI
  | closed spec cbSlot polyCodeIdx =>
    obtain ⟨_, hlen_12, ⟨modLoc, hmod_eq, hspec_12⟩, _⟩ := hI
    obtain ⟨_, B_k, B_at, _, _, _, hB_k, hB_at, _, _, _, _, _, _, _, hspecNh, hspecDflt, hwithin, _⟩ :=
      E.unpack_closed hcv
    rw [hB] at hB_k; cases hB_k
    have hB_same_at : B_at.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h₁ :=
      (mapEffectSpec_same_iff hB_at (fun _ _ hs => by rw [E.hexpr] at hs; exact callArgSlotOf_env hs)).mpr hBsame
    rw [← mapEffectSpec_holds_iff hB_at (fun _ _ hs => by rw [E.hexpr] at hs; exact callArgSlotOf_env hs)]
    obtain ⟨htot_1, _⟩ := E.run_props hrun_1
    refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
    obtain ⟨v₂, hv₂, hch⟩ := hspec_12.2 loc v hv₁
    by_cases hlt_s : loc < E.s.h.length
    · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
          (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ hB_same_at.1).2 loc hlt_s] at hch
      rw [hB_same_at.2 loc hlt_s]
      exact ⟨v₂, hv₂, hch.mono (checkWithinBound_sound E.s.ok E.hρ E.hroles E.hcf_at E.hold (E.hwl ▸ hwithin) loc hlt_s)⟩
    · have hge_s : E.s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
      cases hms : spec.hasModState with
      | true =>
        have hmg1 := List.all_eq_true.mp E.hmodGuardAll (.closed spec cbSlot polyCodeIdx, idx) (by
          rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
        rw [E.hexpr] at hB_at
        simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
        have hany := bnd_any_ge_of_guard E.htot_wf htot_1 E.hρ E.hroles E.hcf_at E.hold E.hnonScopedLinks hmg1 hge_s
        rw [hany]
        exact ⟨v₂, hv₂, by simp [Change.Holds]⟩
      | false =>
        rw [spec_keep_ge_of_noMod E.s.ok E.hρ hspecNh hspecDflt hms hge_s] at hch
        exact ⟨v₂, hv₂, hch.mono (by cases B_at.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ h₁ loc <;> rfl)⟩
  | forwardVar outerVar cbLinkParam freshOwnedSlots =>
    obtain ⟨sp, hsp, hI_out, hlen_12⟩ := hI
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    obtain ⟨B_k, B_at, sp', B_out, B_outAt, es, _, hB_k, hB_at, hsp', hB_out, hB_outAt, _, hes, _, hfrExOk, hcbsOk⟩ :=
      E.unpack_forwardVar hcv
    have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
    rw [hB] at hB_k; cases hB_k
    rw [← mapEffectSpec_holds_iff hB_at (fun _ _ hs => by rw [E.hexpr] at hs; exact callArgSlotOf_env hs)]
    obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil (E.calleePe.callbacks.filter (·.effectVar == idx)) (fun heq => by rw [heq] at hcbs_ne; exact hcbs_ne rfl)
    have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
    cases harg : E.argTms[cb0.param]? with
    | none => rw [harg] at hc1; cases hc1
    | some a =>
      rw [harg] at hc1
      cases a with
      | var s' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
        obtain ⟨⟨⟨rfl, hlink⟩, _⟩, hcfb⟩ := hc1
        obtain ⟨htot_1, hsp_1⟩ := E.run_props hrun_1
        obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
        have hB_out_holds := (hsp ▸ E.sctx).hbound outerVar B_out hB_out r_c args_c h₁ h₂
          ⟨owned_a, hint_a⟩ (hsame_a B_out (List.mem_of_getElem? hB_out)) hI_out
        refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
        cases hfr_e : freshOwnedSlots.isEmpty with
        | true =>
          obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
          rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
          exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb E.hcf_of E.hcf_oa E.hnonScopedLinks
            (E.hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) (.inl hfr_e))⟩
        | false =>
          by_cases hp : E.Priv loc
          · have hany : (E.ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
              List.any_eq_true.mpr ⟨.forwardVar outerVar s' freshOwnedSlots, List.mem_of_getElem? hik, by simp [hfr_e]⟩
            rw [hfr_e, Bool.false_or] at hfrExOk
            have hcl_1 := E.closed_fresh hany hfrExOk hrun_1
            have hcfb' := hcfb
            simp only [checkForwardBound, hfr_e, Bool.false_or, Bool.and_eq_true,
              decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
            obtain ⟨⟨⟨⟨⟨_, hs'_lt⟩, hs'_nh⟩, _⟩, _⟩, _⟩ := hcfb'
            have hrun_at := interleavedAt_mapOwn_gen E.hown_dflt_eq E.hown_mod_eq E.hown_bnd_eq (fun _ h => h) hrun_1
            have hPbd := PolyCalls.InterleavedAt.owned_bounds E.hI_len hrun_at
            have hlen_s1 := PolyCalls.InterleavedAt.length_le E.hI_len hrun_at
            have hPlt : ∀ l, E.Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
              h.elim (fun h1 => Nat.lt_of_lt_of_le (E.hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
            have hPcb : CallEffects.NoPrivRef (fun l => E.Priv l ∨ owned_1 l) (envOf E.L E.d es) := by
              rw [← hst.links.1 s' es hlink]
              exact E.slot_noPrivRef hs'_lt hs'_nh (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
            obtain ⟨hfa_i, _⟩ := E.hfreshAnch_at hany hik (Bool.eq_false_iff.mpr hcbs_ne)
            obtain ⟨hPr, hPargs⟩ := hinert_i hfa_i (fun l => E.Priv l ∨ owned_1 l)
            have hkeep := ((hsp ▸ E.sctx).hanch (outerVar, es) (cbEntrySlots_mem_of_find hes) _ hPcb r_c args_c hPr hPargs
              h₁ h₂ hPlt hcl_1 hI_out).1 loc (.inl hp)
            exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
          · obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
            rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
            exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb E.hcf_of E.hcf_oa E.hnonScopedLinks
              (E.hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) (.inr hp))⟩
      | _ => cases hc1
  | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
    obtain ⟨sp, hsp, ⟨m₁, V₁, hok_1, hρ_1⟩, hlen_12, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, hanch_ab⟩ := hI
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    obtain ⟨B_k, B_at, sp', B_out, B_outAt, es, _, pce, _, capCbIdx, codeBound, _, orig, outerCbSlot,
      hB_k, hB_at, hsp', hB_out, hB_outAt, hvs_eq, hes, _, hpce, hpcek, _, horig, _,
      horigOk, _, hmapBd, hextraNh, hextraDflt, hwithin, hembedOk, hfrExOk, hcbsOk⟩ := E.unpack_joinInline hcv
    have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
    rw [hB] at hB_k; cases hB_k
    have hB_same_at : B_at.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h₁ :=
      (mapEffectSpec_same_iff hB_at (fun _ _ hs => by rw [E.hexpr] at hs; exact callArgSlotOf_env hs)).mpr hBsame
    rw [← mapEffectSpec_holds_iff hB_at (fun _ _ hs => by rw [E.hexpr] at hs; exact callArgSlotOf_env hs)]
    have hcap_eq : capCbIdx = capCbIdx' := by have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
    subst hcap_eq
    have horig_eq : orig = orig' := by rw [horig'] at horig; cases horig; rfl
    subst horig_eq
    obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil (E.calleePe.callbacks.filter (·.effectVar == idx)) (fun heq => by rw [heq] at hcbs_ne; exact hcbs_ne rfl)
    have hcfb := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcbsOk cb0 hcb0)).2
    have hB_noMod := bnd_noMod_of_cfb hcfb
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at horigOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, _⟩, hzip_cap⟩, hlink_ocs⟩, _⟩ := horigOk
    have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < E.c.context.length :=
      closure_capSlots_lt hlen_cap (fun x hx => by
        have := hzip_cap x hx; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢; exact this)
    have hcomb_mem : combineSpecs extra B_outAt ∈ E.varSpecs := hvs_eq ▸ List.mem_of_getElem? hvs_i
    obtain ⟨htot_1, hsp_1⟩ := E.run_props hrun_1
    obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
    have hrun_at := interleavedAt_mapOwn_gen E.hown_dflt_eq E.hown_mod_eq E.hown_bnd_eq (fun _ h => h) hrun_1
    have hPbd := PolyCalls.InterleavedAt.owned_bounds E.hI_len hrun_at
    have hlen_s1 := PolyCalls.InterleavedAt.length_le E.hI_len hrun_at
    have hPlt1 : ∀ l, E.Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
      h.elim (fun h1 => Nat.lt_of_lt_of_le (E.hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
    have hPsub1 : ∀ l, E.Priv l ∨ owned_1 l → E.Priv l ∨ E.s.h.length ≤ l := fun l h =>
      h.elim .inl (fun h2 => .inr (hPbd l h2).1)
    have hcl_1_of_fr : freshOwnedSlots.isEmpty = false →
        CallEffects.ClosedOutRef h₁ (fun l => E.Priv l ∨ owned_1 l) := by
      intro hfr_ne
      have hany : (E.ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
        List.any_eq_true.mpr ⟨.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots,
          List.mem_of_getElem? hik, by simp [hfr_ne]⟩
      have hfrEx' := hfrExOk
      rw [hfr_ne, Bool.false_or] at hfrEx'
      have hfn_own : (E.calleePe.ownConfined && E.fnSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains E.fnSlot &&
          (E.ownAtCaller.dflt == .keep && E.ownAtCaller.entries.all fun (R, ch) =>
            ch.le .scalar || R == .modState || PolyCalls.isPrivOwnedRegion (E.conf.at E.ci.node).owned (E.conf.at E.ci.node).ownedArr R)) = true := by
        simp only [Bool.and_eq_true] at hfrEx' ⊢; exact hfrEx'.1.1.1
      exact E.closed_fresh hany hfn_own hrun_1
    have hwrap_holds :
        (h₁.length ≤ h₂.length ∧
         ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ E.Priv loc) → h₁[loc]? = some v →
           ∃ v₂, h₂[loc]? = some v₂ ∧ (B_at.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ h₁ loc).Holds h₁.length v v₂) ∧
        (freshOwnedSlots.isEmpty = false →
          CallEffects.ClosedOutRef h₂ (fun l => E.Priv l ∨ owned_1 l ∨ owned_w l)) ∧
        E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h₂ := by
      clear hlen_12 hanch_ab
      induction hwrap with
      | refl =>
        refine ⟨⟨Nat.le_refl _, fun loc v _ hv => ⟨v, hv, Change.Holds.refl _ _ _⟩⟩,
          fun hfr_ne => closedOutRef_iff (fun l => ⟨fun h => h.elim .inl (fun h => h.elim .inr False.elim),
            fun h => h.elim .inl (fun ho => .inr (.inl ho))⟩) (hcl_1_of_fr hfr_ne),
          htot_1⟩
      | @ownStep owned_w1 owned_w2 h_a h_b h12 hown_w ih =>
        obtain ⟨hB_a, hcl_a, htot_a⟩ := ih
        obtain ⟨_, hlen_w, hmod_w, _, _, _, _, hcl_w⟩ := hown_w
        have hB_b : h₁.length ≤ h_b.length ∧
            ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ E.Priv loc) → h₁[loc]? = some v →
              ∃ v_b, h_b[loc]? = some v_b ∧ (B_at.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ h₁ loc).Holds h₁.length v v_b := by
          refine ⟨Nat.le_trans hB_a.1 hlen_w, fun loc v hnp_loc hv₁ => ?_⟩
          have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
          obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
          obtain ⟨v_b, hvb, hch₂⟩ := hmod_w loc v_a hlt1 hva
          by_cases hlt_s : loc < E.s.h.length
          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ hlen_s1).2 loc hlt_s] at hch₂
            have hle := checkWithinBound_sound E.s.ok E.hρ E.hroles E.hcf_at E.hold (E.hwl ▸ hwithin) loc hlt_s
            have hle' : (extra.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc).le (B_at.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc) = true := by
              cases hfr_e : freshOwnedSlots.isEmpty with
              | true => simpa [hfr_e] using hle
              | false =>
                have hnp : ¬ E.Priv loc := hnp_loc.elim (fun h => by rw [hfr_e] at h; cases h) id
                simp only [hfr_e, Bool.false_eq_true, ↓reduceIte] at hle
                rwa [stripPrivKeep_bnd_of_not_priv E.hcf_of E.hcf_oa hnp] at hle
            rw [← hB_same_at.2 loc hlt_s] at hle'
            exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁ (hch₂.mono hle')⟩
          · have hge_s : E.s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
            cases hms : extra.hasModState with
            | true =>
              have hmg1 := List.all_eq_true.mp E.hmodGuardAll (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots, idx) (by
                rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
              rw [E.hexpr] at hB_at
              simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
              have hany := bnd_any_ge_of_guard E.htot_wf htot_1 E.hρ E.hroles E.hcf_at E.hold E.hnonScopedLinks hmg1 hge_s
              rw [hany]; exact ⟨v_b, hvb, by simp [Change.Holds]⟩
            | false =>
              rw [spec_keep_ge_of_noMod E.s.ok E.hρ hextraNh hextraDflt hms hge_s] at hch₂
              exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁
                (hch₂.mono (by cases B_at.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ h₁ loc <;> rfl))⟩
        have htot_b_own : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b := by
          refine ⟨Nat.le_trans htot_a.1 hlen_w, fun loc v hv0 => ?_⟩
          have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
          obtain ⟨v_a, hva, hch₁⟩ := htot_a.2 loc v hv0
          obtain ⟨v_b, hvb, hch₂⟩ := hmod_w loc v_a (Nat.lt_of_lt_of_le hlt0 hlen_s1) hva
          rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
              (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ hlen_s1).2 loc hlt0] at hch₂
          have hle1 := combineSpecs_bnd_ge_left extra B_outAt (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc
          have hle2 := foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hcomb_mem
          exact ⟨v_b, hvb, Change.Holds.trans hlen_s1 hch₁ ((hch₂.mono hle1).mono hle2)⟩
        refine ⟨hB_b, fun hfr_ne => ?_, htot_b_own⟩
        have hcl_a' := hcl_a hfr_ne
        rw [hfr_ne, Bool.false_or] at hfrExOk
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hfrExOk
        obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, hextra_nl⟩ := hfrExOk
        have hcov1 : ∀ l, l < h₁.length → ¬ (E.Priv l ∨ owned_1 l) → modLoc.modLoc l = false →
            (extra.bnd modLoc E.ρ h₁ l).le .scalar = true := by
          intro l _ hnp hnc
          have hall_k : ∀ c ∈ extra.cov modLoc E.ρ h₁ l, c = .keep := by
            intro c hc
            simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
            obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
            rcases hextra_nl (R, c') hmem with (rfl | rfl) | hpr
            · rfl
            · simp [EffectRegion.mem, hnc] at hRm
            · have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c') hmem
              have hRm_s : R.mem (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h l = true := by
                have := regionMem_of_noHeap hnhR (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h₁ l
                cases R with
                | modState | fields | reach _ _ => simp [PolyCalls.isPrivOwnedRegion] at hpr
                | base r => rw [← this]; exact hRm
              exact absurd (PolyCalls.privOwnedRegion_mem_priv E.hcf_of E.hcf_oa hpr hRm_s) (fun hp => hnp (.inl hp))
          unfold EffectSpec.bnd
          cases hcv : extra.cov modLoc E.ρ h₁ l with
          | nil => rw [hextraDflt]; rfl
          | cons c cs => exact maxChanges_le_of_all (fun x hx => by rw [hall_k x (by rw [hcv]; exact hx)]; rfl)
        have hnl1 : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
            CallEffects.NoPrivRef (fun l => E.Priv l ∨ owned_1 l) (E.ρ orig.capSlots[i]) := by
          have hcb_np := E.slot_noPrivRef hcb_lt hcb_nh hPsub1
          obtain ⟨fs, oid, hcb_eq⟩ := E.hclos cbSlot orig (List.mem_of_find?_eq_some horig)
          intro i hi _ x hx l hdl
          apply hcb_np x _ l hdl
          rw [hcb_eq]
          simp only [CallEffects.tmVals, List.mem_cons, List.mem_append]
          exact .inr (.inr (mem_tmValsArgs_of_mem (List.mem_map.mpr ⟨orig.capSlots[i], List.getElem_mem hi, rfl⟩) hx))
        have hcl_in : CallEffects.ClosedOutRef h_a (fun l => (E.Priv l ∨ owned_1 l) ∨ owned_w1 l ∨ False) :=
          closedOutRef_iff (fun l => ⟨fun h => h.elim (fun h1 => h1.elim .inl (fun h2 => .inr (.inl h2)))
              (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim),
            fun h => h.elim (fun h1 => .inl (.inl h1))
              (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3)))⟩) hcl_a'
        have hcl_out := hcl_w (fun l => E.Priv l ∨ owned_1 l) (fun _ => False) hPlt1 (fun _ h => False.elim h) hcov1 hnl1 hcl_in
        exact closedOutRef_iff (fun l => ⟨fun h => h.elim (fun h1 => .inl (.inl h1))
            (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3))),
          fun h => h.elim (fun h1 => h1.elim .inl (fun h2 => .inr (.inl h2)))
            (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim)⟩) hcl_out
      | @cbStep owned_w1 _ r_o args_o h_a h_b h12 _ hI_o ih =>
        obtain ⟨hB_a, hcl_a, htot_a⟩ := ih
        obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
          E.joinInline_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod hembedOk hcaps_lt hmod_eq
            htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) h12
        have hB_out_holds := (hsp ▸ E.sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
          ⟨owned_wa, hint_wa⟩ (hsame_wa B_out (List.mem_of_getElem? hB_out)) hI_o.1
        have hB_same_1a_or : B_outAt.Same modLoc E.ρ h₁ h_a ∨ B_at.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ h₁ h_a := by
          rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
            have hall_keep : B_at.entries.all (fun (R, c) =>
                c == .keep && (regionReadsNoHeap R || match R with | .reach _ _ => true | _ => false)) = true := by
              rw [List.all_eq_true]
              intro ⟨R, ch⟩ hmem
              have h1 := List.all_eq_true.mp hcb_top.2 (R, ch) hmem
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 ⊢
              exact ⟨h1.1, h1.2.elim .inl (fun h2 => .inr (by cases R <;> simp at h2 ⊢))⟩
            refine .inr (same_of_holds_allKeep hok_1 hρ_1 hcb_top.1.2 hall_keep ?_ hB_a.1 hB_a.2)
            intro x acc ch hmem m hm
            cases hfr_e : freshOwnedSlots.isEmpty with
            | true => exact .inl rfl
            | false =>
              right
              have h1 := List.all_eq_true.mp hcb_top.2 (.reach x acc, ch) hmem
              simp only [Bool.and_eq_true, regionReadsNoHeap, Bool.false_or,
                hfr_e, decide_eq_true_eq, Bool.not_eq_true'] at h1
              have hx_np := E.slot_noPrivRef h1.2.1 h1.2.2 hPsub1
              have hcl_1' := (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals hok_1)).mp (hcl_1_of_fr hfr_e)
              have hno := PolyCalls.noPriv_reachMem hcl_1' ((PolyCalls.noPrivRef_iff_noPriv (E.hval_lt x h1.2.1)).mp hx_np) hm
              exact fun hp => hno (.inl hp)
          · by_cases hcb_eq : codeBound = ⟨[], .any⟩
            · subst hcb_eq
              have hBout : ⟨[], .any⟩ = B_outAt := by simpa [mapEffectSpec] using hmapBd'
              rw [← hBout]; exact .inl ⟨hB_a.1, fun _ _ => rfl⟩
            · exact .inl (hI_o.2.2.1 (fun pce' hpce' => by
                rw [hpce] at hpce'; cases hpce'; rw [hpcek]; exact hcb_eq) B_out B_outAt hB_out hB_outAt)
        have hanch_o : freshOwnedSlots.isEmpty = false →
            (∀ l, (E.Priv l ∨ owned_1 l ∨ owned_w1 l) → h_b[l]? = h_a[l]?) ∧
            CallEffects.ClosedOutRef h_b (fun l => E.Priv l ∨ owned_1 l ∨ owned_w1 l) := by
          intro hfr_ne
          have hcl_a' := hcl_a hfr_ne
          have hcfb' := hcfb
          simp only [checkForwardBound, hfr_ne, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
          obtain ⟨⟨⟨⟨⟨hinert_out, hocs_lt⟩, hocs_nh⟩, _⟩, _⟩, _⟩ := hcfb'
          have hlen_1a := PolyCalls.InterleavedAt.length_le (fun _ _ _ _ _ _ h => h.2.1) h12
          have hbd_w := PolyCalls.InterleavedAt.owned_bounds (fun _ _ _ _ _ _ h => h.2.1) h12
          have hPlt_a : ∀ l, E.Priv l ∨ owned_1 l ∨ owned_w1 l → l < h_a.length := fun l h =>
            h.elim (fun h1 => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (E.hcf_bd l h1).2 hlen_s1) hlen_1a)
              (fun h => h.elim (fun h2 => Nat.lt_of_lt_of_le (hPbd l h2).2 hlen_1a) (fun h3 => (hbd_w l h3).2))
          have hPcb : CallEffects.NoPrivRef (fun l => E.Priv l ∨ owned_1 l ∨ owned_w1 l) (envOf E.L E.d es) := by
            rw [← hst.links.1 outerCbSlot es hlink_ocs]
            exact E.slot_noPrivRef hocs_lt hocs_nh (fun l h => h.elim .inl (fun h => h.elim
              (fun h2 => .inr (hPbd l h2).1) (fun h3 => .inr (Nat.le_trans hlen_s1 (hbd_w l h3).1))))
          obtain ⟨hPr_o, hPargs_o⟩ := hI_o.2.2.2 es hes hinert_out (fun l => E.Priv l ∨ owned_1 l ∨ owned_w1 l)
          exact (hsp ▸ E.sctx).hanch (outerVar, es) (cbEntrySlots_mem_of_find hes) _ hPcb r_o args_o hPr_o hPargs_o
            h_a h_b hPlt_a hcl_a' hI_o.1
        have htot_b_cb : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b := by
          have hB_same_sa := E.hB_outAt_same hsp (List.mem_of_getElem? hB_out) hB_outAt htot_a
          refine ⟨Nat.le_trans htot_a.1 hI_o.2.1, fun loc v hv0 => ?_⟩
          have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
          obtain ⟨v_a, hva, hch₁⟩ := htot_a.2 loc v hv0
          obtain ⟨v_b, hvb, hch₂⟩ := hB_out_holds.2 loc v_a hva
          rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs),
              bnd_modLoc_indep_of_noMod (modLoc₂ := CallEffects.WorldPreds.ofWorld E.s.W) hB_noMod,
              hB_same_sa.2 loc hlt0] at hch₂
          have hle1 := combineSpecs_bnd_ge_right extra B_outAt (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc
          have hle2 := foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hcomb_mem
          exact ⟨v_b, hvb, Change.Holds.trans htot_a.1 hch₁ ((hch₂.mono hle1).mono hle2)⟩
        refine ⟨⟨Nat.le_trans hB_a.1 hI_o.2.1, fun loc v hnp_loc hv₁ => ?_⟩,
          fun hfr_ne => (hanch_o hfr_ne).2, htot_b_cb⟩
        have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
        obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
        obtain ⟨v_b, hvb, hch₂⟩ := hB_out_holds.2 loc v_a hva
        rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
        rcases hB_same_1a_or with hB_same_1a | hB_at_same
        · rw [bnd_modLoc_indep_of_noMod (modLoc₂ := modLoc) hB_noMod, hB_same_1a.2 loc hlt1,
              bnd_modLoc_indep_of_noMod (modLoc₂ := CallEffects.WorldPreds.ofWorld E.W₀) hB_noMod] at hch₂
          have hle := checkForwardBound_bnd hcfb E.hcf_of E.hcf_oa E.hnonScopedLinks
            (E.hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) hnp_loc
            (modLoc₀ := CallEffects.WorldPreds.ofWorld E.W₀) (modLoc₁ := CallEffects.WorldPreds.ofWorld E.s.W) (h₁ := h₁) (m := loc)
          exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
        · have hle := checkForwardBound_bnd hcfb E.hcf_of E.hcf_oa E.hnonScopedLinks
            (E.hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_a) hnp_loc
            (modLoc₀ := CallEffects.WorldPreds.ofWorld E.W₀) (modLoc₁ := CallEffects.WorldPreds.ofWorld E.s.W) (h₁ := h_a) (m := loc)
          rw [hB_at_same.2 loc hlt1] at hle
          exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
    refine ⟨hwrap_holds.1.1, fun loc v hv₁ => ?_⟩
    cases hfr_e : freshOwnedSlots.isEmpty with
    | true => exact hwrap_holds.1.2 loc v (.inl hfr_e) hv₁
    | false =>
      by_cases hp : E.Priv loc
      · have hfrEx' := hfrExOk
        rw [hfr_e, Bool.false_or] at hfrEx'
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfrEx'
        obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, _⟩ := hfrEx'
        have hcb_np := E.slot_noPrivRef hcb_lt hcb_nh hPsub1
        have hinert_all : (E.calleePe.callbacks.filter (·.effectVar == idx)).all
            (fun cb => PolyCalls.isInertCbParam E.G (E.paramTys.getD cb.param [])) = true := by
          rw [List.all_eq_true]
          intro cb hcbm
          have hcb1 := List.all_eq_true.mp hcbsOk cb hcbm
          simp only [Bool.and_eq_true, hfr_e, Bool.false_or] at hcb1
          exact hcb1.1.2
        obtain ⟨hPr_c, hPargs_c⟩ := hinert_i hinert_all (fun l => E.Priv l ∨ owned_1 l)
        have hkeep := (hanch_ab (fun l => E.Priv l ∨ owned_1 l) hPlt1 (hcl_1_of_fr hfr_e) hcb_np hPr_c hPargs_c).1 loc (.inl hp)
        exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
      · exact hwrap_holds.1.2 loc v (.inr hp) hv₁

end CallInstEnv

end CallInstBounds

end Verification.TolerantFrames
