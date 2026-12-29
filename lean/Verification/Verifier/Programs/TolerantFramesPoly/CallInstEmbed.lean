module

public import Verification.Verifier.Programs.TolerantFramesPoly.CallInstCtx

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 4c: `OwnStep`, `.joinInline` wrapper, and `InterleavedAt` embedding (`CallInstEmbed`) -/

section CallInstEmbed

variable {k₀ : Nat} {ι : Type} [DecidableEq ι] (E : CallInstEnv k₀ ι)

namespace CallInstEnv

/-- Embed an inner `OwnStep` of `ownInner` (from `s.h` to `h_a → h_b`) into `sp.pe.own`. -/
theorem embedOwnStep {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {ownInner ownOuter : EffectSpec} {h_a h_b : Heap} {owned_a owned_m owned_n : Nat → Prop}
    {modLoc : CallEffects.WorldPreds} {noLeak_in : (Nat → Prop) → Prop}
    (hlt_a : ∀ loc, owned_a loc → loc < h_a.length)
    (hsub_a : ∀ loc, (E.hspSt hsp).owned loc ∨ owned_m loc → owned_a loc)
    (hold_a : ∀ loc, loc < E.s.h.length → owned_a loc → (E.hspSt hsp).owned loc)
    (hmod_eq : ∀ m, m < E.s.h.length → modLoc.modLoc m = isConfined E.s.W m ∧ modLoc.fieldLoc m = isFieldLoc E.s.W m)
    (hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node = some ownOuter)
    (hcoe : (checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) ownInner ownOuter
        (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders) ||
       checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (PolyCalls.canonEffectSpec (sp.links.at E.ci.node) ownInner) ownOuter
        (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders)) = true)
    (hnl_or : sp.pe.ownConfined = false ∨
      (PolyCalls.specOnlyPublicOrPriv (E.conf.at E.ci.node) ownInner = true ∧
        (checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (PolyCalls.widenPublicNonKeep (E.conf.at E.ci.node) ownInner) ownOuter
          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders) ||
         checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (PolyCalls.canonEffectSpec (sp.links.at E.ci.node) (PolyCalls.widenPublicNonKeep (E.conf.at E.ci.node) ownInner)) ownOuter
          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders)) = true) ∨
      ∀ (PrivE Extra : Nat → Prop), (∀ loc, PrivE loc → loc < E.ε.heap.length) →
        (∀ loc, Extra loc → E.ε.heap.length ≤ loc) →
        (∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf E.L E.d j)) →
        noLeak_in (fun loc => PrivE loc ∨ (((E.hspSt hsp).owned loc ∨ Extra loc) ∧ loc < E.s.h.length)))
    (hown_step : ownInner.OwnStep modLoc E.ρ E.s.h owned_m owned_n h_a h_b noLeak_in) :
    sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d)
      E.ε.heap owned_a (fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j)) := by
  let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
  obtain ⟨hsc_in, hlen_in, hmod_in, hkeep_in, hmono_in, hnew_in, hdef_in, hcl_in⟩ := hown_step
  obtain ⟨hown_le_at, hown_keep_at, hown_nomod⟩ := E.checkOwnEmbed_canon_sp hsp hown_out_map hcoe
  refine ⟨hsc_in, hlen_in, ?_, ?_, fun _ => .inl,
    fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
  · intro loc v hlt0 hva
    obtain ⟨v', hvb, hch2⟩ := hmod_in loc v (Nat.lt_of_lt_of_le hlt0 E.hm₀) hva
    rw [effectSpec_bnd_modLoc_congr (hmod_eq loc (Nat.lt_of_lt_of_le hlt0 E.hm₀))] at hch2
    exact ⟨v', hvb, Change.Holds.trans E.hm₀ (Change.Holds.refl _ _ _) (hch2.mono (hown_le_at loc hlt0))⟩
  · intro loc hlta hk0 hd_sp hm_sp hno_a
    obtain ⟨hd_in, hm_in⟩ := hown_nomod hd_sp hm_sp
    apply hkeep_in loc hlta _ hd_in hm_in (fun ho => hno_a (hsub_a loc (.inr ho)))
    intro hlt1
    rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
    by_cases hlt0 : loc < E.ε.heap.length
    · have hle := hown_le_at loc hlt0; rw [hk0 hlt0] at hle
      cases hb : ownInner.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
    · exact hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 (fun ho => hno_a (hsub_a loc (.inl ho))) (.inl hm_sp)
  · intro hd_sp hm_sp loc hge hlt
    obtain ⟨hd_in, hm_in⟩ := hown_nomod hd_sp hm_sp
    exact .inr ⟨hdef_in hd_in hm_in loc hge hlt, hge, hlt⟩
  · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_a
    rcases hnl_or with hnc_sp | ⟨honly, hcoe_w⟩ | hnl_fn
    · rw [hnc_sp] at hnl1; cases hnl1.1
    · obtain ⟨hown_w_le_at, _, _⟩ := E.checkOwnEmbed_canon_sp hsp hown_out_map hcoe_w
      obtain ⟨hd_in, hm_in⟩ := specOnlyPublicOrPriv_dflt_nomod honly
      exact closedOutRef_of_keep_old hsc_in hcl_a (fun _ => .inl)
        (fun m hge hlt => .inr ⟨hdef_in hd_in hm_in m hge hlt, hge, hlt⟩)
        (fun l hlta h => h.elim id (fun ⟨_, hgea, _⟩ => absurd hlta (Nat.not_lt.mpr hgea)))
        (fun m hlta hnp hno_a => hkeep_in m hlta (fun _ =>
          specOnlyPublicOrPriv_keep E.hcf_of E.hcf_oa (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp)))
            E.hold E.hroles honly hown_w_le_at hPcov (.inr rfl) hnp hno_a)
          hd_in hm_in (fun h => hno_a (hsub_a m (.inr h))))
    · let Priv' : Nat → Prop := fun loc => PrivE loc ∨ ((hst.owned loc ∨ Extra loc) ∧ loc < E.s.h.length)
      let Extra' : Nat → Prop := fun loc => (owned_a loc ∨ Extra loc) ∧ E.s.h.length ≤ loc
      have hPlt' : ∀ loc, Priv' loc → loc < E.s.h.length := fun loc hp =>
        hp.elim (fun h => Nat.lt_of_lt_of_le (hPlt loc h) E.hm₀) (fun h => h.2)
      have hEge' : ∀ loc, Extra' loc → E.s.h.length ≤ loc ∧ loc < h_a.length := fun loc ⟨hmo, hge⟩ =>
        ⟨hge, hmo.elim (hlt_a loc) (fun he => (hEge loc he).2)⟩
      have hcov2 : ∀ loc, loc < E.s.h.length → ¬ Priv' loc → modLoc.modLoc loc = false →
          (ownInner.bnd modLoc E.ρ E.s.h loc).le .scalar = true := by
        intro loc hlt1 hnp hnc
        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
        rw [(hmod_eq loc hlt1).1] at hnc
        by_cases hlt0 : loc < E.ε.heap.length
        · have hnc0 : isConfined E.W₀ loc = false := by rw [← isConfined_of_roles_eq E.hroles hlt0]; exact hnc
          exact change_le_trans_poly (hown_le_at loc hlt0) (hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0)
        · rw [hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 (fun h => hnp (.inr ⟨.inl h, hlt1⟩)) (.inr hnc)]; rfl
      have hiff := privExtra_partition_iff (nBase := E.s.h.length) (PrivE := PrivE) (Extra := Extra) hsub_a hold_a
      have hcl_b' := hcl_in Priv' Extra' hPlt' hEge' hcov2
        (hnl_fn PrivE Extra hPlt (fun loc he => (hEge loc he).1) hnl1.2) (closedOutRef_iff hiff hcl_a)
      exact closedOutRef_iff (fun loc => (privExtra_post_iff hiff (fun loc hm => hsub_a loc (.inr hm)) hmono_in hnew_in loc).symm) hcl_b'

/-- Embed a `.joinInline` wrapper's `InterleavedAt` into `E.totalSpec` and `SelfPoly`. -/
theorem joinInline_embed {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {outerVar : Nat} {extra B_out B_outAt : EffectSpec} {orig : PolyCalls.ClosureOrigin} {capCbIdx : Nat}
    {h_a h_b : Heap} {modLoc : CallEffects.WorldPreds} {owned_w owned_a owned_m : Nat → Prop}
    (hB_out : sp.pe.bounds[outerVar]? = some B_out)
    (hB_outAt : mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt)
    (hcomb_mem : combineSpecs extra B_outAt ∈ E.varSpecs)
    (hextraNh : specReadsNoHeap extra = true)
    (hextraDflt : extra.dflt = .keep)
    (hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false)
    (hembedOk : (match mapSelfOwn sp E.ci.node with
      | none => false
      | some ownOuter =>
        checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) extra ownOuter &&
        (!sp.pe.ownConfined ||
          (specOnlyPublicOrPriv (E.conf.at E.ci.node) extra &&
            checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (widenPublicNonKeep (E.conf.at E.ci.node) extra) ownOuter) ||
          (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
            ci_idx == capCbIdx || isInertTy E.G (E.c.context.getD cs []) ||
            (sp.links.at E.ci.node).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp E.inputs.length op))) = true)
    (hcaps_lt : ∀ cs ∈ orig.capSlots, cs < E.c.context.length)
    (hmod_eq : ∀ m, m < E.s.h.length → modLoc.modLoc m = isConfined E.s.W m ∧ modLoc.fieldLoc m = isFieldLoc E.s.W m)
    (htot_a : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_a)
    (hge_a : ∀ loc, owned_a loc → E.ε.heap.length ≤ loc)
    (hlt_a : ∀ loc, owned_a loc → loc < h_a.length)
    (hsub_a : ∀ loc, (E.hspSt hsp).owned loc ∨ owned_m loc → owned_a loc)
    (hold_a : ∀ loc, loc < E.s.h.length → owned_a loc → (E.hspSt hsp).owned loc)
    (hint_a : CallEffects.InterleavedAt sp.pe.own (hsp ▸ E.sctx).I_outer sp.pe.bounds.length
      (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap
      (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j))
      owned_a h_a)
    (hsame_a : ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap h_a)
    {I_w : Val → List Val → Heap → Heap → Prop}
    (hIw : ∀ r a h1 h2, I_w r a h1 h2 → (hsp ▸ E.sctx).I_outer outerVar r a h1 h2 ∧ h1.length ≤ h2.length)
    (hwrap : CallEffects.InterleavedAt extra (fun _ => I_w) 1
      modLoc E.ρ h_a (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (E.ρ orig.capSlots[i])) owned_w h_b) :
    E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b ∧
    ∃ owned',
      (∀ loc, owned' loc → E.ε.heap.length ≤ loc) ∧
      (∀ loc, owned' loc → loc < h_b.length) ∧
      (∀ loc, (E.hspSt hsp).owned loc ∨ owned_m loc ∨ owned_w loc → owned' loc) ∧
      (∀ loc, loc < E.s.h.length → owned' loc → (E.hspSt hsp).owned loc) ∧
      CallEffects.InterleavedAt sp.pe.own (hsp ▸ E.sctx).I_outer sp.pe.bounds.length
        (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j))
        owned' h_b ∧
      (∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap h_b) := by
  let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
  have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
  have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
  have hps_sp : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp E.ci.node) B_j with
      | none => false
      | some B_jAt => specPreservesSame E.totalSpec B_jAt (fun x => (E.conf.at E.ci.node).publicSlots.contains x)) = true := by
    change sp.pe.bounds.all _ = true
    have h := E.hpres_same; rw [hsp] at h; exact h
  cases hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node with
  | none => rw [hown_out_map] at hembedOk; cases hembedOk
  | some ownOuter =>
    rw [hown_out_map] at hembedOk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembedOk
    obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
    obtain ⟨he_le_at, he_keep_at, he_nomod⟩ := E.checkOwnEmbed_sp hsp hown_out_map hcoe_e
    induction hwrap with
    | refl =>
      exact ⟨htot_a, owned_a, hge_a, hlt_a, fun loc h => h.elim (fun h1 => hsub_a loc (.inl h1))
        (fun h => h.elim (fun h2 => hsub_a loc (.inr h2)) False.elim), hold_a, hint_a, hsame_a⟩
    | @ownStep owned_w1 owned_w2 h_1 h_2 h12 hown_w ih =>
      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
      obtain ⟨hsc_w, hlen_w, hmod_w, hkeep_w, hmono_w, hnew_w, hdef_w, hcl_w⟩ := hown_w
      have htot_2 : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_2 := by
        refine ⟨Nat.le_trans htot_1.1 hlen_w, fun loc v hv0 => ?_⟩
        have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
        obtain ⟨v₂, hv₂, hch₂⟩ := hmod_w loc v₁ (Nat.lt_of_lt_of_le hlt0 htot_a.1) hv₁
        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
            (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt0] at hch₂
        have hle1 := combineSpecs_bnd_ge_left extra B_outAt (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc
        have hle2 := foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hcomb_mem
        exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
      let owned_2 : Nat → Prop := fun loc => owned_1 loc ∨ (owned_w2 loc ∧ h_1.length ≤ loc ∧ loc < h_2.length)
      have hown_step_outer : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d)
          E.ε.heap owned_1 owned_2 h_1 h_2
          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j)) := by
        refine ⟨hsc_w, hlen_w, ?_, ?_, fun _ => .inl,
          fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
        · intro loc v hlt0 hva
          have hlt_s : loc < E.s.h.length := Nat.lt_of_lt_of_le hlt0 E.hm₀
          obtain ⟨v', hvb, hch2⟩ := hmod_w loc v (Nat.lt_of_lt_of_le hlt_s htot_a.1) hva
          rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
              (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt_s] at hch2
          exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans E.hm₀ htot_a.1)
            (Change.Holds.refl _ _ _) (hch2.mono (he_le_at loc hlt0))⟩
        · intro loc hlt1 hk0 hd_sp hm_sp hno1
          obtain ⟨hd_e, hm_e⟩ := he_nomod hd_sp hm_sp
          apply hkeep_w loc hlt1 _ hd_e hm_e (fun hw => hno1 (hsub_1 loc (.inr (.inr hw))))
          intro _
          by_cases hlt_s : loc < E.s.h.length
          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt_s]
            by_cases hlt0 : loc < E.ε.heap.length
            · have hle := he_le_at loc hlt0; rw [hk0 hlt0] at hle
              cases hb : extra.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
            · exact he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s (fun ho => hno1 (hsub_1 loc (.inl ho))) (.inl hm_sp)
          · exact spec_keep_ge_of_noMod E.s.ok E.hρ hextraNh hd_e hm_e (Nat.le_of_not_lt hlt_s)
        · intro hd_sp hm_sp loc hge hlt
          obtain ⟨hd_e, hm_e⟩ := he_nomod hd_sp hm_sp
          exact .inr ⟨hdef_w hd_e hm_e loc hge hlt, hge, hlt⟩
        · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_1
          rcases hnl_e with (hnc_sp | ⟨honly, hcoe_ew⟩) | hcaps_ok
          · rw [hnc_sp] at hnl1; cases hnl1.1
          · obtain ⟨he_w_le_at, _, _⟩ := E.checkOwnEmbed_sp hsp hown_out_map hcoe_ew
            obtain ⟨hd_e, hm_e⟩ := specOnlyPublicOrPriv_dflt_nomod honly
            exact closedOutRef_of_keep_old hsc_w hcl_1 (fun _ => .inl)
              (fun m hge hlt => .inr ⟨hdef_w hd_e hm_e m hge hlt, hge, hlt⟩)
              (fun l hlt1 h => h.elim id (fun ⟨_, hge1, _⟩ => absurd hlt1 (Nat.not_lt.mpr hge1)))
              (fun m hlt1 hnp hno1 => hkeep_w m hlt1 (fun _ =>
                specOnlyPublicOrPriv_keep E.hcf_of E.hcf_oa (fun loc hp => hsub_1 loc (.inl (hst.privSub loc hp)))
                  E.hold E.hroles honly he_w_le_at hPcov (.inl hextraNh) hnp hno1)
                hd_e hm_e (fun h => hno1 (hsub_1 m (.inr (.inr h)))))
          · let Priv' : Nat → Prop := fun loc => PrivE loc ∨ ((owned_1 loc ∨ Extra loc) ∧ loc < h_a.length)
            let Extra' : Nat → Prop := fun loc => (owned_1 loc ∨ Extra loc) ∧ h_a.length ≤ loc
            have hPlt' : ∀ loc, Priv' loc → loc < h_a.length := fun loc hp =>
              hp.elim (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hPlt loc h) E.hm₀) htot_a.1) (fun h => h.2)
            have hEge' : ∀ loc, Extra' loc → h_a.length ≤ loc ∧ loc < h_1.length := fun loc ⟨hmo, hge⟩ =>
              ⟨hge, hmo.elim (hlt_1 loc) (fun he => (hEge loc he).2)⟩
            have hcov' : ∀ loc, loc < h_a.length → ¬ Priv' loc → modLoc.modLoc loc = false →
                (extra.bnd modLoc E.ρ h_a loc).le .scalar = true := by
              intro loc hlta hnp hnc
              by_cases hlt_s : loc < E.s.h.length
              · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                    (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt_s]
                rw [(hmod_eq loc hlt_s).1] at hnc
                by_cases hlt0 : loc < E.ε.heap.length
                · have hnc0 : isConfined E.W₀ loc = false := by rw [← isConfined_of_roles_eq E.hroles hlt0]; exact hnc
                  exact change_le_trans_poly (he_le_at loc hlt0) (hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0)
                · rw [he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s (fun ho => hnp (.inr ⟨.inl (hsub_1 loc (.inl ho)), hlta⟩)) (.inr hnc)]; rfl
              · have hcov_nil : extra.cov modLoc E.ρ h_a loc = [] := by
                  rw [EffectSpec.cov, List.map_eq_nil_iff, List.filter_eq_nil_iff]
                  intro ⟨R, c⟩ hmem hRm
                  have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c) hmem
                  cases R with
                  | modState => simp [EffectRegion.mem, hnc] at hRm
                  | fields | reach _ _ => simp [regionReadsNoHeap] at hnhR
                  | base r =>
                    simp only [EffectRegion.mem] at hRm
                    have hr_s : r.mem E.ρ E.s.h loc = true := by
                      have := regionMem_of_noHeap (R := .base r) hnhR modLoc E.ρ E.s.h h_a loc
                      simp only [EffectRegion.mem] at this; rw [← this]; exact hRm
                    exact hlt_s (regionReadsNoHeap_lt (modLoc := modLoc) E.s.ok E.hρ hnhR (by simp) hr_s)
                rw [EffectSpec.bnd, hcov_nil, hextraDflt]; rfl
            have hnl' : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
                CallEffects.NoPrivRef Priv' (E.ρ orig.capSlots[i]) := by
              intro i hi hne
              have hc1 := List.all_eq_true.mp hcaps_ok (orig.capSlots[i], i)
                (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by rw [List.getElem_zipIdx]; simp⟩)
              simp only [Bool.or_eq_true, beq_iff_eq] at hc1
              rcases hc1 with (heq_ci | hinert) | hlink
              · exact absurd heq_ci hne
              · have hcs_lt := hcaps_lt orig.capSlots[i] (List.getElem_mem hi)
                have hty := E.he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hcs_lt)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcs_lt, Option.getD_some] at hinert
                have hinert_lc : LocalConfinement.inertTy E.G (E.c.context[orig.capSlots[i]]'hcs_lt) = true := by
                  have hcl : ∀ cl : PositiveNormalization.Clause (List ι),
                      PolyCalls.isInertClause cl = LocalConfinement.inertClause cl := fun cl => by cases cl <;> rfl
                  simpa [PolyCalls.isInertTy, LocalConfinement.inertTy, hcl] using hinert
                have hval_eq : E.ρ orig.capSlots[i] = E.ρm orig.capSlots[i] := by
                  cases hcs_b : (E.g.scopedSlots.at E.ci.node).contains orig.capSlots[i] with
                  | false => exact (ScopedCallbacks.maskScoped_not_mem hcs_b).symm
                  | true =>
                    have hcs_m : orig.capSlots[i] ∈ E.g.scopedSlots.at E.ci.node := List.contains_iff_mem.mp hcs_b
                    have hty' : meaning E.G (E.c.context[orig.capSlots[i]]'hcs_lt) E.s.n E.s.W
                        (ScopedCallbacks.maskVal (E.ρ orig.capSlots[i])) := by
                      simpa [ScopedCallbacks.maskScoped, hcs_m] using hty
                    simpa [CallInstEnv.ρm, CallInstEnv.S, ScopedCallbacks.maskScoped, hcs_m] using
                      (ScopedCallbacks.inertTy_maskVal hinert_lc hty').2
                rw [hval_eq]
                exact PolyCalls.isInertTy_noPrivRef hinert hty Priv'
              · obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hlink
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hop_own⟩ := hcond
                rw [hst.links.1 _ op hmem]
                refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ E.ε.heap.length ≤ loc) (fun loc hl => ?_)
                  (noPrivRef_union (hnl1.2 op hop_own) (refsOk_noPrivRef_ge E.hok₀ (E.hρ₀ op) (fun _ h => h)))
                rcases hl with hp | ⟨ho | he, _⟩
                · exact .inl hp
                · exact .inr (hge_1 loc ho)
                · exact .inr (hEge loc he).1
            have hiff := privExtra_partition_iff (nBase := h_a.length) (PrivE := PrivE) (Extra := Extra)
              (hst_owned := owned_1) (fun loc h => h.elim id (fun hw => hsub_1 loc (.inr (.inr hw)))) (fun _ _ h => h)
            have hcl_2' := hcl_w Priv' Extra' hPlt' hEge' hcov' hnl' (closedOutRef_iff hiff hcl_1)
            exact closedOutRef_iff (fun loc => (privExtra_post_iff hiff (fun loc hw => hsub_1 loc (.inr (.inr hw))) hmono_w hnew_w loc).symm) hcl_2'
      refine ⟨htot_2, owned_2,
        fun loc h => h.elim (hge_1 loc) (fun ⟨_, hge1, _⟩ => Nat.le_trans E.hm₀ (Nat.le_trans htot_1.1 hge1)),
        fun loc h => h.elim (fun h1 => Nat.lt_of_lt_of_le (hlt_1 loc h1) hlen_w) (fun ⟨_, _, hlt2⟩ => hlt2),
        fun loc h => h.elim (fun ho => .inl (hsub_1 loc (.inl ho))) (fun h => h.elim (fun hm => .inl (hsub_1 loc (.inr (.inl hm))))
          (fun hw2 => (hnew_w loc hw2).elim (fun hw1 => .inl (hsub_1 loc (.inr (.inr hw1)))) (fun hnew => .inr ⟨hw2, hnew⟩))),
        fun loc hlt_s h => h.elim (hold_1 loc hlt_s) (fun ⟨_, hge1, _⟩ => absurd hlt_s (Nat.not_lt.mpr (Nat.le_trans htot_1.1 hge1))),
        .ownStep hint_1 hown_step_outer,
        boundsSame_of_totalSpec E.hρ E.hroles hst.links E.hold hst.boundsSame hps_sp htot_2⟩
    | @cbStep owned_w1 _ r_cb args_cb h_1 h_2 _ _ hI_w ih =>
      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
      have hIw' := hIw r_cb args_cb h_1 h_2 hI_w
      have hB_out_holds := (hsp ▸ E.sctx).hbound outerVar B_out hB_out r_cb args_cb h_1 h_2
        ⟨owned_1, hint_1⟩ (hsame_1 B_out hB_out_mem) hIw'.1
      have hB_same_s1 := E.hB_outAt_same hsp hB_out_mem hB_outAt htot_1
      have htot_2 : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_2 := by
        refine ⟨Nat.le_trans htot_1.1 hIw'.2, fun loc v hv0 => ?_⟩
        have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
        obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
        rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs),
            bnd_modLoc_indep_of_noMod (modLoc₂ := CallEffects.WorldPreds.ofWorld E.s.W) hB_noMod,
            hB_same_s1.2 loc hlt0] at hch₂
        have hle1 := combineSpecs_bnd_ge_right extra B_outAt (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc
        have hle2 := foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hcomb_mem
        exact ⟨v₂, hv₂, Change.Holds.trans htot_1.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
      exact ⟨htot_2, owned_1, hge_1, fun loc ho => Nat.lt_of_lt_of_le (hlt_1 loc ho) hIw'.2,
        hsub_1, hold_1, .cbStep hint_1 hout_lt hIw'.1,
        boundsSame_of_totalSpec E.hρ E.hroles hst.links E.hold hst.boundsSame hps_sp htot_2⟩

/-- Every `InterleavedAt` prefix of the callee satisfies `E.totalSpec` at `E.s.h`
and embeds into `SelfPoly` (when `E.g.selfPoly = some sp`). -/
theorem run_props {owned_in : Nat → Prop} {h₁ : Heap}
    (hrun : CallEffects.InterleavedAt E.calleePe.own E.I_inner E.calleePe.bounds.length
      (CallEffects.WorldPreds.ofWorld E.s.W) E.callEnvInner E.s.h
      (E.calleePe.noLeakOf (E.ρ E.fnSlot)) owned_in h₁) :
    E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h₁ ∧
    (∀ {sp} (hsp : E.g.selfPoly = some sp),
       ∃ owned',
         (∀ loc, owned' loc → E.ε.heap.length ≤ loc) ∧
         (∀ loc, owned' loc → loc < h₁.length) ∧
         (∀ loc, (E.hspSt hsp).owned loc ∨ owned_in loc → owned' loc) ∧
         (∀ loc, loc < E.s.h.length → owned' loc → (E.hspSt hsp).owned loc) ∧
         ((sp.isBeforeCb E.ci.node = true ∧
           E.ci.insts.all (fun | .forwardVar .. | .joinInline .. => false | _ => true) = true) →
           sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
           ∀ loc, E.ε.heap.length ≤ loc → loc < h₁.length → owned' loc) ∧
         CallEffects.InterleavedAt sp.pe.own (hsp ▸ E.sctx).I_outer sp.pe.bounds.length
           (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap
           (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j)) owned' h₁ ∧
         ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap h₁) := by
  have hrun_at : CallEffects.InterleavedAt E.ownAtCaller E.I_inner E.calleePe.bounds.length
      (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h (E.calleePe.noLeakOf (E.ρ E.fnSlot)) owned_in h₁ :=
    interleavedAt_mapOwn_gen E.hown_dflt_eq E.hown_mod_eq E.hown_bnd_eq (fun _ h => h) hrun
  clear hrun
  induction hrun_at with
  | refl =>
    refine ⟨EffectSpec.holds_refl _ _ _ _, fun {sp} hsp => ?_⟩
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    exact ⟨hst.owned, hst.ownedGe, hst.ownedLt, fun _ h => h.elim id False.elim, fun _ _ ho => ho,
      fun ⟨hb, _⟩ hd hm loc hge hlt => hst.beforeCb hb hd hm loc hge hlt, hst.interleaved, hst.boundsSame⟩
  | @ownStep owned_m owned_n h_a h_b h12 hown_step ih =>
    obtain ⟨htot_a, hsp_a⟩ := ih
    have htot_b : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b := by
      refine ⟨Nat.le_trans htot_a.1 hown_step.2.1, fun loc v hv0 => ?_⟩
      obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
      obtain ⟨v₂, hv₂, hch₂⟩ := hown_step.2.2.1 loc v₁ (List.getElem?_eq_some_iff.mp hv0).1 hv₁
      exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁
        (hch₂.mono (foldl_combineSpecs_ge_init E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc))⟩
    refine ⟨htot_b, fun {sp} hsp => ?_⟩
    have hownEmbed_sp := E.hownEmbed; simp only [hsp] at hownEmbed_sp
    have hpres_sp := E.hpres_same; simp only [hsp] at hpres_sp
    obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
    let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
    cases hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node with
    | none => rw [hown_out_map] at hownEmbed_sp; cases hownEmbed_sp
    | some ownOuter =>
      rw [hown_out_map] at hownEmbed_sp
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hownEmbed_sp
      obtain ⟨hcoe, hfn_or⟩ := hownEmbed_sp
      have hown_step_outer := E.embedOwnStep hsp hlt_a hsub_a hold_a (fun _ _ => ⟨rfl, rfl⟩)
        hown_out_map (Bool.or_eq_true_iff.mpr hcoe)
        (hfn_or.elim (fun h1 => h1.elim .inl (fun ⟨h2, hw⟩ => .inr (.inl ⟨h2, Bool.or_eq_true_iff.mpr hw⟩)))
          (fun ⟨hcc_conf, hfn_cap⟩ => .inr (.inr fun PrivE Extra hPlt hEge hnl1 => by
            simp only [CallEffects.PolyEffect.noLeakOf, hcc_conf, ↓reduceIte]
            obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hfn_cap
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hop_own⟩ := hcond
            rw [hst.links.1 _ op hmem]
            refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ E.ε.heap.length ≤ loc) (fun loc hl => ?_)
              (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge E.hok₀ (E.hρ₀ op) (fun _ h => h)))
            rcases hl with hp | ⟨ho | he, _⟩
            · exact .inl hp
            · exact .inr (hst.ownedGe loc ho)
            · exact .inr (hEge loc he)))) hown_step
      exact ⟨fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length),
        fun loc h => h.elim (hge_a loc) (fun ⟨_, hgea, _⟩ => Nat.le_trans E.hm₀ (Nat.le_trans htot_a.1 hgea)),
        fun loc h => h.elim (fun ha => Nat.lt_of_lt_of_le (hlt_a loc ha) hown_step.2.1) (fun ⟨_, _, hltb⟩ => hltb),
        fun loc h => h.elim (fun ho => .inl (hsub_a loc (.inl ho)))
          (fun hon => (hown_step.2.2.2.2.2.1 loc hon).elim (fun hom => .inl (hsub_a loc (.inr hom))) (fun hnew => .inr ⟨hon, hnew⟩)),
        fun loc hlt1 h => h.elim (hold_a loc hlt1) (fun ⟨_, hgea, _⟩ => absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))),
        fun hbef hd_sp hm_sp loc hge hltb => if hlta : loc < h_a.length then .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
          else hown_step_outer.2.2.2.2.2.2.1 hd_sp hm_sp loc (Nat.le_of_not_lt hlta) hltb,
        .ownStep hint_a hown_step_outer,
        boundsSame_of_totalSpec E.hρ E.hroles hst.links E.hold hst.boundsSame hpres_sp htot_b⟩
  | @cbStep owned_m k r_cb args_cb h_a h_b h12 hk hI ih =>
    obtain ⟨htot_a, hsp_a⟩ := ih
    have hk_lt : k < E.ci.insts.length := by rw [E.hlen_eq]; exact hk
    obtain ⟨ik, hik⟩ : ∃ ik, E.ci.insts[k]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
    obtain ⟨vs_k, hvs_k, hcv⟩ := E.hvs_get k ik hik
    have hvs_mem : vs_k ∈ E.varSpecs := List.mem_of_getElem? hvs_k
    dsimp only [I_inner] at hI
    split at hI; · exact False.elim hI
    rename_i hcbs_ne
    obtain ⟨_, hI⟩ := hI
    rw [hik] at hI
    cases ik with
    | empty => exact False.elim hI
    | closed spec cbSlot polyCodeIdx =>
      obtain ⟨hsc_a, hlen_ab, ⟨modLoc, hmod_eq, hspec_ab⟩, _⟩ := hI
      obtain ⟨hvs_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hspecNh, hspecDflt, _, hembedOk⟩ := E.unpack_closed hcv
      subst vs_k
      have htot_b : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b := by
        refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
        have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
        obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
        obtain ⟨v₂, hv₂, hch₂⟩ := hspec_ab.2 loc v₁ hv₁
        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
            (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt0] at hch₂
        exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁
          (hch₂.mono (foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hvs_mem))⟩
      refine ⟨htot_b, fun {sp} hsp => ?_⟩
      have hembed_sp := hembedOk; simp only [hsp] at hembed_sp
      have hpres_sp := E.hpres_same; simp only [hsp] at hpres_sp
      obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
      let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
      cases hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node with
      | none => rw [hown_out_map] at hembed_sp; cases hembed_sp
      | some ownOuter =>
        rw [hown_out_map] at hembed_sp
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembed_sp
        obtain ⟨hcoe_s, honly_s⟩ := hembed_sp
        obtain ⟨hs_le_at, hs_keep_at, hs_nomod⟩ := E.checkOwnEmbed_sp hsp hown_out_map hcoe_s
        have hown_s : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d)
            E.ε.heap owned_a (fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
            (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp E.inputs.length j = true → CallEffects.NoPrivRef P (envOf E.L E.d j)) := by
          refine ⟨hsc_a, hlen_ab, ?_, ?_, fun _ => .inl, fun _ h => h, fun _ _ _ hge hlt => .inr ⟨hge, hlt⟩, ?_⟩
          · intro loc v hlt0 hva
            have hlt_s : loc < E.s.h.length := Nat.lt_of_lt_of_le hlt0 E.hm₀
            obtain ⟨v', hvb, hch2⟩ := hspec_ab.2 loc v hva
            rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt_s] at hch2
            exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans E.hm₀ htot_a.1)
              (Change.Holds.refl _ _ _) (hch2.mono (hs_le_at loc hlt0))⟩
          · intro loc hlta hk0 hd_sp hm_sp hno_a
            obtain ⟨_, hspec_nomod⟩ := hs_nomod hd_sp hm_sp
            obtain ⟨v, hva⟩ : ∃ v, h_a[loc]? = some v := ⟨h_a[loc], List.getElem?_eq_getElem hlta⟩
            obtain ⟨v', hvb, hch⟩ := hspec_ab.2 loc v hva
            have hspec_k : spec.bnd modLoc E.ρ h_a loc = .keep := by
              by_cases hlt_s : loc < E.s.h.length
              · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                    (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1).2 loc hlt_s]
                by_cases hlt0 : loc < E.ε.heap.length
                · have hle := hs_le_at loc hlt0; rw [hk0 hlt0] at hle
                  cases hb : spec.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
                · exact hs_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s (fun ho => hno_a (hsub_a loc (.inl ho))) (.inl hm_sp)
              · exact spec_keep_ge_of_noMod E.s.ok E.hρ hspecNh hspecDflt hspec_nomod (Nat.le_of_not_lt hlt_s)
            rw [hspec_k] at hch; simp only [Change.Holds] at hch; rw [hvb, hva, hch]
          · intro PrivE Extra _ _ hPcov hnl1 hcl_a
            rcases honly_s with hnc_sp | ⟨honly_s, hcoe_sw⟩
            · rw [hnc_sp] at hnl1; cases hnl1.1
            obtain ⟨hs_w_le_at, _, _⟩ := E.checkOwnEmbed_sp hsp hown_out_map hcoe_sw
            exact closedOutRef_of_keep_old hsc_a hcl_a (fun _ => .inl)
              (fun m hge hlt => .inr ⟨hge, hlt⟩)
              (fun l hlta h => h.elim id (fun ⟨hgea, _⟩ => absurd hlta (Nat.not_lt.mpr hgea)))
              (fun m hlta hnp hno_a => by
                obtain ⟨v0, hva⟩ : ∃ v0, h_a[m]? = some v0 := ⟨h_a[m], List.getElem?_eq_getElem hlta⟩
                obtain ⟨v1, hvb1, hch⟩ := hspec_ab.2 m v0 hva
                have hspec_k : spec.bnd modLoc E.ρ h_a m = .keep :=
                  specOnlyPublicOrPriv_keep E.hcf_of E.hcf_oa
                    (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp))) E.hold E.hroles
                    honly_s hs_w_le_at hPcov (.inl hspecNh) hnp hno_a
                rw [hspec_k] at hch; simp only [Change.Holds] at hch; rw [hvb1, hva, hch])
        exact ⟨fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length),
          fun loc h => h.elim (hge_a loc) (fun ⟨hgea, _⟩ => Nat.le_trans E.hm₀ (Nat.le_trans htot_a.1 hgea)),
          fun loc h => h.elim (fun ha => Nat.lt_of_lt_of_le (hlt_a loc ha) hlen_ab) (fun ⟨_, hltb⟩ => hltb),
          fun loc h => .inl (hsub_a loc h),
          fun loc hlt1 h => h.elim (hold_a loc hlt1) (fun ⟨hgea, _⟩ => absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))),
          fun hbef hd_sp hm_sp loc hge hltb => if hlta : loc < h_a.length then .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
            else .inr ⟨Nat.le_of_not_lt hlta, hltb⟩,
          .ownStep hint_a hown_s,
          boundsSame_of_totalSpec E.hρ E.hroles hst.links E.hold hst.boundsSame hpres_sp htot_b⟩
    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
      obtain ⟨sp, hsp, hI_out, hlen_ab⟩ := hI
      have hpres_sp := E.hpres_same; simp only [hsp] at hpres_sp
      obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_a hsp
      let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
      obtain ⟨_, _, sp', B_out, B_outAt, _, _, _, _, hsp', hB_out, hB_outAt, hvs_eq, _, _, _, hcbsOk⟩ := E.unpack_forwardVar hcv
      subst vs_k
      have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
      have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
      have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
      have hB_out_holds := (hsp ▸ E.sctx).hbound outerVar B_out hB_out r_cb args_cb h_a h_b
        ⟨owned_a, hint_a⟩ (hsame_a B_out hB_out_mem) hI_out
      have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
        obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil (E.calleePe.callbacks.filter (·.effectVar == k))
          (fun heq => by rw [heq] at hcbs_ne; exact hcbs_ne rfl)
        have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
        cases harg : E.argTms[cb0.param]? with
        | none => rw [harg] at hc1; cases hc1
        | some a =>
          rw [harg] at hc1
          cases a with
          | var s' => exact bnd_noMod_of_cfb (Bool.and_eq_true _ _ |>.mp hc1).2
          | _ => cases hc1
      have hB_same_sa := E.hB_outAt_same hsp hB_out_mem hB_outAt htot_a
      have htot_b : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_b := by
        refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
        have hlt0 : loc < E.s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
        obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
        obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
        rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs),
            bnd_modLoc_indep_of_noMod (modLoc₂ := CallEffects.WorldPreds.ofWorld E.s.W) hB_noMod,
            hB_same_sa.2 loc hlt0] at hch₂
        exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁
          (hch₂.mono (foldl_combineSpecs_ge_mem E.ownAtCaller E.varSpecs (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc hvs_mem))⟩
      refine ⟨htot_b, fun {sp''} hsp'' => ?_⟩
      have hsp_eq : sp'' = sp := Option.some.inj (hsp''.symm.trans hsp); subst hsp_eq
      exact ⟨owned_a, hge_a, fun loc ho => Nat.lt_of_lt_of_le (hlt_a loc ho) hlen_ab,
        hsub_a, hold_a, (fun ⟨_, hall'⟩ _ _ => by
          have := List.all_eq_true.mp hall' (.forwardVar outerVar cbLinkParam freshOwnedSlots) (List.mem_of_getElem? hik)
          cases this),
        .cbStep hint_a hout_lt hI_out,
        boundsSame_of_totalSpec E.hρ E.hroles hst.links E.hold hst.boundsSame hpres_sp htot_b⟩
    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
      obtain ⟨sp, hsp, _, _, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, _⟩ := hI
      obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_a hsp
      obtain ⟨_, _, sp', B_out, B_outAt, _, _, pce, _, capCbIdx, _, _, orig, _,
        _, _, hsp', hB_out, hB_outAt, rfl, _, _, hpce, hpcek, _, horig, _,
        horigOk, _, _, hextraNh, hextraDflt, _, hembedOk, _, hcbsOk⟩ := E.unpack_joinInline hcv
      have : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst sp'
      have hcap_eq : capCbIdx = capCbIdx' := by have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
      subst hcap_eq
      have horig_eq : orig = orig' := by rw [horig'] at horig; cases horig; rfl
      subst horig_eq
      have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
        obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil (E.calleePe.callbacks.filter (·.effectVar == k))
          (fun heq => by rw [heq] at hcbs_ne; exact hcbs_ne rfl)
        exact bnd_noMod_of_cfb (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcbsOk cb0 hcb0)).2
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, _⟩, hzip_cap⟩, _⟩, _⟩ := horigOk
      have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < E.c.context.length :=
        closure_capSlots_lt hlen_cap (fun x hx => by
          have := hzip_cap x hx; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢; exact this)
      obtain ⟨htot_b, owned', hge', hlt', hsub', hold', hint', hsame'⟩ :=
        E.joinInline_embed hsp hB_out hB_outAt hvs_mem hextraNh hextraDflt hB_noMod hembedOk hcaps_lt hmod_eq
          htot_a hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap
      refine ⟨htot_b, fun {sp''} hsp'' => ?_⟩
      have hsp_eq : sp'' = sp := Option.some.inj (hsp''.symm.trans hsp); subst hsp_eq
      exact ⟨owned', hge', hlt', fun loc h => hsub' loc (h.elim .inl (fun hm => .inr (.inl hm))), hold',
        (fun ⟨_, hall'⟩ _ _ => by
          have := List.all_eq_true.mp hall' (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots) (List.mem_of_getElem? hik)
          cases this),
        hint', hsame'⟩

end CallInstEnv

end CallInstEmbed

end Verification.TolerantFrames
