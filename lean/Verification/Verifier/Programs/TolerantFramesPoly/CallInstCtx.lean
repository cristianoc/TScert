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

/-! ## Section 4b: Unpacked `checkCallInst` context (`CallInstEnv`) and shared predicates -/

section CallInstCtx

variable {ι : Type} [DecidableEq ι]

/-- Bundled static context and unpacked invariants for a verified `checkCallInst` node.
Constructed once in `checkCallInst_sound` and consumed by `CallInstEmbed`, `CallInstBounds`,
and `CallInstCallbacks` so each sub-proof compiles independently under default heartbeats. -/
structure CallInstEnv (k₀ : Nat) (ι : Type) [DecidableEq ι] where
  G : NormalGraph ι
  images : InstanceImageCheck G
  codes : CodeEntry ι → Bool
  sums : List (ReadSummary ι)
  claims : List (PointClaim ι)
  inputs : List (Ty ι)
  polyCodes : List (PolyCodeEntry ι)
  g : PolyCalls.Goal
  conf : LocalConfinement.Table
  widthFn : Nat → Nat
  node : Node
  c : PointClaim ι
  stepK : HeapKnowledge.Knowledge
  ci : PolyCalls.CallInst
  W₀ : WorldT k₀
  L : List Tm
  d : Tm
  ε : HeapKnowledge.EntryState
  ρ : Env
  s : IndexedHeap
  Priv : Nat → Prop
  sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp
  drv : ProgramCertificates.Evidence ι
  fnSlot : Nat
  recvTm : Tm
  argTms : List Tm
  eff : CallEffects.Effect
  paramTys : List (Ty ι)
  calleePe : CallEffects.PolyEffect
  ownAtCaller : EffectSpec
  varSpecs : List EffectSpec
  hci_find : g.callInsts.find? (·.node == ci.node) = some ci
  hexpr : node.expression = .invoke (.var fnSlot) recvTm argTms
  hsel : ExpressionEffects.selectedEffect drv = some eff
  hpe : eff.poly = some calleePe
  hpolyCodes : PolyCodesSoundAt G polyCodes
  hwl : widthFn ci.node = c.context.length
  hok₀ : HeapOk k₀ W₀ ε.heap
  hρ₀ : RootsOk W₀ (envOf L d)
  he : EnvOk G c.context (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) s.n s.W
  hkS : HeapKnowledge.Holds stepK ε (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) s.h
  hS : ScopedCallbacks.ScopedSlotsAt g.scopedSlots ci.node ρ
  hρ : RootsOk s.W ρ
  hle_n : s.n ≤ k₀
  hwext : WExt (trunc s.n hle_n W₀) s.W
  hm₀ : ε.heap.length ≤ s.h.length
  hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc
  hcf : LocalConfinement.ConfinedWith conf widthFn ci.node ρ ε.heap.length s.h Priv
  hold : LocalConfinement.OldPublicAt conf ci.node ρ W₀ ε.heap s.h
  hpubEntry : ∀ sp, g.selfPoly = some sp →
    ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap
  hclos : PolyCalls.ClosureAt g.closures ci.node ρ
  hspSt : ∀ {sp} (hsp : g.selfPoly = some sp), SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv
  hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true
  hscoped_ρ : ∀ i, Scoped 0 (ρ i)
  hfnV : isVal (ρ fnSlot) = true
  hlen_eq : ci.insts.length = calleePe.bounds.length
  hci_width : ci.width = c.context.length
  hcbs_lt' : calleePe.callbacks.all (fun cb => cb.effectVar < calleePe.bounds.length) = true
  hpub_sub : ci.pubSlots.all (conf.at ci.node).publicSlots.contains = true
  hown_bnd_eq : ∀ modLoc' h' l,
    ownAtCaller.bnd modLoc' ρ h' l =
    calleePe.own.bnd modLoc' (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) h' l
  hown_dflt_eq : ownAtCaller.dflt = calleePe.own.dflt
  hown_mod_eq : ownAtCaller.hasModState = calleePe.own.hasModState
  hownEmbed : (match g.selfPoly with
    | none => true
    | some sp =>
      match PolyCalls.mapSelfOwn sp ci.node with
      | none => false
      | some ownOuter =>
        (checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) ownAtCaller ownOuter
          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders) ||
         checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.canonEffectSpec (sp.links.at ci.node) ownAtCaller) ownOuter
          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders)) &&
        (!sp.pe.ownConfined ||
          (PolyCalls.specOnlyPublicOrPriv (conf.at ci.node) ownAtCaller &&
            (checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.widenPublicNonKeep (conf.at ci.node) ownAtCaller) ownOuter
              (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders) ||
             checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.canonEffectSpec (sp.links.at ci.node) (PolyCalls.widenPublicNonKeep (conf.at ci.node) ownAtCaller)) ownOuter
              (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders))) ||
          (calleePe.ownConfined &&
            (sp.links.at ci.node).links.any fun (s, op) =>
              s == fnSlot && PolyCalls.isOwnCaptureSlot sp inputs.length op))) = true
  hfreshAnchAll : (!(ci.insts.any fun
      | .forwardVar _ _ fr => !fr.isEmpty
      | .joinInline _ _ _ _ fr => !fr.isEmpty
      | _ => false) ||
    ci.insts.zipIdx.all fun (ik, k) =>
      (calleePe.callbacks.filter (·.effectVar == k)).isEmpty ||
      ((calleePe.callbacks.filter (·.effectVar == k)).all (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
       match ik with
       | .empty => true
       | .closed _ cbSlot _ => cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
       | .joinInline _ _ cbSlot _ _ => cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
       | .forwardVar _ cbLinkParam _ => cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam)) = true
  hmodGuardAll : (ci.insts.zipIdx.all fun (ik, k) =>
    let hasMod := match ik with
      | .closed spec _ _ => spec.hasModState
      | .joinInline _ extra _ _ _ => extra.hasModState
      | _ => false
    !hasMod || match calleePe.bounds[k]?.bind (PolyCalls.mapEffectSpec (PolyCalls.callArgSlotOf (.invoke (.var fnSlot) recvTm argTms))) with
      | some B_at => PolyCalls.modStateBoundGuard (varSpecs.foldl combineSpecs ownAtCaller) (conf.at ci.node) B_at
          (stepK.links.filter fun lk => !(g.scopedSlots.at ci.node).contains lk.cell && !(g.scopedSlots.at ci.node).contains lk.value)
      | none => false) = true
  hres_eq : ci.resultSpec = varSpecs.foldl combineSpecs ownAtCaller
  hres_wf : ci.resultSpec.wf = true
  hpres_same : (match g.selfPoly with
    | none => true
    | some sp =>
      sp.pe.bounds.all fun B_j =>
        specReadsNoHeap B_j ||
        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
        | none => false
        | some B_jAt => specPreservesSame (varSpecs.foldl combineSpecs ownAtCaller) B_jAt
            (fun x => (conf.at ci.node).publicSlots.contains x)) = true
  hciScopedOk : (ci.insts.zipIdx.all fun (ik, k) =>
    let S := g.scopedSlots.at ci.node
    let framed := g.framedAt (some conf) ci.node
    let cbs := calleePe.callbacks.filter (·.effectVar == k)
    match ik with
    | .empty => true
    | .forwardVar outerVar _ _ =>
      match g.selfPoly with
      | some sp => cbs.all fun cb => ScopedCallbacks.checkForwardPre sp ci.node argTms outerVar cb S
      | none => false
    | .closed _ cbSlot polyCodeIdx =>
      match polyCodes[polyCodeIdx]?, (g.closures.at ci.node).find? (·.1 == cbSlot) with
      | some pce, some (_, orig) =>
        orig.capSlots.all (!S.contains ·) &&
        cbs.all fun cb => ScopedCallbacks.checkScopedFactsAtCall framed stepK S argTms cb orig.capSlots pce.entry.arity pce.entryFacts
      | _, _ => false
    | .joinInline outerVar _ cbSlot polyCodeIdx _ =>
      let outerPreEmpty := match g.selfPoly with
        | some sp => (sp.pe.callbacks.filter (·.effectVar == outerVar)).all (·.callbackPre.isNone)
        | none => false
      outerPreEmpty &&
      match polyCodes[polyCodeIdx]?, (g.closures.at ci.node).find? (·.1 == cbSlot) with
      | some pce, some (_, orig) =>
        let capOk := match pce.kind with
          | .wrapper _ capCbIdx _ capNonEscaping =>
            orig.capSlots.zipIdx.all fun (cs, i) => !S.contains cs || (i == capCbIdx && capNonEscaping)
          | _ => false
        capOk &&
        cbs.all fun cb => ScopedCallbacks.checkScopedFactsAtCall framed stepK S argTms cb orig.capSlots pce.entry.arity pce.entryFacts
      | _, _ => false) = true
  hres_ns : ScopedCallbacks.specMentionsNone (g.scopedSlots.at ci.node) ci.resultSpec = true
  hcf_m : LocalConfinement.ConfinedWith conf widthFn ci.node (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) ε.heap.length s.h Priv
  hold_m : LocalConfinement.OldPublicAt conf ci.node (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ) W₀ ε.heap s.h
  hρ_m : RootsOk s.W (ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ)
  hvs_get : ∀ idx ik, ci.insts[idx]? = some ik →
    ∃ vs, varSpecs[idx]? = some vs ∧
      PolyCalls.checkCallInstVar G inputs polyCodes g (conf.at ci.node) node fnSlot argTms c ci.node calleePe
        ownAtCaller paramTys
        (match g.selfPoly with | none => true | some sp => sp.isBeforeCb ci.node)
        (stepK.links.filter fun lk => !(g.scopedSlots.at ci.node).contains lk.cell && !(g.scopedSlots.at ci.node).contains lk.value)
        idx ik = some vs

namespace CallInstEnv

variable {k₀ : Nat} (E : CallInstEnv k₀ ι)

def S : List Nat := E.g.scopedSlots.at E.ci.node
def ρm : Env := ScopedCallbacks.maskScoped E.S E.ρ
def totalSpec : EffectSpec := E.varSpecs.foldl combineSpecs E.ownAtCaller
def callEnvInner : Env := callEnv (instantiate 0 E.ρ E.recvTm) (E.argTms.map (instantiate 0 E.ρ))
def nonScopedLinks : HeapLinks.Links :=
  E.stepK.links.filter fun lk => !E.S.contains lk.cell && !E.S.contains lk.value

theorem hcf_at : LocalConfinement.ConfinedAt E.conf E.widthFn E.ci.node E.ρ E.ε.heap.length E.s.h := ⟨E.Priv, E.hcf⟩
theorem hcf_bd : ∀ loc, E.Priv loc → E.ε.heap.length ≤ loc ∧ loc < E.s.h.length := E.hcf.1
theorem hcf_cl : ClosedOut E.s.h E.Priv := E.hcf.2.1
theorem hcf_of : OwnedFields E.ρ (E.conf.at E.ci.node).owned E.Priv := E.hcf.2.2.1
theorem hcf_oa : OwnedArrays E.s.h E.ρ (E.conf.at E.ci.node).ownedArr E.Priv := E.hcf.2.2.2.1
theorem hcf_hl : HoldersCoverB E.c.context.length E.ρ (E.conf.at E.ci.node).holders E.Priv := E.hwl ▸ E.hcf.2.2.2.2.2.1

def cbSigs : Nat → Fam × ArgFam × Fam := fun pidx =>
  match extractCbArrowUnique E.G (E.paramTys.getD pidx []) with
  | some (rc, argTysCb, resTyCb) =>
      (interT undefT (meaning E.G rc), ArgsShort (argTysCb.map (meaning E.G)), meaning E.G resTyCb)
  | none => (fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False)

def AnchStep (cbVal : Val) (r_cb : Val) (args_cb : List Val) (h₁ h₂ : Heap) : Prop :=
  ∀ (P : Nat → Prop), (∀ m, P m → m < h₁.length) →
    CallEffects.ClosedOutRef h₁ P → CallEffects.NoPrivRef P cbVal →
    CallEffects.NoPrivRef P r_cb → (∀ a ∈ args_cb, CallEffects.NoPrivRef P a) →
    (∀ m, P m → h₂[m]? = h₁[m]?) ∧ CallEffects.ClosedOutRef h₂ P

def InertArgs (k : Nat) (r_cb : Val) (args_cb : List Val) : Prop :=
  (E.calleePe.callbacks.filter (·.effectVar == k)).all
    (fun cb => PolyCalls.isInertCbParam E.G (E.paramTys.getD cb.param [])) = true →
    ∀ (P : Nat → Prop), CallEffects.NoPrivRef P r_cb ∧ ∀ a ∈ args_cb, CallEffects.NoPrivRef P a

def I_inner : Nat → Val → List Val → Heap → Heap → Prop := fun k r_cb args_cb h₁ h₂ =>
  if (E.calleePe.callbacks.filter (·.effectVar == k)).isEmpty then False
  else E.InertArgs k r_cb args_cb ∧
  match E.ci.insts[k]? with
  | some (.closed spec cbSlot _) =>
      CallEffects.HeapScoped h₁ ∧
      h₁.length ≤ h₂.length ∧
      (∃ modLoc : CallEffects.WorldPreds,
        (∀ m, m < E.s.h.length → modLoc.modLoc m = isConfined E.s.W m ∧ modLoc.fieldLoc m = isFieldLoc E.s.W m) ∧
        spec.Holds modLoc E.ρ h₁ h₂) ∧
      AnchStep (E.ρ cbSlot) r_cb args_cb h₁ h₂
  | some (.forwardVar outerVar _ _) =>
      ∃ (sp : PolyCalls.SelfPoly) (hsp : E.g.selfPoly = some sp),
        (hsp ▸ E.sctx).I_outer outerVar r_cb args_cb h₁ h₂ ∧ h₁.length ≤ h₂.length
  | some (.joinInline outerVar extra cbSlot polyCodeIdx _) =>
      ∃ (sp : PolyCalls.SelfPoly) (hsp : E.g.selfPoly = some sp),
        (∃ (m₁ : Nat) (V₁ : WorldT m₁), HeapOk m₁ V₁ h₁ ∧ RootsOk V₁ E.ρ) ∧
        h₁.length ≤ h₂.length ∧
        (∃ (modLoc : CallEffects.WorldPreds) (orig : _) (capCbIdx : _), (E.g.closures.at E.ci.node).find? (·.1 == cbSlot) = some (cbSlot, orig) ∧
          (∀ pce', E.polyCodes[polyCodeIdx]? = some pce' →
            match pce'.kind with | .wrapper _ ci_idx _ _ => ci_idx = capCbIdx | _ => True) ∧
          (∀ m, m < E.s.h.length → modLoc.modLoc m = isConfined E.s.W m ∧ modLoc.fieldLoc m = isFieldLoc E.s.W m) ∧
          CallEffects.Interleaved extra (fun _ => fun r a h_a h_b =>
              (hsp ▸ E.sctx).I_outer outerVar r a h_a h_b ∧
              h_a.length ≤ h_b.length ∧
              ((∀ pce', E.polyCodes[polyCodeIdx]? = some pce' →
                  match pce'.kind with | .wrapper _ _ cb _ => cb ≠ ⟨[], .any⟩ | _ => True) →
                ∀ B_out B_outAt, sp.pe.bounds[outerVar]? = some B_out →
                  mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt →
                  B_outAt.Same modLoc E.ρ h₁ h_a) ∧
              (∀ es, (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es →
                PolyCalls.isInertCbParam E.G (E.inputs.getD es []) = true →
                ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)) 1
            modLoc E.ρ h₁ h₂ (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (E.ρ orig.capSlots[i]))) ∧
        AnchStep (E.ρ cbSlot) r_cb args_cb h₁ h₂
  | _ => False

/-! ### `checkCallInstVar` unpackers (unpacked once per `CallInstKind`) -/

theorem unpack_closed {idx : Nat} {spec : EffectSpec} {cbSlot polyCodeIdx : Nat} {vs : EffectSpec}
    (hcv : PolyCalls.checkCallInstVar E.G E.inputs E.polyCodes E.g (E.conf.at E.ci.node) E.node E.fnSlot E.argTms E.c E.ci.node E.calleePe
        E.ownAtCaller E.paramTys
        (match E.g.selfPoly with | none => true | some sp => sp.isBeforeCb E.ci.node)
        E.nonScopedLinks idx (.closed spec cbSlot polyCodeIdx) = some vs) :
    vs = spec ∧
    ∃ B_k B_at pce codeSpec orig,
      E.calleePe.bounds[idx]? = some B_k ∧
      mapEffectSpec (callArgSlotOf E.node.expression) B_k = some B_at ∧
      E.polyCodes[polyCodeIdx]? = some pce ∧
      pce.kind = .closed codeSpec ∧
      pce.entry.spine.isSome = false ∧
      (E.g.closures.at E.ci.node).find? (·.1 == cbSlot) = some (cbSlot, orig) ∧
      (orig.arity == pce.entry.arity && orig.exprs == pce.entry.exprs && orig.conts == pce.entry.conts &&
       orig.start == pce.entry.start && orig.kind == .call && orig.rest == false &&
       orig.capSlots.length == pce.entry.captures.length &&
       (orig.capSlots.zip pce.entry.captures).all fun (cs, capTy) =>
         cs < E.c.context.length && E.c.context.getD cs [] == capTy) = true ∧
      ((E.calleePe.callbacks.filter (·.effectVar == idx)).all fun cb =>
        E.argTms[cb.param]? == some (.var cbSlot) &&
        match extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
        | some sig => cbRowMatches E.G pce.entry sig
        | none => false) = true ∧
      mapEffectSpec (fun s => if s ≥ 1 + pce.entry.arity then orig.capSlots[s - (1 + pce.entry.arity)]? else none) codeSpec = some spec ∧
      specReadsNoHeap spec = true ∧
      spec.dflt = .keep ∧
      checkWithinBound E.c.context.length (E.conf.at E.ci.node) spec B_at = true ∧
      (match E.g.selfPoly with
        | none => true
        | some sp =>
          match mapSelfOwn sp E.ci.node with
          | none => false
          | some ownOuter =>
            checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) spec ownOuter &&
            (!sp.pe.ownConfined ||
              (specOnlyPublicOrPriv (E.conf.at E.ci.node) spec &&
                checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (widenPublicNonKeep (E.conf.at E.ci.node) spec) ownOuter))) = true := by
  unfold checkCallInstVar at hcv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
  obtain ⟨B_k, hB_k, B_at, hB_at, pce, hpce, hcv⟩ := hcv
  cases hpcek : pce.kind with
  | wrapper _ _ _ _ => rw [hpcek] at hcv; cases hcv
  | closed codeSpec =>
    rw [hpcek] at hcv; dsimp only at hcv
    cases hsp0 : pce.entry.spine.isSome with
    | true => rw [hsp0] at hcv; cases hcv
    | false =>
      rw [hsp0] at hcv
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
      obtain ⟨⟨fst, orig⟩, horig, hcv⟩ := hcv
      have hfst : fst = cbSlot := by simpa using List.find?_some horig
      subst fst
      obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨⟨⟨horigOk, hcbsOk⟩, ⟨⟨hmapCap, hspecNh⟩, hspecDflt⟩, hwithin⟩, hembedOk⟩ := hall
      refine ⟨rfl, B_k, B_at, pce, codeSpec, orig, hB_k, hB_at, hpce, hpcek, hsp0, horig,
        by simp only [Bool.and_eq_true, beq_iff_eq]; exact horigOk,
        hcbsOk, hmapCap, hspecNh, hspecDflt, hwithin, ?_⟩
      cases hsp' : E.g.selfPoly with
      | none => rfl
      | some sp' => rw [hsp'] at hembedOk; exact hembedOk

theorem unpack_forwardVar {idx outerVar cbLinkParam : Nat} {freshOwnedSlots : List Nat} {vs : EffectSpec}
    (hcv : PolyCalls.checkCallInstVar E.G E.inputs E.polyCodes E.g (E.conf.at E.ci.node) E.node E.fnSlot E.argTms E.c E.ci.node E.calleePe
        E.ownAtCaller E.paramTys
        (match E.g.selfPoly with | none => true | some sp => sp.isBeforeCb E.ci.node)
        E.nonScopedLinks idx (.forwardVar outerVar cbLinkParam freshOwnedSlots) = some vs) :
    ∃ B_k B_at sp B_out B_outAt es oArr,
      E.calleePe.bounds[idx]? = some B_k ∧
      mapEffectSpec (callArgSlotOf E.node.expression) B_k = some B_at ∧
      E.g.selfPoly = some sp ∧
      sp.pe.bounds[outerVar]? = some B_out ∧
      mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt ∧
      vs = B_outAt ∧
      (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es ∧
      extractCbArrowUnique E.G (E.inputs.getD es []) = some oArr ∧
      (freshOwnedSlots.isEmpty ||
        (E.calleePe.ownConfined && E.fnSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains E.fnSlot &&
          (E.ownAtCaller.dflt == .keep && E.ownAtCaller.entries.all fun (R, ch) =>
            ch.le .scalar || R == .modState || isPrivOwnedRegion (E.conf.at E.ci.node).owned (E.conf.at E.ci.node).ownedArr R))) = true ∧
      ((E.calleePe.callbacks.filter (·.effectVar == idx)).all fun cb =>
        match E.argTms[cb.param]? with
        | some (.var s) =>
          s == cbLinkParam &&
          (sp.links.at E.ci.node).links.contains (s, es) &&
          extractCbArrowUnique E.G (E.paramTys.getD cb.param []) == some oArr &&
          checkForwardBound E.G (E.paramTys.getD cb.param []) s E.c.context.length (E.conf.at E.ci.node) freshOwnedSlots B_outAt B_at E.nonScopedLinks
        | _ => false) = true := by
  unfold checkCallInstVar at hcv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
  obtain ⟨B_k, hB_k, B_at, hB_at, sp, hsp, B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, hcv⟩ := hcv
  obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
  simp only [Bool.and_eq_true] at hall
  exact ⟨B_k, B_at, sp, B_out, B_outAt, es, oArr, hB_k, hB_at, hsp, hB_out, hB_outAt, rfl, hes, hoArr, hall.1, hall.2⟩

theorem unpack_joinInline {idx outerVar cbSlot polyCodeIdx : Nat} {extra : EffectSpec} {freshOwnedSlots : List Nat} {vs : EffectSpec}
    (hcv : PolyCalls.checkCallInstVar E.G E.inputs E.polyCodes E.g (E.conf.at E.ci.node) E.node E.fnSlot E.argTms E.c E.ci.node E.calleePe
        E.ownAtCaller E.paramTys
        (match E.g.selfPoly with | none => true | some sp => sp.isBeforeCb E.ci.node)
        E.nonScopedLinks idx (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots) = some vs) :
    ∃ B_k B_at sp B_out B_outAt es oArr pce codeExtra capCbIdx codeBound capNonEscaping orig outerCbSlot,
      E.calleePe.bounds[idx]? = some B_k ∧
      mapEffectSpec (callArgSlotOf E.node.expression) B_k = some B_at ∧
      E.g.selfPoly = some sp ∧
      sp.pe.bounds[outerVar]? = some B_out ∧
      mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt ∧
      vs = combineSpecs extra B_outAt ∧
      (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es ∧
      extractCbArrowUnique E.G (E.inputs.getD es []) = some oArr ∧
      E.polyCodes[polyCodeIdx]? = some pce ∧
      pce.kind = .wrapper codeExtra capCbIdx codeBound capNonEscaping ∧
      pce.entry.spine.isSome = false ∧
      (E.g.closures.at E.ci.node).find? (·.1 == cbSlot) = some (cbSlot, orig) ∧
      orig.capSlots[capCbIdx]? = some outerCbSlot ∧
      (orig.arity == pce.entry.arity && orig.exprs == pce.entry.exprs && orig.conts == pce.entry.conts &&
       orig.start == pce.entry.start && orig.kind == .call && orig.rest == false &&
       orig.capSlots.length == pce.entry.captures.length &&
       (!((E.g.scopedSlots.at E.ci.node).contains outerCbSlot) || capNonEscaping) &&
       (orig.capSlots.zip pce.entry.captures).all (fun (cs, capTy) =>
         cs < E.c.context.length && E.c.context.getD cs [] == capTy) &&
       (sp.links.at E.ci.node).links.contains (outerCbSlot, es) &&
       extractCbArrowUnique E.G (pce.entry.captures.getD capCbIdx []) == some oArr) = true ∧
      mapEffectSpec (fun s => if s ≥ 1 + pce.entry.arity then orig.capSlots[s - (1 + pce.entry.arity)]? else none) codeExtra = some extra ∧
      ((codeBound == ⟨[], .any⟩ && B_at.wf &&
        B_at.entries.all fun (R, ch) =>
          ch == .keep && (regionReadsNoHeap R || match R with
            | .reach x _ => freshOwnedSlots.isEmpty || (x < E.c.context.length && !(E.conf.at E.ci.node).holders.contains x)
            | _ => false)) ||
       mapEffectSpec (fun s => if s ≥ 1 + pce.entry.arity then orig.capSlots[s - (1 + pce.entry.arity)]? else none) codeBound == some B_outAt) = true ∧
      specReadsNoHeap extra = true ∧
      extra.dflt = .keep ∧
      checkWithinBound E.c.context.length (E.conf.at E.ci.node) extra
        (if freshOwnedSlots.isEmpty then B_at else stripPrivKeep (E.conf.at E.ci.node) B_at) = true ∧
      (match mapSelfOwn sp E.ci.node with
        | none => false
        | some ownOuter =>
          checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) extra ownOuter &&
          (!sp.pe.ownConfined ||
            (specOnlyPublicOrPriv (E.conf.at E.ci.node) extra &&
              checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (widenPublicNonKeep (E.conf.at E.ci.node) extra) ownOuter) ||
            (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
              ci_idx == capCbIdx || isInertTy E.G (E.c.context.getD cs []) ||
              (sp.links.at E.ci.node).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp E.inputs.length op))) = true ∧
      (freshOwnedSlots.isEmpty ||
        (E.calleePe.ownConfined && E.fnSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains E.fnSlot &&
          (E.ownAtCaller.dflt == .keep && E.ownAtCaller.entries.all fun (R, ch) =>
            ch.le .scalar || R == .modState || isPrivOwnedRegion (E.conf.at E.ci.node).owned (E.conf.at E.ci.node).ownedArr R) &&
          cbSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbSlot &&
          extra.entries.all fun (R, ch) => ch == .keep || R == .modState || isPrivOwnedRegion (E.conf.at E.ci.node).owned (E.conf.at E.ci.node).ownedArr R)) = true ∧
      ((E.calleePe.callbacks.filter (·.effectVar == idx)).all fun cb =>
        E.argTms[cb.param]? == some (.var cbSlot) &&
        (match extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
         | some sig => cbRowMatches E.G pce.entry sig
         | none => false) &&
        (freshOwnedSlots.isEmpty || isInertCbParam E.G (E.paramTys.getD cb.param [])) &&
        checkForwardBound E.G (E.inputs.getD es []) outerCbSlot E.c.context.length (E.conf.at E.ci.node) freshOwnedSlots B_outAt B_at E.nonScopedLinks) = true := by
  unfold checkCallInstVar at hcv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
  obtain ⟨B_k, hB_k, B_at, hB_at, sp, hsp, B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, pce, hpce, hcv⟩ := hcv
  cases hpcek : pce.kind with
  | closed _ => rw [hpcek] at hcv; cases hcv
  | wrapper codeExtra capCbIdx codeBound capNonEscaping =>
    rw [hpcek] at hcv; dsimp only at hcv
    cases hsp0 : pce.entry.spine.isSome with
    | true => rw [hsp0] at hcv; cases hcv
    | false =>
      rw [hsp0] at hcv
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
      obtain ⟨⟨fst, orig⟩, horig, outerCbSlot, houterCb, hcv⟩ := hcv
      have hfst : fst = cbSlot := by simpa using List.find?_some horig
      subst fst
      obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      obtain ⟨⟨⟨horigOk, ⟨⟨⟨hmapEx, hmapBd⟩, hextraNh⟩, hextraDflt⟩, hwithin⟩, hembedOk⟩, ⟨hfrExOk, hcbsOk⟩⟩ := hall
      refine ⟨B_k, B_at, sp, B_out, B_outAt, es, oArr, pce, codeExtra, capCbIdx, codeBound, capNonEscaping, orig, outerCbSlot,
        hB_k, hB_at, hsp, hB_out, hB_outAt, rfl, hes, hoArr, hpce, hpcek, hsp0, horig, houterCb,
        ?_, hmapEx, hmapBd, hextraNh, hextraDflt, hwithin, ?_, hfrExOk, hcbsOk⟩
      · simp only [Bool.and_eq_true, beq_iff_eq]; exact horigOk
      · rw [hsp] at hembedOk; exact hembedOk

/-! ### Shared derived lemmas on `CallInstEnv` -/

theorem hcbSigs : ∀ cb ∈ E.calleePe.callbacks,
    cbSigOf E.G (meaning E.G) (E.paramTys.getD cb.param [])
      (E.cbSigs cb.param).1 (E.cbSigs cb.param).2.1 (E.cbSigs cb.param).2.2 := by
  intro cb hcb
  have hk_lt : cb.effectVar < E.ci.insts.length := by
    rw [E.hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp E.hcbs_lt' cb hcb)
  obtain ⟨ik, hik⟩ : ∃ ik, E.ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
  obtain ⟨vs, _, hcv⟩ := E.hvs_get cb.effectVar ik hik
  have hcb_in_k : cb ∈ E.calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
    List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
  have huniq : (extractCbArrowUnique E.G (E.paramTys.getD cb.param [])).isSome = true := by
    cases ik with
    | empty =>
      unfold checkCallInstVar at hcv
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
      obtain ⟨_, _, _, _, hcv⟩ := hcv
      obtain ⟨hok, _⟩ := opt_ite_some_none hcv
      exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hok cb hcb_in_k)).1
    | closed spec cbSlot polyCodeIdx =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcbsOk, _⟩ := E.unpack_closed hcv
      have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcbsOk cb hcb_in_k)).2
      cases hu0 : extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
      | none => rw [hu0] at h1; cases h1
      | some _ => rfl
    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcbsOk⟩ := E.unpack_forwardVar hcv
      have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
      cases harg : E.argTms[cb.param]? with
      | none => rw [harg] at h1; cases h1
      | some a =>
        rw [harg] at h1
        cases a with
        | var s' => simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1.2]; rfl
        | _ => cases h1
    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcbsOk⟩ :=
        E.unpack_joinInline hcv
      have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
      simp only [Bool.and_eq_true] at h1
      have h1' := h1.1.1.2
      cases hu0 : extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
      | none => rw [hu0] at h1'; cases h1'
      | some _ => rfl
  cases hu : extractCbArrowUnique E.G (E.paramTys.getD cb.param []) with
  | none => rw [hu] at huniq; cases huniq
  | some pair =>
    dsimp only [cbSigs]; rw [hu]; exact extractCbArrowUnique_exists hu

theorem hI_len : ∀ k r_cb args_cb h₁ h₂, k < E.calleePe.bounds.length →
    E.I_inner k r_cb args_cb h₁ h₂ → h₁.length ≤ h₂.length := by
  intro k r_cb args_cb h₁ h₂ _ hI
  dsimp only [I_inner] at hI
  split at hI; · exact False.elim hI
  obtain ⟨_, hI⟩ := hI
  cases hik : E.ci.insts[k]? with
  | none => rw [hik] at hI; exact False.elim hI
  | some ik =>
    rw [hik] at hI
    cases ik with
    | empty => exact False.elim hI
    | closed _ _ _ => exact hI.2.1
    | forwardVar _ _ _ => obtain ⟨_, _, _, hlen⟩ := hI; exact hlen
    | joinInline _ _ _ _ _ => obtain ⟨_, _, _, hlen, _⟩ := hI; exact hlen

theorem hpub_mod : ∀ y acc loc, (E.conf.at E.ci.node).publicSlots.contains y = true →
    reachMem acc E.ρ E.s.h y loc = true → isConfined E.s.W loc = false := by
  intro y acc loc hpy hrm
  have hym : y ∈ (E.conf.at E.ci.node).publicSlots := List.contains_iff_mem.mp hpy
  have hne : (E.conf.at E.ci.node).publicSlots ≠ [] := fun he => by rw [he] at hym; cases hym
  obtain ⟨hcl, hdir⟩ := E.hold.1 hne
  exact ModuleOwnership.oldPublic_not_isConfined E.hroles
    (ModuleOwnership.oldPublic_reachMem hcl (hdir y hym) hrm)

theorem hB_outAt_same {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {B_out B_outAt : EffectSpec} {h_a : Heap}
    (hBmem : B_out ∈ sp.pe.bounds)
    (hBmap : mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt)
    (htot_a : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_a) :
    B_outAt.Same (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_a := by
  have hps' : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp E.ci.node) B_j with
      | none => false
      | some B_jAt => specPreservesSame E.totalSpec B_jAt (fun x => (E.conf.at E.ci.node).publicSlots.contains x)) = true := by
    change sp.pe.bounds.all _ = true
    have h := E.hpres_same; rw [hsp] at h; exact h
  have h1 := List.all_eq_true.mp hps' B_out hBmem
  rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
  · exact effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap hnh hBmap) (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ htot_a.1
  · rw [hBmap] at hmp
    exact specPreservesSame_sound E.s.ok E.hρ E.hpub_mod hmp (effectSpec_same_refl _ _ _ E.s.h) htot_a

theorem hnonScopedLinks : HeapLinks.Holds E.nonScopedLinks E.ρ E.s.h := by
  intro lk hlk
  obtain ⟨hlk_m, hcond⟩ := List.mem_filter.mp hlk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
  have h1 := E.hkS.2.2.1 lk hlk_m
  have hcell : ScopedCallbacks.maskScoped (E.g.scopedSlots.at E.ci.node) E.ρ lk.cell = E.ρ lk.cell :=
    ScopedCallbacks.maskScoped_not_mem hcond.1
  have hval_lk : ScopedCallbacks.maskScoped (E.g.scopedSlots.at E.ci.node) E.ρ lk.value = E.ρ lk.value :=
    ScopedCallbacks.maskScoped_not_mem hcond.2
  cases hal : lk.alias with
  | true =>
    simp only [hal, ↓reduceIte] at h1 ⊢
    rwa [hcell, hval_lk] at h1
  | false =>
    cases hopt_lk : lk.optional with
    | true =>
      simp only [hal, Bool.false_eq_true, ↓reduceIte, hopt_lk] at h1 ⊢
      rwa [hcell, hval_lk] at h1
    | false =>
      simp only [hal, Bool.false_eq_true, ↓reduceIte, hopt_lk] at h1 ⊢
      rwa [hcell, hval_lk] at h1

theorem hkeep_reach_of_tot {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {B_out B_outAt : EffectSpec} {h_a : Heap}
    (hBmem : B_out ∈ sp.pe.bounds)
    (hBmap : mapEffectSpec (selfNodeSlot sp E.ci.node) B_out = some B_outAt)
    (htot_a : E.totalSpec.Holds (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h h_a) :
    ∀ x acc, (.reach x acc, .keep) ∈ B_outAt.entries →
      ∀ lf, CallEffects.reachMem acc E.ρ E.s.h x lf = true → h_a[lf]? = E.s.h[lf]? := by
  intro x acc hrmem lf hlf
  have hps' : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp E.ci.node) B_j with
      | none => false
      | some B_jAt => specPreservesSame E.totalSpec B_jAt (fun y => (E.conf.at E.ci.node).publicSlots.contains y)) = true := by
    change sp.pe.bounds.all _ = true
    have h := E.hpres_same; rw [hsp] at h; exact h
  have h1 := List.all_eq_true.mp hps' B_out hBmem
  rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
  · have hnh' := List.all_eq_true.mp (mapEffectSpec_readsNoHeap hnh hBmap) (.reach x acc, .keep) hrmem
    simp [regionReadsNoHeap] at hnh'
  · rw [hBmap] at hmp
    simp only [specPreservesSame, Bool.and_eq_true, List.all_eq_true] at hmp
    have hwf_acc : CallEffects.AccPath.prefixClosed acc = true := by
      have := List.all_eq_true.mp hmp.1 (.reach x acc, .keep) hrmem
      simpa [EffectRegion.wf] using this
    have hskr : specKeepsReach E.totalSpec x acc (fun y => (E.conf.at E.ci.node).publicSlots.contains y) = true := by
      have := hmp.2 (.reach x acc, .keep) hrmem
      simpa [regionReadsNoHeap] using this
    have hlt_lf : lf < E.s.h.length := reachMem_lt_length E.s.ok E.hρ hwf_acc hlf
    obtain ⟨u, hu⟩ : ∃ u, E.s.h[lf]? = some u := ⟨E.s.h[lf], List.getElem?_eq_getElem hlt_lf⟩
    have hbnd := specKeepsReach_sound (modLoc := CallEffects.WorldPreds.ofWorld E.s.W) E.s.ok E.hρ hwf_acc
      (fun y l' hp hr => E.hpub_mod y acc l' (by simpa using hp) hr) hskr hlf
    obtain ⟨u', hu', hch⟩ := htot_a.2 lf u hu
    rw [hbnd] at hch
    simp only [Change.Holds] at hch
    rw [hu', hch, hu]

/-- Extract the `freshAnchAll` check for a specific `(ik, k)` when any instantiation has fresh owned slots. -/
theorem hfreshAnch_at {k : Nat} {ik : PolyCalls.CallInstKind}
    (hany : (E.ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true)
    (hik : E.ci.insts[k]? = some ik)
    (hcbs_ne : (E.calleePe.callbacks.filter (·.effectVar == k)).isEmpty = false) :
    (E.calleePe.callbacks.filter (·.effectVar == k)).all
        (fun cb => PolyCalls.isInertCbParam E.G (E.paramTys.getD cb.param [])) = true ∧
    (match ik with
      | .empty => true
      | .closed _ cbSlot _ => cbSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbSlot
      | .joinInline _ _ cbSlot _ _ => cbSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbSlot
      | .forwardVar _ cbLinkParam _ => cbLinkParam < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbLinkParam) = true := by
  have hfa : (E.ci.insts.zipIdx.all fun x =>
      (E.calleePe.callbacks.filter (·.effectVar == x.2)).isEmpty ||
      ((E.calleePe.callbacks.filter (·.effectVar == x.2)).all
          (fun cb => PolyCalls.isInertCbParam E.G (E.paramTys.getD cb.param [])) &&
        match x.1 with
        | .empty => true
        | .closed _ cbSlot _ => cbSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbSlot
        | .joinInline _ _ cbSlot _ _ => cbSlot < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbSlot
        | .forwardVar _ cbLinkParam _ => cbLinkParam < E.c.context.length && !(E.conf.at E.ci.node).holders.contains cbLinkParam)) = true := by
    rcases Bool.or_eq_true_iff.mp E.hfreshAnchAll with hno | hyes
    · rw [Bool.not_eq_true'] at hno
      obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
      have hbad := List.any_eq_false.mp hno x hx
      cases x <;> simp at hxp <;> simp [hxp] at hbad
    · exact hyes
  have hk_lt : k < E.ci.insts.length := (List.getElem?_eq_some_iff.mp hik).1
  have hmem_z : (ik, k) ∈ E.ci.insts.zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hk_lt], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp hik).2]⟩
  have h1 := List.all_eq_true.mp hfa (ik, k) hmem_z
  rcases Bool.or_eq_true_iff.mp h1 with hemp | hok
  · rw [hcbs_ne] at hemp; cases hemp
  · cases ik <;> exact Bool.and_eq_true _ _ |>.mp hok

theorem htot_wf : E.totalSpec.wf = true := by
  simpa [totalSpec, ← E.hres_eq] using E.hres_wf

theorem slot_noPrivRef {P : Nat → Prop} {sl : Nat}
    (hsl : sl < E.c.context.length)
    (hnh : (E.conf.at E.ci.node).holders.contains sl = false)
    (hPsub : ∀ l, P l → E.Priv l ∨ E.s.h.length ≤ l) :
    CallEffects.NoPrivRef P (E.ρ sl) := by
  have hnh' : sl ∉ (E.conf.at E.ci.node).holders := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hnh; cases hnh
  exact noPrivRef_mono hPsub
    (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv (E.hval_lt sl hsl)).mpr (E.hcf_hl sl hsl hnh'))
      (refsOk_noPrivRef_ge E.s.ok (E.hρ sl) (fun _ h => h)))

theorem checkOwnEmbed_sp {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {spec ownOuter : EffectSpec}
    (hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node = some ownOuter)
    (hcoe : checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) spec ownOuter = true) :
    (∀ loc, loc < E.ε.heap.length →
      (spec.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc).le
        (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap loc) = true) ∧
    (∀ loc, E.ε.heap.length ≤ loc → loc < E.s.h.length → ¬ (E.hspSt hsp).owned loc →
      (sp.pe.own.hasModState = false ∨ isConfined E.s.W loc = false) →
      spec.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc = .keep) ∧
    (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false → spec.dflt = .keep ∧ spec.hasModState = false) := by
  let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
  have hown_same_out : ownOuter.Same (CallEffects.WorldPreds.ofWorld E.W₀) E.ρ E.ε.heap E.s.h :=
    effectSpec_same_of_noHeap (PolyCalls.mapSelfOwn_readsNoHeap (hsp ▸ E.sctx).hownNh hown_out_map) (CallEffects.WorldPreds.ofWorld E.W₀) E.ρ E.hm₀
  have ⟨hd_oo_eq, hm_oo_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hown_out_map
  obtain ⟨hle, hkeep, hnomod⟩ := checkOwnEmbed_sound E.s.ok E.hρ E.hm₀ E.hroles E.hcf
    (fun loc hp => hst.privSub loc hp) E.hold
    (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
    hown_same_out (E.hwl ▸ hcoe) (by intro _ h; cases h)
    (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld E.W₀) E.ε.heap loc)
  exact ⟨hle, fun loc hge hlt hno hmo => hkeep loc hge hlt hno (hmo.elim (fun h => .inl (hm_oo_eq.trans h)) .inr),
    fun hd hm => hnomod (hd_oo_eq.trans hd) (hm_oo_eq.trans hm)⟩

theorem checkOwnEmbed_canon_sp {sp : PolyCalls.SelfPoly} (hsp : E.g.selfPoly = some sp)
    {spec ownOuter : EffectSpec}
    (hown_out_map : PolyCalls.mapSelfOwn sp E.ci.node = some ownOuter)
    (hcoe : (checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) spec ownOuter
        (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders) ||
       checkOwnEmbed E.c.context.length (E.conf.at E.ci.node) (sp.isBeforeCb E.ci.node) (PolyCalls.canonEffectSpec (sp.links.at E.ci.node) spec) ownOuter
        (maybeOwn := PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders)) = true) :
    (∀ loc, loc < E.ε.heap.length →
      (spec.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc).le
        (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld E.W₀) (Target.selfCallEnv sp.receiverless E.L E.d) E.ε.heap loc) = true) ∧
    (∀ loc, E.ε.heap.length ≤ loc → loc < E.s.h.length → ¬ (E.hspSt hsp).owned loc →
      (sp.pe.own.hasModState = false ∨ isConfined E.s.W loc = false) →
      spec.bnd (CallEffects.WorldPreds.ofWorld E.s.W) E.ρ E.s.h loc = .keep) ∧
    (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false → spec.dflt = .keep ∧ spec.hasModState = false) := by
  let hst : SelfPolyState (hsp ▸ E.sctx) E.ci.node E.ρ E.s.h E.Priv := E.hspSt hsp
  have hown_same_out : ownOuter.Same (CallEffects.WorldPreds.ofWorld E.W₀) E.ρ E.ε.heap E.s.h :=
    effectSpec_same_of_noHeap (PolyCalls.mapSelfOwn_readsNoHeap (hsp ▸ E.sctx).hownNh hown_out_map) (CallEffects.WorldPreds.ofWorld E.W₀) E.ρ E.hm₀
  have ⟨hd_oo_eq, hm_oo_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hown_out_map
  have hdirect_sp : ∀ mh, E.conf.modHolders = some mh → ∀ e, e < E.inputs.length → e ∉ mh →
      ModuleOwnership.DirectOldPublic E.W₀ E.ε.heap (envOf E.L E.d e) := fun mh hmh => by
    have hpe_mh : ModuleOwnership.PublicEntryHolds (some mh) E.inputs.length (envOf E.L E.d) E.W₀ E.ε.heap := by
      rw [← hmh]; exact E.hpubEntry sp hsp
    exact (ModuleOwnership.oldPublic_of_entryPublic E.hok₀ hpe_mh).2
  have hmaybe_snd := fun (R : EffectRegion) (ch : Change)
      (hmb : PolyCalls.isMaybeOwnedCovered sp E.ci.node E.inputs.length E.conf.modHolders R ch = true) =>
    PolyCalls.isMaybeOwnedCovered_sound (modLoc := CallEffects.WorldPreds.ofWorld E.s.W) (h₁ := E.s.h)
      hst.links hst.ownedGe hdirect_sp hmb
  obtain ⟨hle, hkeep, hnomod⟩ := checkOwnEmbed_canon_sound E.s.ok E.hρ E.hm₀ E.hroles E.hcf
    (fun loc hp => hst.privSub loc hp) E.hold hst.links
    (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
    hown_same_out (E.hwl ▸ hcoe) (by intro _ h; cases h)
    (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld E.W₀) E.ε.heap loc)
    (fun R ch hmb loc hlt0 hRm => by rw [← selfCallEnv_eq_ite sp.receiverless E.L E.d]; exact (hmaybe_snd R ch hmb).1 loc hlt0 hRm)
    (fun R ch hmb loc hge _ hno => (hmaybe_snd R ch hmb).2 loc hge hno)
  exact ⟨hle, fun loc hge hlt hno hmo => hkeep loc hge hlt hno (hmo.elim (fun h => .inl (hm_oo_eq.trans h)) .inr),
    fun hd hm => hnomod (hd_oo_eq.trans hd) (hm_oo_eq.trans hm)⟩

end CallInstEnv

end CallInstCtx

end Verification.TolerantFrames
