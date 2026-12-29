module

public import Verification.Verifier.Programs.TolerantFramesPoly.Helpers

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 4a: Shared helper lemmas for `checkCallInst_sound` and `SelfPolySteps` -/

section CallInstHelpers
variable {ι : Type} [DecidableEq ι]

theorem foldl_combineSpecs_ge_init (init : EffectSpec) (xs : List EffectSpec)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (loc : Nat) :
    (init.bnd modLoc ρ h loc).le ((xs.foldl combineSpecs init).bnd modLoc ρ h loc) = true := by
  induction xs generalizing init with
  | nil => exact Change.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact change_le_trans_poly (combineSpecs_bnd_ge_left init x modLoc ρ h loc) (ih (combineSpecs init x))

theorem foldl_combineSpecs_ge_mem (init : EffectSpec) (xs : List EffectSpec)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (loc : Nat) {sp : EffectSpec} (hmem : sp ∈ xs) :
    (sp.bnd modLoc ρ h loc).le ((xs.foldl combineSpecs init).bnd modLoc ρ h loc) = true := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact change_le_trans_poly (combineSpecs_bnd_ge_right init sp modLoc ρ h loc)
        (foldl_combineSpecs_ge_init (combineSpecs init sp) rest modLoc ρ h loc)
    · exact ih (combineSpecs init x) hmem'

/-- `SafePostExcV` step runner: if `Steps k h t h' v` with `k < n` and `isVal v = true`,
extract the normal postcondition `Q` from `SafePostExcV`. -/
theorem safePostExcV_run_post {Ξ T : Fam} {Q : WPost} {R : WExcV} :
    ∀ {n : Nat} {W : WorldT n} {h h' : Heap} {t v : Tm} {k : Nat},
      SafePostExcV Ξ T Q R n W h t →
      Steps k h t h' v → k < n → isVal v = true →
      ∃ (m : Nat) (U : WorldT m), Q m U h' v := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ hk _; omega
  | succ n' ih =>
    intro W h h' t v k hsafe hsteps hk hv
    obtain ⟨_, hs⟩ := hsafe
    cases hsteps with
    | refl =>
      rcases hs with (⟨_, _, hQ⟩ | ⟨e, hra, _, _, _⟩) | ⟨_, _, _, _, _, st, _, _⟩
      · exact ⟨n' + 1, W, hQ⟩
      · exact absurd hv (by rw [raises_not_val hra]; decide)
      · exact absurd st (value_no_step hv)
    | next st hrest =>
      rcases hs with (⟨hvt, _, _⟩ | ⟨e, hra, _, _, _⟩) | ⟨U, h₁, t₁, _, _, st', _, hs'⟩
      · exact absurd st (value_no_step hvt)
      · exact absurd st (raises_no_step hra)
      · obtain ⟨rfl, rfl⟩ := Step_det st st'
        exact ih hs' hrest (by omega) hv

/-- World-preserving version of `safePostExcV_run_post`: extracts the final
world `U` at budget `n - k` along with `WExt`, `WorldAdm`, `HeapOk`, `T`, and `Q`. -/
private theorem safePostExcV_run_post_world_aux {Ξ T : Fam} {Q : WPost} {R : WExcV} :
    ∀ {n m : Nat} {W : WorldT n} {h h' : Heap} {t v : Tm} {k : Nat},
      WorldAdm W → HeapOk n W h →
      SafePostExcV Ξ T Q R n W h t →
      Steps k h t h' v → k < n → isVal v = true → (hm : m = n - k) →
      ∃ (U : WorldT m), WExt (trunc m (by omega) W) U ∧
        WorldAdm U ∧ HeapOk m U h' ∧ T m U v ∧ Q m U h' v := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hk _ _; omega
  | succ n' ih =>
    intro m W h h' t v k hadm hok hsafe hsteps hk hv hm
    obtain ⟨_, hs⟩ := hsafe
    cases hsteps with
    | refl =>
      subst hm
      rcases hs with (⟨_, hT, hQ⟩ | ⟨e, hra, _, _, _⟩) | ⟨_, _, _, _, _, st, _, _⟩
      · exact ⟨W, by simp [trunc_id]; exact WExt_refl W, hadm, hok, hT, hQ⟩
      · exact absurd hv (by rw [raises_not_val hra]; decide)
      · exact absurd st (value_no_step hv)
    | next st hrest =>
      rcases hs with (⟨hvt, _, _⟩ | ⟨e, hra, _, _, _⟩) | ⟨U₁, h₁, t₁, hW₁, hU₁, st', hok₁, hs'⟩
      · exact absurd st (value_no_step hvt)
      · exact absurd st (raises_no_step hra)
      · obtain ⟨rfl, rfl⟩ := Step_det st st'
        obtain ⟨U, hUext, hUadm, hUok, hT, hQ⟩ := ih (m := m) hU₁ hok₁ hs' hrest (by omega) hv (by omega)
        have h1 := WExt_trunc (by omega : m ≤ n') hW₁
        rw [trunc_trunc] at h1
        exact ⟨U, WExt_trans h1 hUext, hUadm, hUok, hT, hQ⟩

theorem safePostExcV_run_post_world {Ξ T : Fam} {Q : WPost} {R : WExcV}
    {n : Nat} {W : WorldT n} {h h' : Heap} {t v : Tm} {k : Nat}
    (hadm : WorldAdm W) (hok : HeapOk n W h)
    (hsafe : SafePostExcV Ξ T Q R n W h t)
    (hsteps : Steps k h t h' v) (hk : k < n) (hv : isVal v = true) :
    ∃ (U : WorldT (n - k)), WExt (trunc (n - k) (Nat.sub_le n k) W) U ∧
      WorldAdm U ∧ HeapOk (n - k) U h' ∧ T (n - k) U v ∧ Q (n - k) U h' v :=
  safePostExcV_run_post_world_aux hadm hok hsafe hsteps hk hv rfl

theorem safePostExc_and_steps {Ξ T : Fam} {Q : Post} {R : Heap → Prop} :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm},
      SafePostExc Ξ T Q R n W h t →
      SafePostExc Ξ T (fun h' v => Q h' v ∧ ∃ k, k < n ∧ Steps k h t h' v) R n W h t
  | 0, _, _, _, hs => hs
  | n + 1, W, h, t, ⟨href, hs⟩ => ⟨href, by
      rcases hs with (⟨hv, hT, hq⟩ | hth) | ⟨U, h', t', hW, hU, hstep, hok', hs'⟩
      · exact .inl (.inl ⟨hv, hT, hq, 0, Nat.zero_lt_succ n, .refl⟩)
      · exact .inl (.inr hth)
      · exact .inr ⟨U, h', t', hW, hU, hstep, hok',
          SafePostExc.weaken (fun h'' v ⟨hq, k, hk, hst⟩ => ⟨hq, k + 1, Nat.succ_lt_succ hk, .next hstep hst⟩)
            (fun _ hr => hr) (safePostExc_and_steps hs')⟩⟩

/-- Whenever `isScopedMake G c node = true` and `stepEffect = none`, `checkScopedExpr`
can only return `some true` (never `some false`). -/
theorem checkScopedExpr_of_isScopedMake {G : NormalGraph ι} {g : PolyCalls.Goal}
    {l : Nat} {c : PointClaim ι} {node : Node} {deriv : Option (ProgramCertificates.Evidence ι)}
    (hmk : PolyCalls.isScopedMake G c node = true) {r : Bool}
    (h : ScopedCallbacks.checkScopedExpr G g l c node deriv none = some r) : r = true := by
  unfold ScopedCallbacks.checkScopedExpr at h
  dsimp only at h
  cases hx : node.expression <;> simp [PolyCalls.isScopedMake, hx] at hmk
  rw [hx] at h
  cases htm : ScopedCallbacks.tmMentionsAny (g.scopedSlots.at l) 0 (.makeAt _ _ _) with
  | false =>
    rw [htm] at h; simp only [Bool.not_false, ↓reduceIte, Option.isSome_none, Bool.false_or] at h
    cases h1 : (g.scopedMkNodes.find? (·.1 == l)).isSome <;> rw [h1] at h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · cases h2 : (none.isNone && PolyCalls.isScopedMake G c node) <;> rw [h2] at h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · cases h
      · cases h; rfl
  | true =>
    rw [htm] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rename_i cc _ _
    cases cc <;> try cases h
    rename_i kd rst _
    cases kd <;> try cases h
    cases rst <;> try cases h
    cases h2 : ((g.scopedMkNodes.find? (·.1 == l)).isSome && none.isNone && PolyCalls.isScopedMake G c node) <;>
      rw [h2] at h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · cases h
    · cases h; rfl

/-- Bundle of enclosing `SelfPoly` assumptions active during a polymorphic HOF run. -/
structure SelfPolyCtx {k₀ : Nat} (G : NormalGraph ι) (W₀ : WorldT k₀) (h₀ : Heap)
    (inputs : List (Ty ι)) (L : List Tm) (d : Tm) (sp : PolyCalls.SelfPoly) where
  hownNh : PolyCalls.specReadsNoHeap sp.pe.own = true
  cbSigs : Nat → Fam × ArgFam × Fam
  hcbSigs : ∀ p ∈ sp.cbEntrySlots,
    cbSigOf G (meaning G) (inputs.getD p.2 []) (cbSigs p.2).1 (cbSigs p.2).2.1 (cbSigs p.2).2.2
  I_outer : Nat → Val → List Val → Heap → Heap → Prop
  hanch : ∀ p ∈ sp.cbEntrySlots, CallEffects.Anchored (I_outer p.1) (envOf L d p.2)
  hbound : ∀ idx B, sp.pe.bounds[idx]? = some B →
    ∀ r_c args_c h₁ h₂,
      CallEffects.Interleaved sp.pe.own I_outer sp.pe.bounds.length (CallEffects.WorldPreds.ofWorld W₀)
        (Target.selfCallEnv sp.receiverless L d) h₀ h₁
        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
      B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₁ →
      I_outer idx r_c args_c h₁ h₂ →
      B.Holds (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₁ h₂
  hcbOk : ∀ p ∈ sp.cbEntrySlots,
    let cb := envOf L d p.2
    cb ≠ .undef → cb ≠ .nul →
    ∀ (m : Nat) (hm : m < k₀) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W₀) V →
      WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
        CallEffects.Interleaved sp.pe.own I_outer sp.pe.bounds.length (CallEffects.WorldPreds.ofWorld W₀)
          (Target.selfCallEnv sp.receiverless L d) h₀ h₁
          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
        (∀ B, sp.pe.bounds[p.1]? = some B →
          B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₁) →
        ∀ r_c, isVal r_c = true → (cbSigs p.2).1 m V r_c → RefsOk V r_c →
        ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V a) →
          (cbSigs p.2).2.1 m V args_c →
          sp.cbPreHolds p (Target.selfCallEnv sp.receiverless L d) r_c args_c h₁ →
          ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
            SafePostExcV (excOf G) (cbSigs p.2).2.2
              (fun _ _ h₂ _ => I_outer p.1 r_c args_c h₁ h₂)
              (fun _ _ _ _ => True) m V h₁ res_c

/-- Bundle of enclosing `SelfPoly` runtime state at a visited CFG node `l`. -/
structure SelfPolyState {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀} {h₀ : Heap}
    {inputs : List (Ty ι)} {L : List Tm} {d : Tm} {sp : PolyCalls.SelfPoly}
    (ctx : SelfPolyCtx G W₀ h₀ inputs L d sp) (l : Nat) (ρ : Env) (h : Heap)
    (Priv : Nat → Prop) : Type where
  owned : Nat → Prop
  links : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned
  ownedGe : ∀ loc, owned loc → h₀.length ≤ loc
  ownedLt : ∀ loc, owned loc → loc < h.length
  privSub : ∀ loc, Priv loc → owned loc
  beforeCb : sp.isBeforeCb l = true → sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
    ∀ loc, h₀.length ≤ loc → loc < h.length → owned loc
  interleaved : CallEffects.InterleavedAt sp.pe.own ctx.I_outer sp.pe.bounds.length
    (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀
    (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned h
  boundsSame : ∀ B ∈ sp.pe.bounds,
    B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h

/-- Extract the elementwise correspondence from `xs.zipIdx.mapM f = some ys`. -/
theorem list_zipIdx_mapM_getElem? {α β : Type} {f : α × Nat → Option β}
    {xs : List α} {ys : List β} (h : xs.zipIdx.mapM f = some ys) :
    ys.length = xs.length ∧
    ∀ k x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f (x, k) = some y := by
  have hgen : ∀ (n : Nat) (xs : List α) (ys : List β),
      (xs.zipIdx n).mapM f = some ys →
      ys.length = xs.length ∧
      ∀ k x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f (x, n + k) = some y := by
    intro n xs
    induction xs generalizing n with
    | nil =>
      intro ys hy
      simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, fun k _ hk => by simp at hk⟩
    | cons a rest ih =>
      intro ys hy
      simp only [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hy
      obtain ⟨b, hb, rest', hrest', rfl⟩ := hy
      obtain ⟨hlen, hall⟩ := ih (n + 1) rest' hrest'
      refine ⟨by simp [hlen], fun k x hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨b, rfl, by simpa using hb⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk ⊢
        obtain ⟨y, hy', hfy⟩ := hall k' x hk
        exact ⟨y, hy', by rwa [show n + (k' + 1) = n + 1 + k' by omega]⟩
  simpa using hgen 0 xs ys h

/-- Helper: `h₂` preserves `B_j.Same` for all `B_j ∈ sp.pe.bounds` given `specPreservesSame totalSpec B_jAt`
and `totalSpec.Holds modLoc ρ s.h h₂` where `modLoc` agrees with `isConfined W₀` below `h₀.length`. -/
theorem boundsSame_of_totalSpec_mod {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {l : Nat}
    {totalSpec : EffectSpec} {modLoc : CallEffects.WorldPreds} {h₀ : Heap} {s : IndexedHeap} {h₂ : Heap} {ρ : Env}
    {owned : Nat → Prop}
    {isKeptPub : Nat → List CallEffects.AccPath → Bool}
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hsame01 : ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hpres : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at l).publicSlots.contains x) isKeptPub) = true)
    (hmodEq : ∀ loc, loc < h₀.length → modLoc.modLoc loc = isConfined W₀ loc ∧ modLoc.fieldLoc loc = isFieldLoc W₀ loc)
    (hstep : totalSpec.Holds modLoc ρ s.h h₂)
    (hkept_mod : ∀ y acc loc, isKeptPub y acc = true →
      reachMem acc ρ s.h y loc = true → modLoc.modLoc loc = false := by intro _ _ _ h; cases h) :
    ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₂ := by
  intro B hB
  have h1 := List.all_eq_true.mp hpres B hB
  rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
  · exact effectSpec_same_of_noHeap hnh (CallEffects.WorldPreds.ofWorld W₀) _ (Nat.le_trans (hsame01 B hB).1 hstep.1)
  · cases hm : mapEffectSpec (selfNodeSlot sp l) B with
    | none => rw [hm] at hmp; cases hmp
    | some B_at =>
      rw [hm] at hmp
      have hsame01_at : B_at.Same modLoc ρ h₀ s.h := by
        refine ⟨(hsame01 B hB).1, fun loc hlt => ?_⟩
        rw [mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
            mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
            effectSpec_bnd_modLoc_congr (hmodEq loc hlt),
            effectSpec_bnd_modLoc_congr (hmodEq loc hlt)]
        exact (hsame01 B hB).2 loc hlt
      have hpub_mod : ∀ y acc loc, (conf.at l).publicSlots.contains y = true →
          reachMem acc ρ s.h y loc = true → modLoc.modLoc loc = false := by
        intro y acc loc hpy hrm
        have hym : y ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpy
        have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hym; cases hym
        obtain ⟨hcl, hdir⟩ := hold.1 hne
        have hop := ModuleOwnership.oldPublic_reachMem hcl (hdir y hym) hrm
        have hnc := ModuleOwnership.oldPublic_not_isConfined hroles hop
        rw [isConfined_of_roles_eq hroles hop.1] at hnc
        rw [(hmodEq loc hop.1).1]; exact hnc
      have hsame02_at := specPreservesSame_sound s.ok hρ hpub_mod hmp hsame01_at hstep hkept_mod
      refine ⟨hsame02_at.1, fun loc hlt => ?_⟩
      have h2 := hsame02_at.2 loc hlt
      rw [mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
          mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
          effectSpec_bnd_modLoc_congr (hmodEq loc hlt),
          effectSpec_bnd_modLoc_congr (hmodEq loc hlt)] at h2
      exact h2

/-- Helper: `h₂` preserves `B_j.Same` for all `B_j ∈ sp.pe.bounds` given `specPreservesSame totalSpec B_jAt`
and `totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₂`. -/
theorem boundsSame_of_totalSpec {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {l : Nat}
    {totalSpec : EffectSpec} {h₀ : Heap} {s : IndexedHeap} {h₂ : Heap} {ρ : Env}
    {owned : Nat → Prop}
    {isKeptPub : Nat → List CallEffects.AccPath → Bool}
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hsame01 : ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hpres : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at l).publicSlots.contains x) isKeptPub) = true)
    (hstep : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₂)
    (hkept_mod : ∀ y acc loc, isKeptPub y acc = true →
      reachMem acc ρ s.h y loc = true → isConfined s.W loc = false := by intro _ _ _ h; cases h) :
    ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₂ :=
  boundsSame_of_totalSpec_mod hρ hroles hln hold hsame01 hpres
    (fun _ hlt => ⟨isConfined_of_roles_eq hroles hlt, isFieldLoc_of_roles_eq hroles hlt⟩) hstep hkept_mod

theorem maxChanges_le_of_all {cs : List Change} {b : Change}
    (h : ∀ x ∈ cs, x.le b = true) : (maxChanges cs).le b = true := by
  induction cs with
  | nil => cases b <;> rfl
  | cons a rest ih =>
    have ha : a.le b = true := h a (List.mem_cons_self)
    have hr : (maxChanges rest).le b = true := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (Change.max a (maxChanges rest)).le b = true
    unfold Change.max
    split
    · exact hr
    · exact ha

/-- Soundness of `specOnlyPublicOrPriv`: when every non-`.keep` entry of `sp`
is either `Priv_conf`-owned or rooted at a `publicSlots` slot, and the widened
spec `widenPublicNonKeep (conf.at l) sp` embeds into `ownOuter` (with `hPcov`
for `PrivE`), every location `m` outside `PrivE ∨ owned_a` has
`sp.bnd modLoc ρ h_a m = .keep`. -/
theorem specOnlyPublicOrPriv_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {s : IndexedHeap} {conf : LocalConfinement.Table} {l : Nat} {ρ : Env}
    {sp : EffectSpec} {outerBnd : Nat → Change} {Priv_conf owned_a PrivE : Nat → Prop}
    {entryPub : Nat → Bool}
    (hof : OwnedFields ρ (conf.at l).owned Priv_conf)
    (hoa : OwnedArrays s.h ρ (conf.at l).ownedArr Priv_conf)
    (hpriv_sub : ∀ m, Priv_conf m → owned_a m)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (honly : PolyCalls.specOnlyPublicOrPriv (conf.at l) sp entryPub = true)
    (hle : ∀ m, m < h₀.length → ((PolyCalls.widenPublicNonKeep (conf.at l) sp).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m).le (outerBnd m) = true)
    (hPcov : ∀ m, m < h₀.length → ¬ PrivE m → isConfined W₀ m = false → (outerBnd m).le .scalar = true)
    {modLoc : CallEffects.WorldPreds} {h_a : Heap}
    (hnh : PolyCalls.specReadsNoHeap sp = true ∨ h_a = s.h)
    {m : Nat} (hnpE : ¬ PrivE m) (hnoa : ¬ owned_a m)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h) :
    sp.bnd modLoc ρ h_a m = .keep := by
  simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at honly
  obtain ⟨hdflt, hall⟩ := honly
  have hall_k : ∀ c ∈ sp.cov modLoc ρ h_a m, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with (rfl | hp) | hpub
    · rfl
    · have hRm_s : R.mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = true := by
        cases R with
        | modState | fields => simp [PolyCalls.isPrivOwnedRegion] at hp
        | reach _ _ => simp [PolyCalls.isPrivOwnedRegion] at hp
        | base r =>
          rcases hnh with hnh_s | rfl
          · have hnh_R : regionReadsNoHeap (.base r) = true :=
              List.all_eq_true.mp hnh_s (.base r, c') hmem
            rw [← regionMem_of_noHeap hnh_R (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a m]; exact hRm
          · exact hRm
      exact absurd (hpriv_sub m (PolyCalls.privOwnedRegion_mem_priv hof hoa hp hRm_s)) hnoa
    · cases hrt : PolyCalls.effectRegionRoot R with
      | none => rw [hrt] at hpub; cases hpub
      | some x =>
        rw [hrt] at hpub
        have hRm_s : R.mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m = true := by
          cases R with
          | modState | fields => cases hrt
          | base r =>
            rcases hnh with hnh_s | rfl
            · have hnh_R : regionReadsNoHeap (.base r) = true :=
                List.all_eq_true.mp hnh_s (.base r, c') hmem
              rw [← regionMem_of_noHeap hnh_R (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a m]; exact hRm
            · exact hRm
          | reach y acc =>
            rcases hnh with hnh_s | rfl
            · have hnh_R : regionReadsNoHeap (.reach y acc) = true :=
                List.all_eq_true.mp hnh_s (.reach y acc, c') hmem
              simp [regionReadsNoHeap] at hnh_R
            · exact hRm
        have hop : ModuleOwnership.OldPublic W₀ h₀ m := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hpub
          rcases hpub with hpub_slot | ⟨hRnh, hep⟩
          · have hx_mem : x ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpub_slot
            have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
            obtain ⟨hocl, hox⟩ := hold.1 hne
            cases R with
            | base r => exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm_s
            | reach y acc =>
              simp only [PolyCalls.effectRegionRoot, Option.some.injEq] at hrt; subst hrt
              exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm_s
            | modState | fields => cases hrt
          · exact PolyCalls.directOldPublic_noHeap_mem hRnh hrt (hentryPub x hep) hRm_s
        have hlt0 : m < h₀.length := hop.1
        have hnc0 : isConfined W₀ m = false := by
          have := ModuleOwnership.oldPublic_not_isConfined hroles hop
          rwa [isConfined_of_roles_eq hroles hlt0] at this
        have hko := hPcov m hlt0 hnpE hnc0
        have hle_m := change_le_trans_poly (hle m hlt0) hko
        by_cases hc'k : c' = .keep
        · exact hc'k
        · have hnot_priv : PolyCalls.isPrivOwnedRegion (conf.at l).owned (conf.at l).ownedArr R = false := by
            cases hp : PolyCalls.isPrivOwnedRegion (conf.at l).owned (conf.at l).ownedArr R with
            | false => rfl
            | true => exact absurd (hpriv_sub m (PolyCalls.privOwnedRegion_mem_priv hof hoa hp hRm_s)) hnoa
          have hmem_w : (R, Change.any) ∈ (PolyCalls.widenPublicNonKeep (conf.at l) sp).entries := by
            simp only [PolyCalls.widenPublicNonKeep, List.mem_map]
            refine ⟨(R, c'), hmem, ?_⟩
            have hne_k : (c' == .keep) = false := beq_false_of_ne hc'k
            simp [hne_k, hnot_priv]
          have hc_in : Change.any ∈ (PolyCalls.widenPublicNonKeep (conf.at l) sp).cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m :=
            List.mem_map.mpr ⟨(R, .any), List.mem_filter.mpr ⟨hmem_w, hRm_s⟩, rfl⟩
          cases hcv : (PolyCalls.widenPublicNonKeep (conf.at l) sp).cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h m with
          | nil => rw [hcv] at hc_in; cases hc_in
          | cons d ds =>
            have hle_c : Change.any.le (CallEffects.maxChanges (d :: ds)) = true :=
              le_maxChanges_of_mem_poly (by rwa [← hcv])
            have hbad := change_le_trans_poly hle_c (by simpa [EffectSpec.bnd, hcv] using hle_m)
            cases hbad
  unfold EffectSpec.bnd
  cases hcs : sp.cov modLoc ρ h_a m with
  | nil => exact hdflt
  | cons d ds => exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcs]; exact hx))

/-- If every entry of a well-formed `EffectSpec` is `.keep` on a heap-independent or
`reach` region, then any step satisfying `B.Holds` preserves `B.Same`. -/
theorem stripPrivKeep_bnd_of_not_priv {nc : LocalConfinement.NodeConf} {B : EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h_s h_x : Heap} {Priv : Nat → Prop} {loc : Nat}
    (hof : Confinement.OwnedFields ρ nc.owned Priv)
    (hoa : Confinement.OwnedArrays h_s ρ nc.ownedArr Priv)
    (hnp : ¬ Priv loc) :
    (PolyCalls.stripPrivKeep nc B).bnd modLoc ρ h_x loc = B.bnd modLoc ρ h_x loc := by
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov, PolyCalls.stripPrivKeep]; congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro ⟨R, ch⟩ _
  cases hrm : R.mem modLoc ρ h_x loc with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true']
    cases hnh : PolyCalls.regionReadsNoHeap R with
    | false => simp
    | true =>
      cases hpr : PolyCalls.isPrivOwnedRegion nc.owned nc.ownedArr R with
      | false => simp
      | true =>
        have hrm_s : R.mem modLoc ρ h_s loc = true := by
          rw [← regionMem_of_noHeap hnh modLoc ρ h_s h_x loc]; exact hrm
        exact absurd (PolyCalls.privOwnedRegion_mem_priv hof hoa hpr hrm_s) hnp

theorem same_of_holds_allKeep {n : Nat} {W : WorldT n} {B : EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₁ h₂ : Heap} {P : Nat → Prop}
    (hok₁ : HeapOk n W h₁) (hρ₁ : RootsOk W ρ)
    (hwf : B.wf = true)
    (hall : B.entries.all (fun (R, c) =>
      c == .keep && (regionReadsNoHeap R || match R with | .reach _ _ => true | _ => false)) = true)
    (hP : ∀ x acc c, (.reach x acc, c) ∈ B.entries → ∀ m, CallEffects.reachMem acc ρ h₁ x m = true → P m)
    (hlen : h₁.length ≤ h₂.length)
    (hholds : ∀ m v, P m → h₁[m]? = some v → ∃ v', h₂[m]? = some v' ∧ (B.bnd modLoc ρ h₁ m).Holds h₁.length v v') :
    B.Same modLoc ρ h₁ h₂ := by
  have hall' := List.all_eq_true.mp hall
  have hwf' := List.all_eq_true.mp hwf
  refine ⟨hlen, fun l _ => ?_⟩
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov]; congr 1
  apply List.filter_congr
  intro ⟨R, c⟩ hmem
  have h1 := hall' (R, c) hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1.2 with hnh | hrc
  · exact regionMem_of_noHeap hnh modLoc ρ h₁ h₂ l
  · cases R with
    | reach x acc =>
      have hwf_acc : CallEffects.AccPath.prefixClosed acc = true := by
        simpa [EffectRegion.wf] using hwf' (.reach x acc, c) hmem
      have hkeep : ∀ m, CallEffects.reachMem acc ρ h₁ x m = true → h₂[m]? = h₁[m]? := by
        intro m hm
        have hltm : m < h₁.length := CallEffects.reachMem_lt_length hok₁ hρ₁ hwf_acc hm
        obtain ⟨v, hv⟩ : ∃ v, h₁[m]? = some v := ⟨h₁[m], List.getElem?_eq_getElem hltm⟩
        have hmem_cov : c ∈ B.cov modLoc ρ h₁ m := by
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter]
          exact ⟨(.reach x acc, c), ⟨hmem, hm⟩, rfl⟩
        have hall_k : ∀ c' ∈ B.cov modLoc ρ h₁ m, c' = .keep := by
          intro c' hc'
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
          obtain ⟨⟨R', c''⟩, ⟨hmem', _⟩, rfl⟩ := hc'
          have h' := hall' (R', c'') hmem'
          simp only [Bool.and_eq_true, beq_iff_eq] at h'
          exact h'.1
        have hbnd : B.bnd modLoc ρ h₁ m = .keep := by
          unfold EffectSpec.bnd
          cases hcv : B.cov modLoc ρ h₁ m with
          | nil => rw [hcv] at hmem_cov; cases hmem_cov
          | cons hd tl =>
            exact maxChanges_eq_keep_of_all (fun y hy => hall_k y (by rw [hcv]; exact hy))
        obtain ⟨v', hv', hch⟩ := hholds m v (hP x acc c hmem m hm) hv
        rw [hbnd] at hch
        simp only [Change.Holds] at hch
        rw [hv', hv, hch]
      exact CallEffects.reachMem_stable hwf_acc hkeep l
    | _ => simp at hrc

/-- `checkForwardBound` soundness on bounds at ANY heap `h₁` (using `hof`/`hoa`
and `HeapLinks.Holds` at `h_s`, plus preservation of `B_outer`'s reach locations):
when `checkForwardBound ... B_outer B_inner links = true`, every location `m` with
`freshOwnedSlots.isEmpty = true ∨ ¬ Priv m` satisfies
`(B_outer.bnd modLoc₀ ρ h₁ m).le (B_inner.bnd modLoc₁ ρ h₁ m) = true`. -/
theorem checkForwardBound_bnd {G : NormalGraph ι} {cbParamTy : Ty ι} {cbSlot width : Nat}
    {nc : LocalConfinement.NodeConf} {freshOwnedSlots : List Nat}
    {B_outer B_inner : EffectSpec} {links : HeapLinks.Links} {h_s h₁ : Heap} {ρ : Env}
    {modLoc₀ modLoc₁ : CallEffects.WorldPreds} {Priv : Nat → Prop}
    (hchk : checkForwardBound G cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner links = true)
    (hof : OwnedFields ρ nc.owned Priv)
    (hoa : OwnedArrays h_s ρ nc.ownedArr Priv)
    (hlinks : HeapLinks.Holds links ρ h_s)
    (hkeep_reach : ∀ x acc, (.reach x acc, .keep) ∈ B_outer.entries →
      ∀ lf, CallEffects.reachMem acc ρ h_s x lf = true → h₁[lf]? = h_s[lf]?)
    {m : Nat} (hnp : freshOwnedSlots.isEmpty = true ∨ ¬ Priv m) :
    (B_outer.bnd modLoc₀ ρ h₁ m).le (B_inner.bnd modLoc₁ ρ h₁ m) = true := by
  simp only [checkForwardBound, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hchk
  obtain ⟨⟨_, ⟨hnoMod_out, hnoMod_in⟩⟩, hbndOk⟩ := hchk
  have hmod_R : ∀ (B : EffectSpec), B.entries.any (fun (R, _) => R == .modState || R == .fields) = false →
      ∀ (R : EffectRegion) (c : Change), (R, c) ∈ B.entries →
        R.mem modLoc₁ ρ h₁ m = R.mem modLoc₀ ρ h₁ m := by
    intro B hno R c hmem
    cases R with
    | modState =>
      have : B.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
        List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
      rw [this] at hno; cases hno
    | fields =>
      have : B.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
        List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
      rw [this] at hno; cases hno
    | base _ | reach _ _ => rfl
  rcases hbndOk with heq | hb1
  · subst heq
    have hcov : B_inner.cov modLoc₁ ρ h₁ m = B_inner.cov modLoc₀ ρ h₁ m := by
      simp only [EffectSpec.cov]; congr 1
      apply List.filter_congr; intro ⟨R, c⟩ hmem; exact hmod_R B_inner hnoMod_in R c hmem
    simp only [EffectSpec.bnd, hcov]; exact Change.le_refl _
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, Bool.not_eq_true'] at hb1
    obtain ⟨⟨⟨_, hd_in⟩, hall_out⟩, hall_in⟩ := hb1
    have h_all_out_k : ∀ p ∈ B_outer.entries, p.2 = .keep := hall_out
    have h_all_in_k : ∀ p ∈ B_inner.entries, p.2 = .keep := fun p hp => (hall_in p hp).1
    have hmax_keep : ∀ (a : Change) (xs : List Change), (∀ x ∈ a :: xs, x = .keep) → maxChanges (a :: xs) = .keep := by
      intro a xs; induction xs generalizing a with
      | nil => intro ha; change Change.max a .keep = .keep; rw [ha a (by simp)]; rfl
      | cons b ys ih =>
        intro ha
        have ha1 := ha a (by simp)
        have hys := ih b (fun x hx => ha x (by simp [hx]))
        change Change.max a (maxChanges (b :: ys)) = .keep
        rw [ha1, hys]; rfl
    have hsub_to_out : ∀ R', (R', .keep) ∈ B_outer.entries → R'.mem modLoc₀ ρ h₁ m = true →
        B_outer.bnd modLoc₀ ρ h₁ m = .keep := by
      intro R' hR'm hR'mem
      unfold EffectSpec.bnd
      have hkm : Change.keep ∈ B_outer.cov modLoc₀ ρ h₁ m :=
        List.mem_map.mpr ⟨(R', .keep), List.mem_filter.mpr ⟨hR'm, hR'mem⟩, rfl⟩
      cases hc : B_outer.cov modLoc₀ ρ h₁ m with
      | nil => rw [hc] at hkm; cases hkm
      | cons c cs =>
        exact hmax_keep c cs fun x hx => by
          rw [← hc] at hx
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
          obtain ⟨p, ⟨hpm, _⟩, rfl⟩ := hx; exact h_all_out_k p hpm
    cases hc : B_inner.cov modLoc₁ ρ h₁ m with
    | nil =>
      have hbin : B_inner.bnd modLoc₁ ρ h₁ m = .any := by
        simp only [EffectSpec.bnd, hc, hd_in]
      rw [hbin]
      cases B_outer.bnd modLoc₀ ρ h₁ m <;> rfl
    | cons c cs =>
      have hkin : B_inner.bnd modLoc₁ ρ h₁ m = .keep := by
        simp only [EffectSpec.bnd, hc]
        exact hmax_keep c cs fun x hx => by
          rw [← hc] at hx
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
          obtain ⟨p, ⟨hpm, _⟩, rfl⟩ := hx; exact h_all_in_k p hpm
      have hcm : c ∈ B_inner.cov modLoc₁ ρ h₁ m := by rw [hc]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hcm
      obtain ⟨⟨R, c'⟩, ⟨hRmem, hRm⟩, hc_eq⟩ := hcm
      subst hc_eq
      have hck := h_all_in_k (R, c') hRmem; subst hck
      have hOutKeep : B_outer.bnd modLoc₀ ρ h₁ m = .keep := by
        rcases (hall_in (R, .keep) hRmem).2 with (hR_in_out | ⟨⟨hne, hnh⟩, hR_priv⟩) | hsub_r
        · exact hsub_to_out R hR_in_out (by rw [← hmod_R B_outer hnoMod_out R .keep hR_in_out]; exact hRm)
        · rcases hnp with hemp | hnp'
          · rw [hemp] at hne; cases hne
          · have hRm_s : R.mem modLoc₁ ρ h_s m = true := by
              rw [← regionMem_of_noHeap hnh modLoc₁ ρ h_s h₁ m]; exact hRm
            exact absurd (PolyCalls.privOwnedRegion_mem_priv hof hoa hR_priv hRm_s) hnp'
        · cases R with
          | reach s_in acc_in =>
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hsub_r
            obtain ⟨⟨R_out, c_out⟩, hRout_mem, rfl, hsub_sr⟩ := hsub_r
            cases R_out with
            | reach s_out acc_out =>
              have hrm_out := PolyCalls.subReachFrom_sound hlinks (hkeep_reach s_out acc_out hRout_mem)
                4 s_out [] (by simp [CallEffects.reachVals]) (by simp [CallEffects.reachVals])
                hsub_sr m (by simpa [EffectRegion.mem] using hRm)
              exact hsub_to_out (.reach s_out acc_out) hRout_mem (by simpa [EffectRegion.mem] using hrm_out)
            | _ => simp at hsub_sr
          | _ => simp at hsub_r
      rw [hOutKeep, hkin]; rfl

/-- Helper: `B.Holds` transfers across `mapEffectSpec` when environments agree. -/
theorem mapEffectSpec_holds_iff {f : Nat → Option Nat} {sp sp' : EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ ρ' : Env} {h₁ h₂ : Heap}
    (hmap : mapEffectSpec f sp = some sp')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos) :
    sp'.Holds modLoc ρ' h₁ h₂ ↔ sp.Holds modLoc ρ h₁ h₂ := by
  constructor <;> intro ⟨hlen, hbody⟩ <;> refine ⟨hlen, fun l v hv => ?_⟩
  · obtain ⟨v', hv', hch⟩ := hbody l v hv
    rw [mapEffectSpec_bnd hmap henv] at hch
    exact ⟨v', hv', hch⟩
  · obtain ⟨v', hv', hch⟩ := hbody l v hv
    rw [← mapEffectSpec_bnd hmap henv] at hch
    exact ⟨v', hv', hch⟩

/-- Helper: `B.Same` transfers across `mapEffectSpec` when environments agree. -/
theorem mapEffectSpec_same_iff {f : Nat → Option Nat} {sp sp' : EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ ρ' : Env} {h₀ h₁ : Heap}
    (hmap : mapEffectSpec f sp = some sp')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos) :
    sp'.Same modLoc ρ' h₀ h₁ ↔ sp.Same modLoc ρ h₀ h₁ := by
  constructor <;> intro ⟨hlen, hbody⟩ <;> refine ⟨hlen, fun l hlt => ?_⟩
  · have h := hbody l hlt
    rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv] at h; exact h
  · rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv]; exact hbody l hlt

/-- Helper: `mapEffectSpec` preserves `dflt` and `hasModState` (both directions). -/
theorem mapEffectSpec_dflt_hasModState_iff {f : Nat → Option Nat} {own own' : EffectSpec}
    (hmap : mapEffectSpec f own = some own') :
    own'.dflt = own.dflt ∧ own'.hasModState = own.hasModState := by
  unfold mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  refine ⟨rfl, ?_⟩
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      ys.any (fun p => p.1 == .modState && p.2 != .keep) =
      xs.any (fun p => p.1 == .modState && p.2 != .keep) := by
    intro xs; induction xs with
    | nil => intro ys hys; cases hys; rfl
    | cons hd tl ih =>
      intro ys hys
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hys
      obtain ⟨_, ⟨R', hR', rfl⟩, rest, hrest, rfl⟩ := hys
      have hR_iff : (R' == EffectRegion.modState) = (hd.1 == EffectRegion.modState) := by
        cases h1 : hd.1 with
        | modState => rw [h1] at hR'; simp [mapEffectRegion] at hR'; subst hR'; rfl
        | fields => rw [h1] at hR'; simp [mapEffectRegion] at hR'; subst hR'; rfl
        | base r =>
          rw [h1] at hR'; simp only [mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨_, _, rfl⟩ := hR'; rfl
        | reach x acc =>
          rw [h1] at hR'; simp only [mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨_, _, rfl⟩ := hR'; rfl
      simp only [List.any_cons, hR_iff, ih rest hrest]
  exact hgen own.entries es hes

/-- Helper: `InterleavedAt` transfers `own` across an equivalent `EffectSpec` (`own'`). -/
theorem interleavedAt_mapOwn_gen {own own' : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ ρ' : Env} {h₀ h : Heap}
    {noLeak₁ noLeak₂ : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hd_eq : own'.dflt = own.dflt) (hm_eq : own'.hasModState = own.hasModState)
    (hbnd : ∀ modLoc' h' l, own'.bnd modLoc' ρ' h' l = own.bnd modLoc' ρ h' l)
    (hnl : ∀ P, noLeak₂ P → noLeak₁ P)
    (hint : CallEffects.InterleavedAt own I nVars modLoc ρ h₀ noLeak₁ owned h) :
    CallEffects.InterleavedAt own' I nVars modLoc ρ' h₀ noLeak₂ owned h := by
  induction hint with
  | refl => exact .refl
  | ownStep _ hown ih =>
    obtain ⟨hsc, hlen, hmod, hkeep, hmono, hnew, hdef, hcl_own⟩ := hown
    refine .ownStep ih ⟨hsc, hlen, ?_, ?_, hmono, hnew, ?_, ?_⟩
    · intro l v hlt hv
      obtain ⟨v', hv', hch⟩ := hmod l v hlt hv
      rw [← hbnd] at hch
      exact ⟨v', hv', hch⟩
    · intro l hlt hk hd' hm' hno
      exact hkeep l hlt (fun hlt0 => by rw [← hbnd]; exact hk hlt0)
        (hd_eq.symm.trans hd') (hm_eq.symm.trans hm') hno
    · intro hd' hm'
      exact hdef (hd_eq.symm.trans hd') (hm_eq.symm.trans hm')
    · intro Priv Extra hPlt hEge hPcov hnl2 hcl
      exact hcl_own Priv Extra hPlt hEge
        (fun l hlt0 hnp hnc => by rw [← hbnd]; exact hPcov l hlt0 hnp hnc)
        (hnl Priv hnl2) hcl
  | cbStep _ hk hI ih => exact .cbStep ih hk hI

/-- Helper: `InterleavedAt` transfers `own` across `mapEffectSpec` when environments agree. -/
theorem interleavedAt_mapOwn {f : Nat → Option Nat} {own own' : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ ρ' : Env} {h₀ h : Heap}
    {noLeak₁ noLeak₂ : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hmap : mapEffectSpec f own = some own')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos)
    (hnl : ∀ P, noLeak₂ P → noLeak₁ P)
    (hint : CallEffects.InterleavedAt own I nVars modLoc ρ h₀ noLeak₁ owned h) :
    CallEffects.InterleavedAt own' I nVars modLoc ρ' h₀ noLeak₂ owned h :=
  let ⟨hd_eq, hm_eq⟩ := mapEffectSpec_dflt_hasModState_iff hmap
  interleavedAt_mapOwn_gen hd_eq hm_eq (fun modLoc' h' l => mapEffectSpec_bnd hmap henv modLoc' h' l) hnl hint

/-- Helper: `HeapOk` implies every stored cell is a value. -/
theorem heapOk_vals {m : Nat} {V : WorldT m} {h₁ : Heap} (hok₁ : HeapOk m V h₁) :
    HeapVals h₁ := by
  intro l v hv
  have hl : l < h₁.length := (List.getElem?_eq_some_iff.mp hv).1
  have hlen : l < (entries V).length := by
    have := hok₁.1.1; simp only [toList, List.length_map] at this; omega
  obtain ⟨r, hr⟩ := roleAt_some hlen
  obtain ⟨u, hu, hcat, -⟩ := hok₁.2 l r hr
  rw [hv] at hu; cases hu
  cases r with
  | mk b o =>
    cases b with
    | field _ | cell _ | elem => exact sourceVal_isVal hcat
    | identity => subst hcat; rfl
    | spine f =>
      cases f with
      | array => obtain ⟨ls, rfl⟩ := hcat; rfl
      | view => obtain ⟨cs, rfl, -⟩ := hcat; rfl

/-- Helper: build `Anchored` step postcondition from `SafePostExcV` on `Invoke`. -/
theorem invoke_anchored_safe {Ξ R : Fam} {cbVal r_cb : Val} {args_cb : List Val} {res_cb : Tm}
    {m : Nat} {V : WorldT m} {h₁ : Heap} {Q : WPost}
    (_hadm : WorldAdm V) (hok₁ : HeapOk m V h₁)
    (hinv : CallArguments.Invoke ⟨cbVal, r_cb, args_cb⟩ res_cb)
    (hsafe : SafePostExcV Ξ R Q (fun _ _ _ _ => True) m V h₁ res_cb) :
    SafePostExcV Ξ R
      (fun k' V' h₂ u => Q k' V' h₂ u ∧ h₁.length ≤ h₂.length ∧
        ∀ (P : Nat → Prop), (∀ loc, P loc → loc < h₁.length) →
          CallEffects.ClosedOutRef h₁ P → CallEffects.NoPrivRef P cbVal →
          CallEffects.NoPrivRef P r_cb → (∀ a ∈ args_cb, CallEffects.NoPrivRef P a) →
          (∀ loc, P loc → h₂[loc]? = h₁[loc]?) ∧ CallEffects.ClosedOutRef h₂ P)
      (fun _ _ _ _ => True) m V h₁ res_cb := by
  have hh : HeapVals h₁ := heapOk_vals hok₁
  have hst := PolyCalls.safePostExcV_with_steps hsafe
  refine SafePostExcV.weaken (fun k' V' h₂ u ⟨hQ, steps, _, hsteps⟩ =>
    ⟨hQ, steps_length_le_poly hsteps, fun P hPlt hcl hcb hr hargs =>
      PolyCalls.steps_anchored_of_noPrivRef hh hsteps (PolyCalls.invoke_noPrivRef hinv hcb hr hargs) hPlt hcl⟩)
    (fun _ _ _ _ _ => trivial) hst

/-- Helper: `mapEffectSpec` preserves `specReadsNoHeap`. -/
theorem mapEffectSpec_readsNoHeap {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hnh : PolyCalls.specReadsNoHeap sp = true)
    (hmap : PolyCalls.mapEffectSpec f sp = some sp') :
    PolyCalls.specReadsNoHeap sp' = true := by
  unfold PolyCalls.mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  simp only [PolyCalls.specReadsNoHeap, List.all_eq_true] at hnh ⊢
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (PolyCalls.mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      (∀ p ∈ xs, PolyCalls.regionReadsNoHeap p.1 = true) →
      ∀ p ∈ ys, PolyCalls.regionReadsNoHeap p.1 = true := by
    intro xs; induction xs with
    | nil =>
      intro ys hys _; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
      subst hys; intro _ hm; cases hm
    | cons hd tl ih =>
      intro ys hys hxs
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hys
      obtain ⟨_, ⟨R', hR', rfl⟩, rest, hrest, rfl⟩ := hys
      intro p hp; rcases List.mem_cons.mp hp with rfl | hpt
      · have hhd := hxs hd (by simp)
        cases hR0 : hd.1 with
        | modState => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion] at hR'; subst hR'; rfl
        | fields => rw [hR0] at hhd; simp [PolyCalls.regionReadsNoHeap] at hhd
        | reach _ _ => rw [hR0] at hhd; simp [PolyCalls.regionReadsNoHeap] at hhd
        | base r0 =>
          rw [hR0] at hR' hhd
          simp only [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨r', hr', rfl⟩ := hR'
          cases r0 with
          | field x fk =>
            simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | fields x =>
            simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | spine x p =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | path x p fk =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | pathFields x p =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | _ => simp [PolyCalls.regionReadsNoHeap] at hhd
      · exact ih rest hrest (fun q hq => hxs q (by simp [hq])) p hpt
  exact hgen sp.entries es hes hnh

/-- Helper: `HeapOk` implies `CallEffects.HeapScoped`. -/
theorem heapOk_scoped {m : Nat} {V : WorldT m} {h : Heap} (hok : HeapOk m V h) :
    CallEffects.HeapScoped h := by
  intro loc hlt v hv x hx l hdl
  have hlen : loc < (entries V).length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; omega
  obtain ⟨r, hr⟩ := roleAt_some hlen
  obtain ⟨u, hu, _, href⟩ := hok.2 loc r hr
  rw [hv] at hu; cases hu
  have hnp := refsOk_noPrivRef_ge hok href (fun _ h => h) x hx l hdl
  omega

/-- Helper: `if b then some x else none = some y` yields `b = true ∧ x = y`. -/
theorem opt_ite_some_none {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

/-- Helper: `WExt (trunc m' hle W) V'` preserves `isConfined` on all locations of `h`. -/
theorem wext_worldPreds_eq {n m' : Nat} {hle : m' ≤ n} {W : WorldT n} {V' : WorldT m'}
    {h : Heap} (hok : HeapOk n W h) (hW' : WExt (trunc m' hle W) V') :
    ∀ loc, loc < h.length → isConfined V' loc = isConfined W loc ∧ isFieldLoc V' loc = isFieldLoc W loc := by
  intro loc hlt
  have hlen : loc < (entries W).length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; omega
  have hlen_t : loc < (entries (trunc m' hle W)).length := by simpa [entries_trunc] using hlen
  have hr : roleAt V' loc = roleAt W loc := by
    obtain ⟨ext, hW2⟩ := hW'
    simp only [roleAt, roles]
    rw [hW2, List.map_append, List.getElem?_append_left (by simpa using hlen_t)]
    simp only [entries_trunc, List.getElem?_map]
    cases (entries W)[loc]? <;> rfl
  exact ⟨by simp [isConfined, hr], by simp [isFieldLoc, hr]⟩

/-- Helper: `(CallArguments.parameters n xs).length = n`. -/
theorem parameters_len (n : Nat) (xs : List Val) :
    (CallArguments.parameters n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [CallArguments.parameters, ih]
    | cons _ xs' => simp [CallArguments.parameters, ih]

/-- Helper: membership in `tmValsArgs` from membership in the list and `tmVals`. -/
theorem mem_tmValsArgs_of_mem {x : Val} {t : Tm} {ts : List Tm}
    (ht : t ∈ ts) (hx : x ∈ CallEffects.tmVals t) : x ∈ CallEffects.tmValsArgs ts := by
  induction ts with
  | nil => cases ht
  | cons a xs' ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact .inl hx
    · exact .inr (ih hmem)

theorem mem_of_mem_tmValsArgs {x : Val} {ts : List Tm}
    (hx : x ∈ CallEffects.tmValsArgs ts) : ∃ t ∈ ts, x ∈ CallEffects.tmVals t := by
  induction ts with
  | nil => simp [CallEffects.tmValsArgs] at hx
  | cons a xs' ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append] at hx
    rcases hx with ha | hxs
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨t, ht, hxt⟩ := ih hxs
      exact ⟨t, by simp [ht], hxt⟩

/-- Helper: `RefsOk` for `CallArguments.graphEntry` (`rest = false`) from `RefsOk` on `cbVal`, `r_c`, `args_c`. -/
theorem graphEntry_refsOk {m : Nat} {V : WorldT m} {arity : Nat} {E : List Tm}
    {K : List (ControlFlow.Continuation × Option ControlFlow.Target)} {start : Nat}
    {caps : List Tm} {cbVal r_c : Val} {args_c : List Val} {fs : List (PropKey × Nat)}
    {kind : Invoke} {comp : ComponentTag} {oid : Nat}
    (hcb_obj : cbVal = .objAt fs (.graph arity E K start caps kind false comp) oid)
    (hcbR : RefsOk V cbVal) (hrR : RefsOk V r_c) (haR : ∀ a ∈ args_c, RefsOk V a) :
    RefsOk V (CallArguments.graphEntry arity E K start caps cbVal false comp r_c args_c) := by
  have hparams : ∀ (n : Nat) (xs : List Val) (r : Ref),
      (∀ a ∈ xs, RefsOk V a) → r ∈ refsArgs (CallArguments.parameters n xs) → RefOk V r := by
    intro n; induction n with
    | zero => intro xs r _ hr; simp [CallArguments.parameters] at hr
    | succ n ih =>
      intro xs r hxs hr
      cases xs with
      | nil =>
        simp only [CallArguments.parameters, refsArgs, refs, List.nil_append] at hr
        exact ih [] r (fun _ h => by cases h) hr
      | cons a xs' =>
        simp only [CallArguments.parameters, refsArgs, List.mem_append] at hr
        rcases hr with ha | has
        · exact hxs a (by simp) r ha
        · exact ih xs' r (fun x hx => hxs x (by simp [hx])) has
  have hcb_ec : ∀ r ∈ refsArgs E ++ refsArgs caps, RefOk V r := fun r hr =>
    hcbR r (by rw [hcb_obj]; simp only [refs, List.mem_append]; exact .inr (List.mem_append.mp hr))
  intro r hr
  simp only [CallArguments.graphEntry, refs, List.mem_append] at hr
  rcases hr with (hE | hargs) | hnul
  · exact hcb_ec r (List.mem_append_left _ hE)
  · rw [refsArgs_eq] at hargs
    obtain ⟨a, ha, hra⟩ := List.mem_flatMap.mp hargs
    simp only [List.mem_cons, List.mem_append] at ha
    rcases ha with (rfl | hp) | (hc | hcb)
    · exact hrR r hra
    · exact hparams arity args_c r haR (by rw [refsArgs_eq]; exact List.mem_flatMap.mpr ⟨a, hp, hra⟩)
    · exact hcb_ec r (List.mem_append_right _ (by rw [refsArgs_eq]; exact List.mem_flatMap.mpr ⟨a, hc, hra⟩))
    · rcases hcb with rfl | hnil
      · exact hcbR r hra
      · cases hnil
  · simp at hnul


/-! ### Deduplicated shared helpers for `checkCallInst_sound` -/

theorem cbEntrySlots_mem_of_find {sp : PolyCalls.SelfPoly} {outerVar es : Nat}
    (hes : (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es) :
    (outerVar, es) ∈ sp.cbEntrySlots := by
  simp only [Option.map_eq_some_iff] at hes
  obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
  have hpred := List.find?_some hfind
  simp only [beq_iff_eq] at hpred; subst hpred
  exact List.mem_of_find?_eq_some hfind

theorem selfCallEnv_eq_ite (receiverless : Bool) (L : List Tm) (d : Tm) :
    (if receiverless = true then fun pos => match pos with | 0 => Tm.undef | i + 1 => envOf L d i else envOf L d) =
    Target.selfCallEnv receiverless L d := by
  funext x; cases receiverless <;> cases x <;> rfl

theorem bnd_modLoc_indep_of_noMod {B : EffectSpec} {modLoc₁ modLoc₂ : CallEffects.WorldPreds}
    {ρ : Env} {h : Heap} {loc : Nat}
    (hnoMod : B.entries.any (fun (R, _) => R == .modState || R == .fields) = false) :
    B.bnd modLoc₁ ρ h loc = B.bnd modLoc₂ ρ h loc := by
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov]; congr 1
  apply List.filter_congr; intro ⟨R, c⟩ hmem
  cases R with
  | modState =>
    have : B.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
      List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
    rw [this] at hnoMod; cases hnoMod
  | fields =>
    have : B.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
      List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
    rw [this] at hnoMod; cases hnoMod
  | base _ | reach _ _ => rfl

theorem specOnlyPublicOrPriv_dflt_nomod {nc : LocalConfinement.NodeConf} {sp : EffectSpec}
    (honly : PolyCalls.specOnlyPublicOrPriv nc sp = true) :
    sp.dflt = .keep ∧ sp.hasModState = false := by
  simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at honly
  refine ⟨honly.1, ?_⟩
  simp only [EffectSpec.hasModState, List.any_eq_false]
  intro ⟨R, c⟩ hmem hbad
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
  obtain ⟨rfl, hne⟩ := hbad
  rcases honly.2 (.modState, c) hmem with (hk' | hp') | hr'
  · exact hne hk'
  · simp [PolyCalls.isPrivOwnedRegion] at hp'
  · simp [PolyCalls.effectRegionRoot] at hr'

theorem closedOutRef_iff {h : Heap} {P Q : Nat → Prop} (hiff : ∀ loc, P loc ↔ Q loc)
    (hcl : CallEffects.ClosedOutRef h Q) : CallEffects.ClosedOutRef h P :=
  fun a ha hnp u hu y hy b hdb hp =>
    hcl a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)

/-- Re-partition `(PrivE ∨ owned_a ∨ Extra)` across a heap boundary `nBase` into
`(Priv' ∨ owned_m ∨ Extra')`, used when embedding inner `OwnStep` closure preservation
into outer `SelfPoly`. -/
theorem privExtra_partition_iff {nBase : Nat} {PrivE owned_a owned_m Extra hst_owned : Nat → Prop}
    (hsub : ∀ loc, hst_owned loc ∨ owned_m loc → owned_a loc)
    (hold : ∀ loc, loc < nBase → owned_a loc → hst_owned loc) :
    let Priv' := fun loc => PrivE loc ∨ ((hst_owned loc ∨ Extra loc) ∧ loc < nBase)
    let Extra' := fun loc => (owned_a loc ∨ Extra loc) ∧ nBase ≤ loc
    ∀ loc, (Priv' loc ∨ owned_m loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_a loc ∨ Extra loc) := by
  intro Priv' Extra' loc; constructor
  · rintro (hp | ho2 | ⟨hmo, _⟩)
    · rcases hp with hp | ⟨ho1 | he, _⟩
      · exact .inl hp
      · exact .inr (.inl (hsub loc (.inl ho1)))
      · exact .inr (.inr he)
    · exact .inr (.inl (hsub loc (.inr ho2)))
    · exact hmo.elim (fun hm => .inr (.inl hm)) (fun he => .inr (.inr he))
  · rintro (hp | hm | he)
    · exact .inl (.inl hp)
    · by_cases hlt1 : loc < nBase
      · exact .inl (.inr ⟨.inl (hold loc hlt1 hm), hlt1⟩)
      · exact .inr (.inr ⟨.inl hm, Nat.le_of_not_lt hlt1⟩)
    · by_cases hlt1 : loc < nBase
      · exact .inl (.inr ⟨.inr he, hlt1⟩)
      · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlt1⟩)

/-- After an inner `OwnStep` advances `owned_m → owned_n` on `h_a → h_b`, relate the
re-partitioned `(Priv' ∨ owned_n ∨ Extra')` back to
`(PrivE ∨ (owned_a ∨ (owned_n ∧ h_a.length ≤ · < h_b.length)) ∨ Extra)`. -/
theorem privExtra_post_iff {len_a len_b : Nat} {PrivE Priv' owned_a owned_m owned_n Extra Extra' : Nat → Prop}
    (hiff : ∀ loc, (Priv' loc ∨ owned_m loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_a loc ∨ Extra loc))
    (hsub : ∀ loc, owned_m loc → owned_a loc)
    (hmono : ∀ loc, owned_m loc → owned_n loc)
    (hnew : ∀ loc, owned_n loc → owned_m loc ∨ (len_a ≤ loc ∧ loc < len_b)) :
    ∀ loc, (Priv' loc ∨ owned_n loc ∨ Extra' loc) ↔
      (PrivE loc ∨ (owned_a loc ∨ (owned_n loc ∧ len_a ≤ loc ∧ loc < len_b)) ∨ Extra loc) := by
  intro loc; constructor
  · rintro (hp | hon | he)
    · rcases (hiff loc).mp (.inl hp) with a | a | a
      · exact .inl a
      · exact .inr (.inl (.inl a))
      · exact .inr (.inr a)
    · rcases hnew loc hon with hom | hnew'
      · exact .inr (.inl (.inl (hsub loc hom)))
      · exact .inr (.inl (.inr ⟨hon, hnew'⟩))
    · rcases (hiff loc).mp (.inr (.inr he)) with a | a | a
      · exact .inl a
      · exact .inr (.inl (.inl a))
      · exact .inr (.inr a)
  · rintro (hp | (ha | ⟨hon, _⟩) | he)
    · rcases (hiff loc).mpr (.inl hp) with a | a | a
      · exact .inl a
      · exact .inr (.inl (hmono loc a))
      · exact .inr (.inr a)
    · rcases (hiff loc).mpr (.inr (.inl ha)) with a | a | a
      · exact .inl a
      · exact .inr (.inl (hmono loc a))
      · exact .inr (.inr a)
    · exact .inr (.inl hon)
    · rcases (hiff loc).mpr (.inr (.inr he)) with a | a | a
      · exact .inl a
      · exact .inr (.inl (hmono loc a))
      · exact .inr (.inr a)

theorem closure_capSlots_env {arity : Nat} {capSlots : List Nat} {ρ : Env} {r_c cbVal : Val}
    {args_c : List Val} {pos sl : Nat}
    (hpos : (if pos ≥ 1 + arity then capSlots[pos - (1 + arity)]? else none) = some sl) :
    ρ sl = envOf (r_c :: CallArguments.parameters arity args_c ++ (capSlots.map ρ ++ [cbVal])) .nul pos := by
  split at hpos
  · rename_i hge_p
    have hlt_c : pos - (1 + arity) < capSlots.length := (List.getElem?_eq_some_iff.mp hpos).1
    have hsl_eq : capSlots[pos - (1 + arity)] = sl := (List.getElem?_eq_some_iff.mp hpos).2
    have hlen_p : (r_c :: CallArguments.parameters arity args_c).length = 1 + arity := by
      simp [parameters_len]; omega
    simp only [envOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [parameters_len]; omega), Option.getD_some,
        List.getElem_append_right (by omega),
        List.getElem_append_left (by simp [hlen_p]; omega),
        List.getElem_map]
    have hidx_eq : pos - (r_c :: CallArguments.parameters arity args_c).length = pos - (1 + arity) := by omega
    simp only [hidx_eq, hsl_eq]
  · cases hpos

theorem closure_capSlots_lt {ctx : List (Ty ι)} {capSlots : List Nat} {caps : List (Ty ι)}
    (hlen : capSlots.length = caps.length)
    (hzip : ∀ x ∈ capSlots.zip caps, (decide (x.1 < ctx.length) && (ctx.getD x.1 [] == x.2)) = true) :
    ∀ cs ∈ capSlots, cs < ctx.length := by
  intro cs hcs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
  have hi' : i < caps.length := by omega
  have hmem_z : (capSlots[i], caps[i]) ∈ capSlots.zip caps := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  have hz := hzip _ hmem_z
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  exact hz.1

theorem closure_capSlots_vals {ctx : List (Ty ι)} {capSlots : List Nat} {caps : List (Ty ι)}
    {ρ : Env} (hval_lt : ∀ i, i < ctx.length → isVal (ρ i) = true)
    (hlen : capSlots.length = caps.length)
    (hzip : ∀ x ∈ capSlots.zip caps, (decide (x.1 < ctx.length) && (ctx.getD x.1 [] == x.2)) = true) :
    ∀ v ∈ capSlots.map ρ, isVal v = true := by
  intro v hv
  obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
  exact hval_lt sl (closure_capSlots_lt hlen hzip sl hsl)

theorem closedOutRef_of_keep_old {h_a h_b : Heap} {PrivE owned_a owned_b Extra : Nat → Prop}
    (hsc_a : CallEffects.HeapScoped h_a)
    (hcl_a : CallEffects.ClosedOutRef h_a (fun loc => PrivE loc ∨ owned_a loc ∨ Extra loc))
    (hmono : ∀ loc, owned_a loc → owned_b loc)
    (hnew : ∀ m, h_a.length ≤ m → m < h_b.length → owned_b m)
    (hold : ∀ l, l < h_a.length → owned_b l → owned_a l)
    (hkeep : ∀ m, m < h_a.length → ¬ PrivE m → ¬ owned_a m → h_b[m]? = h_a[m]?) :
    CallEffects.ClosedOutRef h_b (fun loc => PrivE loc ∨ owned_b loc ∨ Extra loc) := by
  intro m hltb hnpb v hvb x hx l hdl hpl
  have hlt_a : m < h_a.length := by
    by_cases h : m < h_a.length
    · exact h
    · exact absurd (.inr (.inl (hnew m (Nat.le_of_not_lt h) hltb))) hnpb
  have hno_a : ¬ owned_a m := fun h => hnpb (.inr (.inl (hmono m h)))
  rw [hkeep m hlt_a (fun h => hnpb (.inl h)) hno_a] at hvb
  have hl_lt_a : l < h_a.length := hsc_a m hlt_a v hvb x hx l hdl
  have hpl_a : PrivE l ∨ owned_a l ∨ Extra l :=
    hpl.elim .inl (fun h => h.elim (fun hb => .inr (.inl (hold l hl_lt_a hb))) (fun he => .inr (.inr he)))
  exact hcl_a m hlt_a (fun h => h.elim (fun a => hnpb (.inl a))
    (fun h => h.elim (fun a => hnpb (.inr (.inl (hmono m a)))) (fun a => hnpb (.inr (.inr a)))))
    v hvb x hx l hdl hpl_a

theorem bnd_noMod_of_cfb {G : NormalGraph ι} {paramTy : Ty ι} {s w : Nat}
    {nc : LocalConfinement.NodeConf} {fr : List Nat} {B_outAt B_at : EffectSpec} {links : HeapLinks.Links}
    (hcfb : checkForwardBound G paramTy s w nc fr B_outAt B_at links = true) :
    B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
  simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb
  exact hcfb.1.2.1

end CallInstHelpers

end Verification.TolerantFrames
