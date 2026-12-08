module

public import Verification.Programs.TolerantFramesPoly.Helpers

@[expose] public section

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 4: `checkCallInst_sound` (Rule **Inst**) -/

section CallInstSound
variable {ι : Type} [DecidableEq ι]

private theorem foldl_combineSpecs_ge_init (init : EffectSpec) (xs : List EffectSpec)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (loc : Nat) :
    (init.bnd modLoc ρ h loc).le ((xs.foldl combineSpecs init).bnd modLoc ρ h loc) = true := by
  induction xs generalizing init with
  | nil => exact Change.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact change_le_trans_poly (combineSpecs_bnd_ge_left init x modLoc ρ h loc) (ih (combineSpecs init x))

private theorem foldl_combineSpecs_ge_mem (init : EffectSpec) (xs : List EffectSpec)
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

private theorem envOf_cap_slot {ar : Nat} {r_cb self : Val} {args_cb caps : List Val}
    {i : Nat} (hi : i < caps.length) :
    envOf (r_cb :: CallArguments.parameters ar args_cb ++ (caps ++ [self])) .nul (1 + ar + i) = caps[i] := by
  have hplen : (CallArguments.parameters ar args_cb).length = ar := by
    clear hi
    induction ar generalizing args_cb with
    | zero => rfl
    | succ ar' ih => cases args_cb <;> simp [CallArguments.parameters, ih]
  unfold envOf
  simp only [List.getD_eq_getElem?_getD, List.cons_append]
  rw [show 1 + ar + i = (ar + i) + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega)]
  have hsub : ar + i - (CallArguments.parameters ar args_cb).length = i := by omega
  rw [hsub, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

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
private theorem list_zipIdx_mapM_getElem? {α β : Type} {f : α × Nat → Option β}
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

private theorem maxChanges_le_of_all {cs : List Change} {b : Change}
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

/-- Helper: `checkOwnEmbed` + `fnSlot` capture link yields `hnoLeak_emb` for
`InterleavedAt.embed` with `noLeak₂ P := CallEffects.NoPrivRef P (ρ fnSlot)`. -/
private theorem hnoLeak_emb_of_capture {k₀ nEntry : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {l fnSlot : Nat} {ownInner ownOuter : EffectSpec}
    {h₀ : Heap} {s : IndexedHeap} {ρ : Env} {owned₁ : Nat → Prop}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ (envOf L d))
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned₁)
    (howned_ge : ∀ loc, owned₁ loc → h₀.length ≤ loc)
    (hfn_cap : (sp.links.at l).links.any (fun (x, op) => x == fnSlot && PolyCalls.isOwnCaptureSlot sp nEntry op) = true)
    (hown_le : ∀ loc, loc < h₀.length →
      (ownInner.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le
        (ownOuter.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ loc) = true)
    (hown_keep : ∀ loc, h₀.length ≤ loc → loc < s.h.length → ¬ owned₁ loc →
      ownInner.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = .keep) :
    ∀ (Priv Extra : Nat → Prop),
      (∀ loc, Priv loc → loc < h₀.length) →
      (∀ loc, Extra loc → h₀.length ≤ loc) →
      (∀ loc, loc < h₀.length → ¬ Priv loc → isConfined W₀ loc = false →
        (ownOuter.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ loc).le .scalar = true) →
      (∀ j, PolyCalls.isOwnCaptureSlot sp nEntry j = true → CallEffects.NoPrivRef Priv (envOf L d j)) →
      CallEffects.NoPrivRef (fun loc => Priv loc ∨ ((owned₁ loc ∨ Extra loc) ∧ loc < s.h.length)) (ρ fnSlot) ∧
      (∀ loc, loc < s.h.length → ¬ (Priv loc ∨ ((owned₁ loc ∨ Extra loc) ∧ loc < s.h.length)) →
        isConfined s.W loc = false → (ownInner.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le .scalar = true) := by
  intro Priv Extra _ hEge hPcov hnl1
  obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hfn_cap
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨rfl, hop_own⟩ := hcond
  have hfn_eq : ρ s' = envOf L d op := hln.1 s' op hmem
  constructor
  · rw [hfn_eq]
    refine noPrivRef_mono (Q := fun loc => Priv loc ∨ h₀.length ≤ loc) (fun loc hl => ?_)
      (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
    rcases hl with hp | ⟨ho | he, _⟩
    · exact .inl hp
    · exact .inr (howned_ge loc ho)
    · exact .inr (hEge loc he)
  · intro loc hlt1 hnp hnc
    by_cases hlt0 : loc < h₀.length
    · have hnc0 : isConfined W₀ loc = false := by
        rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
      exact change_le_trans_poly (hown_le loc hlt0) (hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0)
    · rw [hown_keep loc (Nat.le_of_not_lt hlt0) hlt1 (fun h => hnp (.inr ⟨.inl h, hlt1⟩))]; rfl

/-- If every entry of a well-formed `EffectSpec` is `.keep` on a heap-independent or
`reach` region, then any step satisfying `B.Holds` preserves `B.Same`. -/
private theorem stripPrivKeep_bnd_of_not_priv {nc : LocalConfinement.NodeConf} {B : EffectSpec}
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

private theorem same_of_holds_allKeep {n : Nat} {W : WorldT n} {B : EffectSpec}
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
private theorem checkForwardBound_bnd {G : NormalGraph ι} {cbParamTy : Ty ι} {cbSlot width : Nat}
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
private theorem mapEffectSpec_same_iff {f : Nat → Option Nat} {sp sp' : EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ ρ' : Env} {h₀ h₁ : Heap}
    (hmap : mapEffectSpec f sp = some sp')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos) :
    sp'.Same modLoc ρ' h₀ h₁ ↔ sp.Same modLoc ρ h₀ h₁ := by
  constructor <;> intro ⟨hlen, hbody⟩ <;> refine ⟨hlen, fun l hlt => ?_⟩
  · have h := hbody l hlt
    rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv] at h; exact h
  · rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv]; exact hbody l hlt

/-- Helper: `mapEffectSpec` preserves `dflt` and `hasModState` (both directions). -/
private theorem mapEffectSpec_dflt_hasModState_iff {f : Nat → Option Nat} {own own' : EffectSpec}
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
private theorem interleavedAt_mapOwn_gen {own own' : EffectSpec}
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
private theorem interleavedAt_mapOwn {f : Nat → Option Nat} {own own' : EffectSpec}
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
private theorem invoke_anchored_safe {Ξ R : Fam} {cbVal r_cb : Val} {args_cb : List Val} {res_cb : Tm}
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
private theorem mapEffectSpec_readsNoHeap {f : Nat → Option Nat} {sp sp' : EffectSpec}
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

/-- Helper: `mapEffectSpec` preserves `hasModState = false`. -/
private theorem mapEffectSpec_hasModState_false {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hm : sp.hasModState = false) (hmap : PolyCalls.mapEffectSpec f sp = some sp') :
    sp'.hasModState = false := by
  unfold PolyCalls.mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  simp only [EffectSpec.hasModState, List.any_eq_false] at hm ⊢
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (PolyCalls.mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      (∀ p ∈ xs, ¬ ((p.1 == .modState && p.2 != .keep) = true)) →
      ∀ p ∈ ys, ¬ ((p.1 == .modState && p.2 != .keep) = true) := by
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
      · intro hbad; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
        obtain ⟨hRm, hne⟩ := hbad; subst hRm
        cases hR0 : hd.1 with
        | modState => exact hxs hd (by simp) (by simp [hR0, hne])
        | fields => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion] at hR'
        | base _ => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
        | reach _ _ => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
      · exact ih rest hrest (fun q hq => hxs q (by simp [hq])) p hpt
  exact hgen sp.entries es hes hm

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

/-- Helper: `(some x).bind f = f x`. -/
private theorem opt_some_bind {α β : Type} (x : α) (f : α → Option β) : (some x).bind f = f x := rfl

/-- Helper: `if b then some x else none = some y` yields `b = true ∧ x = y`. -/
private theorem opt_ite_some_none {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

/-- Helper: `WExt (trunc m' hle W) V'` preserves `isConfined` on all locations of `h`. -/
private theorem wext_worldPreds_eq {n m' : Nat} {hle : m' ≤ n} {W : WorldT n} {V' : WorldT m'}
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

private theorem wext_isConfined_eq {n m' : Nat} {hle : m' ≤ n} {W : WorldT n} {V' : WorldT m'}
    {h : Heap} (hok : HeapOk n W h) (hW' : WExt (trunc m' hle W) V') :
    ∀ loc, loc < h.length → isConfined V' loc = isConfined W loc :=
  fun loc hlt => (wext_worldPreds_eq hok hW' loc hlt).1

/-- Helper: `(CallArguments.parameters n xs).length = n`. -/
private theorem parameters_len (n : Nat) (xs : List Val) :
    (CallArguments.parameters n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [CallArguments.parameters, ih]
    | cons _ xs' => simp [CallArguments.parameters, ih]

/-- Helper: membership in `tmValsArgs` from membership in the list and `tmVals`. -/
private theorem mem_tmValsArgs_of_mem {x : Val} {t : Tm} {ts : List Tm}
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
private theorem graphEntry_refsOk {m : Nat} {V : WorldT m} {arity : Nat} {E : List Tm}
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

set_option maxHeartbeats 800000 in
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
                  -- Relate `callEnv` under `ρ` and `ρm` at `pos`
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
                      | none =>
                        simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget]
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
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
                  obtain ⟨⟨⟨⟨⟨⟨hnotConfCall, hensNonScoped⟩, hfreshAnchAll⟩, hmodGuardAll⟩, hres_eq⟩, hres_wf⟩, hpres_same⟩ := hchk
                  -- Unpack `hscoped` (`checkGoalScopedNode`)
                  simp only [ScopedCallbacks.checkGoalScopedNode, Bool.and_eq_true] at hscoped
                  obtain ⟨⟨⟨hneOk, _⟩, _⟩, hciScopedOk⟩ := hscoped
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
                      intro b1 b2 hb; cases b1 <;> simp_all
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
                        intro α b x y hb; cases b <;> simp_all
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
                  obtain ⟨hvs_len, hvs_get⟩ := list_zipIdx_mapM_getElem? hmapM
                  have heR : EnvOk G (claim drv).context ρm s.n s.W :=
                    PromiseCalls.envOk_intRefines hint_ref he hkS.2.2.2.2.2
                  obtain ⟨fnV, rV, argsV, hinv_eq, hfnV, hrV, haV, hfnR, hrR, haR, hpolyRun⟩ :=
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
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  have htotal_eq : ci.resultSpec = totalSpec := hres_eq
                  have hcf_at : LocalConfinement.ConfinedAt conf widthFn ci.node ρ ε.heap.length s.h := ⟨Priv, hcf⟩
                  have hcf_bd := hcf.1
                  have hcf_cl := hcf.2.1
                  have hcf_of := hcf.2.2.1
                  have hcf_oa := hcf.2.2.2.1
                  have hcf_hl : HoldersCoverB c.context.length ρ (conf.at ci.node).holders Priv :=
                    hwl ▸ hcf.2.2.2.2.2.1
                  -- Build `cbSigs_inner`
                  let cbSigs_inner : Nat → Fam × ArgFam × Fam := fun pidx =>
                    match extractCbArrowUnique G (paramTys.getD pidx []) with
                    | some (rc, argTysCb, resTyCb) =>
                        (interT undefT (meaning G rc), ArgsShort (argTysCb.map (meaning G)), meaning G resTyCb)
                    | none => (fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False)
                  have hcbSigs_inner : ∀ cb ∈ calleePe.callbacks,
                      cbSigOf G (meaning G) (paramTys.getD cb.param [])
                        (cbSigs_inner cb.param).1 (cbSigs_inner cb.param).2.1 (cbSigs_inner cb.param).2.2 := by
                    intro cb hcb
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨vs, _, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, _, B_at, _, hcv⟩ := hcv
                    have huniq : (extractCbArrowUnique G (paramTys.getD cb.param [])).isSome = true := by
                      cases ik with
                      | empty =>
                        dsimp only at hcv
                        obtain ⟨hok, _⟩ := opt_ite_some_none hcv
                        exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hok cb hcb_in_k)).1
                      | closed spec cbSlot polyCodeIdx =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨pce, _, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | wrapper _ _ _ _ => rw [hpcek] at hcv; cases hcv
                        | closed codeSpec =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                            obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true] at hall
                            have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall.1.1.2 cb hcb_in_k)).2
                            cases hu0 : extractCbArrowUnique G (paramTys.getD cb.param []) with
                            | none => rw [hu0] at h1; cases h1
                            | some _ => rfl
                      | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨sp, _, B_out, _, B_outAt, _, es, _, oArr, _, hcv⟩ := hcv
                        obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                        have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall).2 cb hcb_in_k
                        cases harg : argTms[cb.param]? with
                        | none => rw [harg] at h1; cases h1
                        | some a =>
                          rw [harg] at h1
                          cases a with
                          | var s' =>
                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                            rw [h1.1.2]; rfl
                          | _ => cases h1
                      | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨sp, _, B_out, _, B_outAt, _, es, _, oArr, _, pce, _, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | closed _ => rw [hpcek] at hcv; cases hcv
                        | wrapper codeExtra capCbIdx codeBound _ =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, _, outerCbSlot, _, hcv⟩ := hcv
                            obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true] at hall
                            have h1 := List.all_eq_true.mp hall.2.2 cb hcb_in_k
                            simp only [Bool.and_eq_true] at h1
                            have h1' := h1.1.1.2
                            cases hu0 : extractCbArrowUnique G (paramTys.getD cb.param []) with
                            | none => rw [hu0] at h1'; cases h1'
                            | some _ => rfl
                    cases hu : extractCbArrowUnique G (paramTys.getD cb.param []) with
                    | none => rw [hu] at huniq; cases huniq
                    | some pair =>
                      dsimp only [cbSigs_inner]; rw [hu]; exact extractCbArrowUnique_exists hu
                  -- Helper: anchored step predicate
                  let AnchStep (cbVal : Val) (r_cb : Val) (args_cb : List Val) (h₁ h₂ : Heap) : Prop :=
                    ∀ (P : Nat → Prop), (∀ m, P m → m < h₁.length) →
                      CallEffects.ClosedOutRef h₁ P → CallEffects.NoPrivRef P cbVal →
                      CallEffects.NoPrivRef P r_cb → (∀ a ∈ args_cb, CallEffects.NoPrivRef P a) →
                      (∀ m, P m → h₂[m]? = h₁[m]?) ∧ CallEffects.ClosedOutRef h₂ P
                  let InertArgs (k : Nat) (r_cb : Val) (args_cb : List Val) : Prop :=
                    (calleePe.callbacks.filter (·.effectVar == k)).all
                      (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true →
                      ∀ (P : Nat → Prop), CallEffects.NoPrivRef P r_cb ∧ ∀ a ∈ args_cb, CallEffects.NoPrivRef P a
                  -- Construct `I_inner`
                  let I_inner : Nat → Val → List Val → Heap → Heap → Prop := fun k r_cb args_cb h₁ h₂ =>
                    if (calleePe.callbacks.filter (·.effectVar == k)).isEmpty then False
                    else InertArgs k r_cb args_cb ∧
                    match ci.insts[k]? with
                    | some (.closed spec cbSlot _) =>
                        CallEffects.HeapScoped h₁ ∧
                        h₁.length ≤ h₂.length ∧
                        (∃ modLoc : CallEffects.WorldPreds,
                          (∀ m, m < s.h.length → modLoc.modLoc m = isConfined s.W m ∧ modLoc.fieldLoc m = isFieldLoc s.W m) ∧
                          spec.Holds modLoc ρ h₁ h₂) ∧
                        AnchStep (ρ cbSlot) r_cb args_cb h₁ h₂
                    | some (.forwardVar outerVar _ _) =>
                        ∃ (sp : PolyCalls.SelfPoly) (hsp : g.selfPoly = some sp),
                          (hsp ▸ sctx).I_outer outerVar r_cb args_cb h₁ h₂ ∧ h₁.length ≤ h₂.length
                    | some (.joinInline outerVar extra cbSlot polyCodeIdx _) =>
                        ∃ (sp : PolyCalls.SelfPoly) (hsp : g.selfPoly = some sp),
                          (∃ (m₁ : Nat) (V₁ : WorldT m₁), HeapOk m₁ V₁ h₁ ∧ RootsOk V₁ ρ) ∧
                          h₁.length ≤ h₂.length ∧
                          (∃ (modLoc : CallEffects.WorldPreds) (orig : _) (capCbIdx : _), (g.closures.at ci.node).find? (·.1 == cbSlot) = some (cbSlot, orig) ∧
                            (∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                              match pce'.kind with | .wrapper _ ci_idx _ _ => ci_idx = capCbIdx | _ => True) ∧
                            (∀ m, m < s.h.length → modLoc.modLoc m = isConfined s.W m ∧ modLoc.fieldLoc m = isFieldLoc s.W m) ∧
                            CallEffects.Interleaved extra (fun _ => fun r a h_a h_b =>
                                (hsp ▸ sctx).I_outer outerVar r a h_a h_b ∧
                                h_a.length ≤ h_b.length ∧
                                ((∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                                    match pce'.kind with | .wrapper _ _ cb _ => cb ≠ ⟨[], .any⟩ | _ => True) →
                                  ∀ B_out B_outAt, sp.pe.bounds[outerVar]? = some B_out →
                                    mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                                    B_outAt.Same modLoc ρ h₁ h_a) ∧
                                (∀ es, (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es →
                                  PolyCalls.isInertCbParam G (inputs.getD es []) = true →
                                  ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)) 1
                              modLoc ρ h₁ h₂ (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i]))) ∧
                          AnchStep (ρ cbSlot) r_cb args_cb h₁ h₂
                    | _ => False
                  -- 1. `I_inner` always grows the heap
                  have hI_len : ∀ k r_cb args_cb h₁ h₂, k < calleePe.bounds.length →
                      I_inner k r_cb args_cb h₁ h₂ → h₁.length ≤ h₂.length := by
                    intro k r_cb args_cb h₁ h₂ _ hI
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    obtain ⟨_, hI⟩ := hI
                    cases hik : ci.insts[k]? with
                    | none => rw [hik] at hI; exact False.elim hI
                    | some ik =>
                      rw [hik] at hI
                      cases ik with
                      | empty => exact False.elim hI
                      | closed _ _ _ => exact hI.2.1
                      | forwardVar _ _ _ => obtain ⟨_, _, _, hlen⟩ := hI; exact hlen
                      | joinInline _ _ _ _ _ => obtain ⟨_, _, _, hlen, _⟩ := hI; exact hlen
                  -- Helper: `publicSlots` reachability avoids `isConfined s.W`
                  have hpub_mod : ∀ y acc loc, (conf.at ci.node).publicSlots.contains y = true →
                      reachMem acc ρ s.h y loc = true → isConfined s.W loc = false := by
                    intro y acc loc hpy hrm
                    have hym : y ∈ (conf.at ci.node).publicSlots := List.contains_iff_mem.mp hpy
                    have hne : (conf.at ci.node).publicSlots ≠ [] := fun he => by rw [he] at hym; cases hym
                    obtain ⟨hcl, hdir⟩ := hold.1 hne
                    exact ModuleOwnership.oldPublic_not_isConfined hroles
                      (ModuleOwnership.oldPublic_reachMem hcl (hdir y hym) hrm)
                  -- Helper: `B_outAt.Same (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a` from `totalSpec.Holds` and `hpres_same`
                  have hB_outAt_same : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {B_out B_outAt : EffectSpec} {h_a : Heap},
                      B_out ∈ sp.pe.bounds →
                      mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                      totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a →
                      B_outAt.Same (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a := by
                    intro sp hsp B_out B_outAt h_a hBmem hBmap htot_a
                    have hps' : sp.pe.bounds.all (fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at ci.node).publicSlots.contains x)) = true := by
                      change sp.pe.bounds.all _ = true
                      have h := hpres_same; rw [hsp] at h; exact h
                    have h1 := List.all_eq_true.mp hps' B_out hBmem
                    rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
                    · exact effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap hnh hBmap) (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1
                    · rw [hBmap] at hmp
                      exact specPreservesSame_sound s.ok hρ hpub_mod hmp (effectSpec_same_refl _ _ _ s.h) htot_a
                  have hnonScopedLinks : HeapLinks.Holds
                      (stepK.links.filter fun lk => !S.contains lk.cell && !S.contains lk.value) ρ s.h := by
                    intro lk hlk
                    obtain ⟨hlk_m, hcond⟩ := List.mem_filter.mp hlk
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    have h1 := hkS.2.2.1 lk hlk_m
                    have hcell : ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ lk.cell = ρ lk.cell :=
                      ScopedCallbacks.maskScoped_not_mem hcond.1
                    have hval_lk : ScopedCallbacks.maskScoped (g.scopedSlots.at ci.node) ρ lk.value = ρ lk.value :=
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
                  have hkeep_reach_of_tot : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {B_out B_outAt : EffectSpec} {h_a : Heap},
                      B_out ∈ sp.pe.bounds →
                      mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                      totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a →
                      ∀ x acc, (.reach x acc, .keep) ∈ B_outAt.entries →
                        ∀ lf, CallEffects.reachMem acc ρ s.h x lf = true → h_a[lf]? = s.h[lf]? := by
                    intro sp hsp B_out B_outAt h_a hBmem hBmap htot_a x acc hrmem lf hlf
                    have hps' : sp.pe.bounds.all (fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at ci.node).publicSlots.contains x)) = true := by
                      change sp.pe.bounds.all _ = true
                      have h := hpres_same; rw [hsp] at h; exact h
                    have h1 := List.all_eq_true.mp hps' B_out hBmem
                    rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
                    · have hnh' := List.all_eq_true.mp (mapEffectSpec_readsNoHeap hnh hBmap) (.reach x acc, .keep) hrmem
                      simp [regionReadsNoHeap] at hnh'
                    · rw [hBmap] at hmp
                      simp only [specPreservesSame, Bool.and_eq_true, List.all_eq_true] at hmp
                      have hwf_acc : CallEffects.AccPath.prefixClosed acc = true := by
                        have := List.all_eq_true.mp hmp.1 (.reach x acc, .keep) hrmem
                        simpa [EffectRegion.wf] using this
                      have hskr : specKeepsReach totalSpec x acc (fun y => (conf.at ci.node).publicSlots.contains y) = true := by
                        have := hmp.2 (.reach x acc, .keep) hrmem
                        simpa [regionReadsNoHeap] using this
                      have hlt_lf : lf < s.h.length := reachMem_lt_length s.ok hρ hwf_acc hlf
                      obtain ⟨u, hu⟩ : ∃ u, s.h[lf]? = some u := ⟨s.h[lf], List.getElem?_eq_getElem hlt_lf⟩
                      have hbnd := specKeepsReach_sound (modLoc := CallEffects.WorldPreds.ofWorld s.W) s.ok hρ hwf_acc
                        (fun y l' hp hr => hpub_mod y acc l' (by simpa using hp) hr) hskr hlf
                      obtain ⟨u', hu', hch⟩ := htot_a.2 lf u hu
                      rw [hbnd] at hch
                      simp only [Change.Holds] at hch
                      rw [hu', hch, hu]
                  -- Helper: `OwnStep` embedding of `ownInner` (from `h_s` to `h_a` → `h_b`) into `sp.pe.own`
                  have hEmbedOwnStep : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {ownInner : EffectSpec} {h_a h_b : Heap} {owned_a owned_m owned_n : Nat → Prop}
                      {modLoc : CallEffects.WorldPreds} {noLeak_in : (Nat → Prop) → Prop},
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      (∀ loc, owned_a loc → loc < h_a.length) →
                      (∀ loc, hst.owned loc ∨ owned_m loc → owned_a loc) →
                      (∀ loc, loc < s.h.length → owned_a loc → hst.owned loc) →
                      (∀ m, m < s.h.length → modLoc.modLoc m = isConfined s.W m ∧ modLoc.fieldLoc m = isFieldLoc s.W m) →
                      (h_start_len : s.h.length ≤ h_a.length) →
                      (ownInner.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h = ownInner.bnd modLoc ρ s.h) →
                      (∀ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter →
                        (checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) ownInner ownOuter
                          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders) ||
                         checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.canonEffectSpec (sp.links.at ci.node) ownInner) ownOuter
                          (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders)) = true) →
                      (sp.pe.ownConfined = false ∨
                        (PolyCalls.specOnlyPublicOrPriv (conf.at ci.node) ownInner = true ∧
                          (∀ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter →
                            (checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.widenPublicNonKeep (conf.at ci.node) ownInner) ownOuter
                              (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders) ||
                             checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.canonEffectSpec (sp.links.at ci.node) (PolyCalls.widenPublicNonKeep (conf.at ci.node) ownInner)) ownOuter
                              (maybeOwn := PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders)) = true)) ∨
                        ∀ (PrivE Extra : Nat → Prop), (∀ loc, PrivE loc → loc < ε.heap.length) →
                          (∀ loc, Extra loc → ε.heap.length ≤ loc) →
                          (∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf L d j)) →
                          noLeak_in (fun loc => PrivE loc ∨ ((hst.owned loc ∨ Extra loc) ∧ loc < s.h.length))) →
                      (∃ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter) →
                      ownInner.OwnStep modLoc ρ s.h owned_m owned_n h_a h_b noLeak_in →
                      sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                        ε.heap owned_a (fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
                        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                    intro sp hsp ownInner h_a h_b owned_a owned_m owned_n modLoc noLeak_in hst hlt_a hsub_a hold_a hmod_eq
                      hlen_sa _ hcoe_fn hnl_or ⟨ownOuter, hown_out_map⟩ hown_step
                    obtain ⟨hsc_in, hlen_in, hmod_in, hkeep_in, hmono_in, hnew_in, hdef_in, hcl_in⟩ := hown_step
                    have hcoe := hcoe_fn ownOuter hown_out_map
                    have hown_same_out : ownOuter.Same (CallEffects.WorldPreds.ofWorld W₀) ρ ε.heap s.h :=
                      effectSpec_same_of_noHeap (PolyCalls.mapSelfOwn_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (CallEffects.WorldPreds.ofWorld W₀) ρ hm₀
                    have ⟨hd_oo_eq, hm_oo_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hown_out_map
                    have hdirect_sp : ∀ mh, conf.modHolders = some mh → ∀ e, e < inputs.length → e ∉ mh →
                        ModuleOwnership.DirectOldPublic W₀ ε.heap (envOf L d e) := by
                      intro mh hmh
                      have hpe_mh : ModuleOwnership.PublicEntryHolds (some mh) inputs.length (envOf L d) W₀ ε.heap := by
                        rw [← hmh]; exact hpubEntry sp hsp
                      exact (ModuleOwnership.oldPublic_of_entryPublic hok₀ hpe_mh).2
                    have hmaybe_snd := fun (R : EffectRegion) (ch : Change)
                        (hmb : PolyCalls.isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders R ch = true) =>
                      PolyCalls.isMaybeOwnedCovered_sound (modLoc := CallEffects.WorldPreds.ofWorld s.W) (h₁ := s.h)
                        hst.links hst.ownedGe hdirect_sp hmb
                    obtain ⟨hown_le_at, hown_keep_at, hown_nomod⟩ := checkOwnEmbed_canon_sound s.ok hρ hm₀ hroles hcf
                      (fun loc hp => hst.privSub loc hp) hold hst.links
                      (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                      hown_same_out (hwl ▸ hcoe) (by intro _ h; cases h)
                      (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                      (fun R ch hmb loc hlt0 hRm => by
                        have h1 := (hmaybe_snd R ch hmb).1 loc hlt0 hRm
                        have henv : (if sp.receiverless = true then fun pos => match pos with | 0 => Tm.undef | i + 1 => envOf L d i else envOf L d) =
                            Target.selfCallEnv sp.receiverless L d := by
                          funext x; cases sp.receiverless <;> cases x <;> rfl
                        rw [← henv]; exact h1)
                      (fun R ch hmb loc hge _ hno => (hmaybe_snd R ch hmb).2 loc hge hno)
                    have hown_le : ∀ loc, loc < ε.heap.length →
                        (ownInner.bnd modLoc ρ s.h loc).le
                          (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                      intro loc hlt0
                      rw [effectSpec_bnd_modLoc_congr (hmod_eq loc (Nat.lt_of_lt_of_le hlt0 hm₀))]
                      exact hown_le_at loc hlt0
                    refine ⟨hsc_in, hlen_in, ?_, ?_, fun _ => .inl,
                      fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
                    · intro loc v hlt0 hva
                      obtain ⟨v', hvb, hch2⟩ := hmod_in loc v (Nat.lt_of_lt_of_le hlt0 hm₀) hva
                      exact ⟨v', hvb, Change.Holds.trans hm₀ (Change.Holds.refl _ _ _) (hch2.mono (hown_le loc hlt0))⟩
                    · intro loc hlta hk0 hd_sp hm_sp hno_a
                      obtain ⟨hd_in, hm_in⟩ := hown_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                      have hno1 : ¬ hst.owned loc := fun ho => hno_a (hsub_a loc (.inl ho))
                      have hno2 : ¬ owned_m loc := fun ho => hno_a (hsub_a loc (.inr ho))
                      apply hkeep_in loc hlta _ hd_in hm_in hno2
                      intro hlt1
                      rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
                      by_cases hlt0 : loc < ε.heap.length
                      · have hle := hown_le_at loc hlt0
                        rw [hk0 hlt0] at hle
                        cases hb : ownInner.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
                      · exact hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 hno1 (.inl (hm_oo_eq.trans hm_sp))
                    · intro hd_sp hm_sp loc hge hlt
                      obtain ⟨hd_in, hm_in⟩ := hown_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                      exact .inr ⟨hdef_in hd_in hm_in loc hge hlt, hge, hlt⟩
                    · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_a
                      rcases hnl_or with hnc_sp | ⟨honly, hcoe_w_fn⟩ | hnl_fn
                      · rw [hnc_sp] at hnl1; cases hnl1.1
                      · -- `specOnlyPublicOrPriv`: every `m < h_a.length` outside `PrivE ∨ owned_a ∨ Extra` is unchanged
                        obtain ⟨hown_w_le_at, _, _⟩ := checkOwnEmbed_canon_sound s.ok hρ hm₀ hroles hcf
                          (fun loc hp => hst.privSub loc hp) hold hst.links
                          (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                          hown_same_out (hwl ▸ hcoe_w_fn ownOuter hown_out_map) (by intro _ h; cases h)
                          (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                          (fun R ch hmb loc hlt0 hRm => by
                            have h1 := (hmaybe_snd R ch hmb).1 loc hlt0 hRm
                            have henv : (if sp.receiverless = true then fun pos => match pos with | 0 => Tm.undef | i + 1 => envOf L d i else envOf L d) =
                                Target.selfCallEnv sp.receiverless L d := by
                              funext x; cases sp.receiverless <;> cases x <;> rfl
                            rw [← henv]; exact h1)
                          (fun R ch hmb loc hge _ hno => (hmaybe_snd R ch hmb).2 loc hge hno)
                        have ⟨hd_in, hm_in⟩ : ownInner.dflt = .keep ∧ ownInner.hasModState = false := by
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
                        intro m hltb hnpb v hvb x hx l hdl hpl
                        have hlt_a : m < h_a.length := by
                          by_cases h : m < h_a.length
                          · exact h
                          · exact absurd (.inr (.inl (.inr ⟨hdef_in hd_in hm_in m (Nat.le_of_not_lt h) hltb, Nat.le_of_not_lt h, hltb⟩))) hnpb
                        have hno_a : ¬ owned_a m := fun h => hnpb (.inr (.inl (.inl h)))
                        have hno_m : ¬ owned_m m := fun h => hno_a (hsub_a m (.inr h))
                        have heq_m : h_b[m]? = h_a[m]? := by
                          apply hkeep_in m hlt_a _ hd_in hm_in hno_m
                          intro hlt1
                          exact specOnlyPublicOrPriv_keep hcf_of hcf_oa
                            (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp))) hold hroles
                            honly hown_w_le_at hPcov (.inr rfl) (fun h => hnpb (.inl h)) hno_a
                        rw [heq_m] at hvb
                        have hl_lt_a : l < h_a.length := hsc_in m hlt_a v hvb x hx l hdl
                        have hpl_a : PrivE l ∨ owned_a l ∨ Extra l := by
                          rcases hpl with h | (h | ⟨_, hgea, _⟩) | h
                          · exact .inl h
                          · exact .inr (.inl h)
                          · omega
                          · exact .inr (.inr h)
                        exact hcl_a m hlt_a (fun h => h.elim (fun a => hnpb (.inl a))
                          (fun h => h.elim (fun a => hnpb (.inr (.inl (.inl a)))) (fun a => hnpb (.inr (.inr a)))))
                          v hvb x hx l hdl hpl_a
                      · let Priv' : Nat → Prop := fun loc => PrivE loc ∨ ((hst.owned loc ∨ Extra loc) ∧ loc < s.h.length)
                        let Extra' : Nat → Prop := fun loc => (owned_a loc ∨ Extra loc) ∧ s.h.length ≤ loc
                        have hPlt' : ∀ loc, Priv' loc → loc < s.h.length := fun loc hp =>
                          hp.elim (fun h => Nat.lt_of_lt_of_le (hPlt loc h) hm₀) (fun h => h.2)
                        have hEge' : ∀ loc, Extra' loc → s.h.length ≤ loc ∧ loc < h_a.length := fun loc ⟨hmo, hge⟩ =>
                          ⟨hge, hmo.elim (hlt_a loc) (fun he => (hEge loc he).2)⟩
                        have hcov2 : ∀ loc, loc < s.h.length → ¬ Priv' loc → modLoc.modLoc loc = false →
                            (ownInner.bnd modLoc ρ s.h loc).le .scalar = true := by
                          intro loc hlt1 hnp hnc
                          rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
                          rw [(hmod_eq loc hlt1).1] at hnc
                          by_cases hlt0 : loc < ε.heap.length
                          · have hnc0 : isConfined W₀ loc = false := by
                              rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
                            exact change_le_trans_poly (hown_le_at loc hlt0) (hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0)
                          · rw [hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 (fun h => hnp (.inr ⟨.inl h, hlt1⟩)) (.inr hnc)]; rfl
                        have hnl2 := hnl_fn PrivE Extra hPlt (fun loc he => (hEge loc he).1) hnl1.2
                        have hiff : ∀ loc, (Priv' loc ∨ owned_m loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_a loc ∨ Extra loc) := by
                          intro loc; constructor
                          · rintro (hp | ho2 | ⟨hmo, _⟩)
                            · rcases hp with hp | ⟨ho1 | he, _⟩
                              · exact .inl hp
                              · exact .inr (.inl (hsub_a loc (.inl ho1)))
                              · exact .inr (.inr he)
                            · exact .inr (.inl (hsub_a loc (.inr ho2)))
                            · exact hmo.elim (fun hm => .inr (.inl hm)) (fun he => .inr (.inr he))
                          · rintro (hp | hm | he)
                            · exact .inl (.inl hp)
                            · by_cases hlt1 : loc < s.h.length
                              · exact .inl (.inr ⟨.inl (hold_a loc hlt1 hm), hlt1⟩)
                              · exact .inr (.inr ⟨.inl hm, Nat.le_of_not_lt hlt1⟩)
                            · by_cases hlt1 : loc < s.h.length
                              · exact .inl (.inr ⟨.inr he, hlt1⟩)
                              · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlt1⟩)
                        have hcl_a' : CallEffects.ClosedOutRef h_a (fun loc => Priv' loc ∨ owned_m loc ∨ Extra' loc) :=
                          fun a ha hnp u hu y hy b hdb hp =>
                            hcl_a a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
                        have hcl_b' := hcl_in Priv' Extra' hPlt' hEge' hcov2 hnl2 hcl_a'
                        have hiff2 : ∀ loc, (Priv' loc ∨ owned_n loc ∨ Extra' loc) ↔
                            (PrivE loc ∨ (owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length)) ∨ Extra loc) := by
                          intro loc; constructor
                          · rintro (hp | hon | he)
                            · rcases (hiff loc).mp (.inl hp) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (.inl a))
                              · exact .inr (.inr a)
                            · rcases hnew_in loc hon with hom | hnew
                              · exact .inr (.inl (.inl (hsub_a loc (.inr hom))))
                              · exact .inr (.inl (.inr ⟨hon, hnew⟩))
                            · rcases (hiff loc).mp (.inr (.inr he)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (.inl a))
                              · exact .inr (.inr a)
                          · rintro (hp | (ha | ⟨hon, _⟩) | he)
                            · rcases (hiff loc).mpr (.inl hp) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                            · rcases (hiff loc).mpr (.inr (.inl ha)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                            · exact .inr (.inl hon)
                            · rcases (hiff loc).mpr (.inr (.inr he)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                        intro m hltb hnpb v hvb x hx l hdl hpl
                        exact hcl_b' m hltb (fun h => hnpb ((hiff2 m).mp h)) v hvb x hx l hdl ((hiff2 l).mpr hpl)
                  -- Helper: embed a `.joinInline` wrapper's `InterleavedAt` into `totalSpec` and `SelfPoly`
                  have hJoin_embed : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {outerVar : Nat} {extra B_out B_outAt : EffectSpec} {orig : PolyCalls.ClosureOrigin} {capCbIdx : Nat}
                      {h_a h_b : Heap} {modLoc : CallEffects.WorldPreds} {owned_w owned_a owned_m : Nat → Prop},
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      sp.pe.bounds[outerVar]? = some B_out →
                      mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                      combineSpecs extra B_outAt ∈ varSpecs →
                      specReadsNoHeap extra = true →
                      extra.dflt = .keep →
                      B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false →
                      (∀ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter →
                        checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) extra ownOuter = true) →
                      ((sp.pe.ownConfined = false ∨
                        (PolyCalls.specOnlyPublicOrPriv (conf.at ci.node) extra = true ∧
                          ∀ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter →
                            checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) (PolyCalls.widenPublicNonKeep (conf.at ci.node) extra) ownOuter = true)) ∨
                        orig.capSlots.zipIdx.all (fun (cs, ci_idx) =>
                          ci_idx == capCbIdx || PolyCalls.isInertTy G (c.context.getD cs []) ||
                          (sp.links.at ci.node).links.any fun (s', op) =>
                            s' == cs && PolyCalls.isOwnCaptureSlot sp inputs.length op) = true) →
                      (∀ cs ∈ orig.capSlots, cs < c.context.length) →
                      (∃ ownOuter, PolyCalls.mapSelfOwn sp ci.node = some ownOuter) →
                      (∀ m, m < s.h.length → modLoc.modLoc m = isConfined s.W m ∧ modLoc.fieldLoc m = isFieldLoc s.W m) →
                      totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_a →
                      (∀ loc, owned_a loc → ε.heap.length ≤ loc) →
                      (∀ loc, owned_a loc → loc < h_a.length) →
                      (∀ loc, hst.owned loc ∨ owned_m loc → owned_a loc) →
                      (∀ loc, loc < s.h.length → owned_a loc → hst.owned loc) →
                      CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                        (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                        (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                        owned_a h_a →
                      (∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h_a) →
                      {I_w : Val → List Val → Heap → Heap → Prop} →
                      (∀ r a h1 h2, I_w r a h1 h2 → (hsp ▸ sctx).I_outer outerVar r a h1 h2 ∧ h1.length ≤ h2.length) →
                      CallEffects.InterleavedAt extra (fun _ => I_w) 1
                        modLoc ρ h_a (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i])) owned_w h_b →
                      totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b ∧
                      ∃ owned',
                        (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
                        (∀ loc, owned' loc → loc < h_b.length) ∧
                        (∀ loc, hst.owned loc ∨ owned_m loc ∨ owned_w loc → owned' loc) ∧
                        (∀ loc, loc < s.h.length → owned' loc → hst.owned loc) ∧
                        CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                          (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                          owned' h_b ∧
                        (∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h_b) := by
                    intro sp hsp outerVar extra B_out B_outAt orig capCbIdx h_a h_b modLoc owned_w owned_a owned_m hst
                      hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod hcoe_e hnl_e hcaps_lt hown_ex hmod_eq
                      htot_a hge_a hlt_a hsub_a hold_a hint_a hsame_a I_w hIw hwrap
                    have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
                    have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
                    have hps_sp : sp.pe.bounds.all (fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at ci.node).publicSlots.contains x)) = true := by
                      change sp.pe.bounds.all _ = true
                      have h := hpres_same; rw [hsp] at h; exact h
                    induction hwrap with
                    | refl =>
                      exact ⟨htot_a, owned_a, hge_a, hlt_a, fun loc h => h.elim (fun h1 => hsub_a loc (.inl h1))
                        (fun h => h.elim (fun h2 => hsub_a loc (.inr h2)) False.elim), hold_a, hint_a, hsame_a⟩
                    | @ownStep owned_w1 owned_w2 h_1 h_2 h12 hown_w ih =>
                      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
                      obtain ⟨hsc_w, hlen_w, hmod_w, hkeep_w, hmono_w, hnew_w, hdef_w, hcl_w⟩ := hown_w
                      have htot_2 : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_2 := by
                        refine ⟨Nat.le_trans htot_1.1 hlen_w, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hmod_w loc v₁ (Nat.lt_of_lt_of_le hlt0 htot_a.1) hv₁
                        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
                            (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt0] at hch₂
                        have hle1 : (extra.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le
                            ((combineSpecs extra B_outAt).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc) = true :=
                          combineSpecs_bnd_ge_left extra B_outAt (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc
                        have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hcomb_mem
                        exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
                      obtain ⟨ownOuter, hown_out_map⟩ := hown_ex
                      have hcoe := hcoe_e ownOuter hown_out_map
                      have hown_same_out : ownOuter.Same (CallEffects.WorldPreds.ofWorld W₀) ρ ε.heap s.h :=
                        effectSpec_same_of_noHeap (PolyCalls.mapSelfOwn_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (CallEffects.WorldPreds.ofWorld W₀) ρ hm₀
                      have ⟨hd_oo_eq, hm_oo_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hown_out_map
                      obtain ⟨he_le_at, he_keep_at, he_nomod⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                        (fun loc hp => hst.privSub loc hp) hold
                        (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                        hown_same_out (hwl ▸ hcoe) (by intro _ h; cases h)
                        (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                      have he_le : ∀ loc, loc < ε.heap.length →
                          (extra.bnd modLoc ρ h_a loc).le
                            (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                        intro loc hlt0
                        have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt0 hm₀
                        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                            (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt_s]
                        exact he_le_at loc hlt0
                      let owned_2 : Nat → Prop := fun loc => owned_1 loc ∨ (owned_w2 loc ∧ h_1.length ≤ loc ∧ loc < h_2.length)
                      have hown_step_outer : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                          ε.heap owned_1 owned_2 h_1 h_2
                          (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                        refine ⟨hsc_w, hlen_w, ?_, ?_, fun _ => .inl,
                          fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
                        · intro loc v hlt0 hva
                          obtain ⟨v', hvb, hch2⟩ := hmod_w loc v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt0 hm₀) htot_a.1) hva
                          exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans hm₀ htot_a.1)
                            (Change.Holds.refl _ _ _) (hch2.mono (he_le loc hlt0))⟩
                        · intro loc hlt1 hk0 hd_sp hm_sp hno1
                          obtain ⟨hd_e, hm_e⟩ := he_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                          have hno_w : ¬ owned_w1 loc := fun hw => hno1 (hsub_1 loc (.inr (.inr hw)))
                          apply hkeep_w loc hlt1 _ hd_e hm_e hno_w
                          intro hlt_a
                          by_cases hlt_s : loc < s.h.length
                          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt_s]
                            by_cases hlt0 : loc < ε.heap.length
                            · have hle := he_le_at loc hlt0
                              rw [hk0 hlt0] at hle
                              cases hb : extra.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc <;>
                                simp [hb, Change.le, Change.rank] at hle ⊢
                            · exact he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s (fun ho => hno1 (hsub_1 loc (.inl ho))) (.inl (hm_oo_eq.trans hm_sp))
                          · exact spec_keep_ge_of_noMod s.ok hρ hextraNh hd_e hm_e (Nat.le_of_not_lt hlt_s)
                        · intro hd_sp hm_sp loc hge hlt
                          obtain ⟨hd_e, hm_e⟩ := he_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                          exact .inr ⟨hdef_w hd_e hm_e loc hge hlt, hge, hlt⟩
                        · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_1
                          rcases hnl_e with (hnc_sp | ⟨honly, hcoe_ew_fn⟩) | hcaps_ok
                          · rw [hnc_sp] at hnl1; cases hnl1.1
                          · have ⟨he_w_le_at, _, _⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                              (fun loc hp => hst.privSub loc hp) hold
                              (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                              hown_same_out (hwl ▸ hcoe_ew_fn ownOuter hown_out_map) (by intro _ h; cases h)
                              (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                            have ⟨hd_e, hm_e⟩ : extra.dflt = .keep ∧ extra.hasModState = false := by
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
                            intro m hlt2 hnp2 v hv2 x hx l hdl hpl
                            have hlt_1 : m < h_1.length := by
                              by_cases h : m < h_1.length
                              · exact h
                              · exact absurd (.inr (.inl (.inr ⟨hdef_w hd_e hm_e m (Nat.le_of_not_lt h) hlt2, Nat.le_of_not_lt h, hlt2⟩))) hnp2
                            have hno1 : ¬ owned_1 m := fun h => hnp2 (.inr (.inl (.inl h)))
                            have hno_w : ¬ owned_w1 m := fun h => hno1 (hsub_1 m (.inr (.inr h)))
                            have heq_m : h_2[m]? = h_1[m]? := by
                              apply hkeep_w m hlt_1 _ hd_e hm_e hno_w
                              intro _
                              exact specOnlyPublicOrPriv_keep hcf_of hcf_oa
                                (fun loc hp => hsub_1 loc (.inl (hst.privSub loc hp))) hold hroles
                                honly he_w_le_at hPcov (.inl hextraNh) (fun h => hnp2 (.inl h)) hno1
                            rw [heq_m] at hv2
                            have hl_lt_1 : l < h_1.length := hsc_w m hlt_1 v hv2 x hx l hdl
                            have hpl_1 : PrivE l ∨ owned_1 l ∨ Extra l := by
                              rcases hpl with h | (h | ⟨_, hge1, _⟩) | h
                              · exact .inl h
                              · exact .inr (.inl h)
                              · omega
                              · exact .inr (.inr h)
                            exact hcl_1 m hlt_1 (fun h => h.elim (fun a => hnp2 (.inl a))
                              (fun h => h.elim (fun a => hnp2 (.inr (.inl (.inl a)))) (fun a => hnp2 (.inr (.inr a)))))
                              v hv2 x hx l hdl hpl_1
                          · let Priv' : Nat → Prop := fun loc =>
                              PrivE loc ∨ ((owned_1 loc ∨ Extra loc) ∧ loc < h_a.length)
                            let Extra' : Nat → Prop := fun loc =>
                              (owned_1 loc ∨ Extra loc) ∧ h_a.length ≤ loc
                            have hPlt' : ∀ loc, Priv' loc → loc < h_a.length := fun loc hp =>
                              hp.elim (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hPlt loc h) hm₀) htot_a.1) (fun h => h.2)
                            have hEge' : ∀ loc, Extra' loc → h_a.length ≤ loc ∧ loc < h_1.length := fun loc ⟨hmo, hge⟩ =>
                              ⟨hge, hmo.elim (hlt_1 loc) (fun he => (hEge loc he).2)⟩
                            have hcov' : ∀ loc, loc < h_a.length → ¬ Priv' loc → modLoc.modLoc loc = false →
                                (extra.bnd modLoc ρ h_a loc).le .scalar = true := by
                              intro loc hlta hnp hnc
                              by_cases hlt_s : loc < s.h.length
                              · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                    (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt_s]
                                rw [(hmod_eq loc hlt_s).1] at hnc
                                by_cases hlt0 : loc < ε.heap.length
                                · have hnc0 : isConfined W₀ loc = false := by
                                    rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
                                  exact change_le_trans_poly (he_le_at loc hlt0) (hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0)
                                · rw [he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s
                                    (fun ho => hnp (.inr ⟨.inl (hsub_1 loc (.inl ho)), hlta⟩)) (.inr hnc)]; rfl
                              · have hd_e : extra.dflt = .keep := hextraDflt
                                have hcov_nil : extra.cov modLoc ρ h_a loc = [] := by
                                  simp only [EffectSpec.cov, List.map_eq_nil_iff, List.filter_eq_nil_iff]
                                  intro ⟨R, c⟩ hmem
                                  have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c) hmem
                                  cases R with
                                  | modState => simp [EffectRegion.mem, hnc]
                                  | fields => simp [regionReadsNoHeap] at hnhR
                                  | base r =>
                                    simp only [EffectRegion.mem]
                                    cases hr : r.mem ρ h_a loc with
                                    | false => simp
                                    | true =>
                                      have hr_s : r.mem ρ s.h loc = true := by
                                        have := regionMem_of_noHeap (R := .base r) hnhR modLoc ρ s.h h_a loc
                                        simpa [EffectRegion.mem, hr] using this.symm
                                      have hlt := regionReadsNoHeap_lt (modLoc := modLoc) s.ok hρ hnhR (by simp) hr_s
                                      omega
                                  | reach _ _ => simp [regionReadsNoHeap] at hnhR
                                simp [EffectSpec.bnd, hcov_nil, hd_e]; rfl
                            have hnl' : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
                                CallEffects.NoPrivRef Priv' (ρ orig.capSlots[i]) := by
                              intro i hi hne
                              have hmem_zi : (orig.capSlots[i], i) ∈ orig.capSlots.zipIdx := by
                                rw [List.mem_iff_getElem]
                                exact ⟨i, by simp [hi], by simp⟩
                              have hc1 := List.all_eq_true.mp hcaps_ok (orig.capSlots[i], i) hmem_zi
                              simp only [Bool.or_eq_true, beq_iff_eq] at hc1
                              rcases hc1 with (heq_ci | hinert) | hlink
                              · exact absurd heq_ci hne
                              · have hcs_lt := hcaps_lt orig.capSlots[i] (List.getElem_mem hi)
                                have hty := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hcs_lt)
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcs_lt, Option.getD_some] at hinert
                                have hinert_lc : LocalConfinement.inertTy G (c.context[orig.capSlots[i]]'hcs_lt) = true := by
                                  have hcl : ∀ cl : PositiveNormalization.Clause (List ι),
                                      PolyCalls.isInertClause cl = LocalConfinement.inertClause cl := by
                                    intro cl; cases cl <;> rfl
                                  simpa [PolyCalls.isInertTy, LocalConfinement.inertTy, hcl] using hinert
                                have hval_eq : ρ orig.capSlots[i] = ρm orig.capSlots[i] := by
                                  cases hcs_b : S.contains orig.capSlots[i] with
                                  | false => exact (ScopedCallbacks.maskScoped_not_mem hcs_b).symm
                                  | true =>
                                    have hcs_m : orig.capSlots[i] ∈ g.scopedSlots.at ci.node := List.contains_iff_mem.mp hcs_b
                                    have hty' : meaning G (c.context[orig.capSlots[i]]'hcs_lt) s.n s.W
                                        (ScopedCallbacks.maskVal (ρ orig.capSlots[i])) := by
                                      simpa [ρm, ScopedCallbacks.maskScoped, hcs_m] using hty
                                    simpa [ρm, S, ScopedCallbacks.maskScoped, hcs_m] using
                                      (ScopedCallbacks.inertTy_maskVal hinert_lc hty').2
                                rw [hval_eq]
                                exact PolyCalls.isInertTy_noPrivRef hinert hty Priv'
                              · obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hlink
                                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                obtain ⟨heq_s, hop_own⟩ := hcond
                                rw [← heq_s, hst.links.1 s' op hmem]
                                refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ ε.heap.length ≤ loc) (fun loc hl => ?_)
                                  (noPrivRef_union (hnl1.2 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
                                rcases hl with hp | ⟨ho | he, _⟩
                                · exact .inl hp
                                · exact .inr (hge_1 loc ho)
                                · exact .inr (hEge loc he).1
                            have hiff : ∀ loc, (Priv' loc ∨ owned_w1 loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_1 loc ∨ Extra loc) := by
                              intro loc; constructor
                              · rintro (hp | hw | ⟨hmo, _⟩)
                                · rcases hp with hp | ⟨ho | he, _⟩
                                  · exact .inl hp
                                  · exact .inr (.inl ho)
                                  · exact .inr (.inr he)
                                · exact .inr (.inl (hsub_1 loc (.inr (.inr hw))))
                                · exact hmo.elim (fun ho => .inr (.inl ho)) (fun he => .inr (.inr he))
                              · rintro (hp | ho | he)
                                · exact .inl (.inl hp)
                                · by_cases hlta : loc < h_a.length
                                  · exact .inl (.inr ⟨.inl ho, hlta⟩)
                                  · exact .inr (.inr ⟨.inl ho, Nat.le_of_not_lt hlta⟩)
                                · by_cases hlta : loc < h_a.length
                                  · exact .inl (.inr ⟨.inr he, hlta⟩)
                                  · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlta⟩)
                            have hcl_1' : CallEffects.ClosedOutRef h_1 (fun loc => Priv' loc ∨ owned_w1 loc ∨ Extra' loc) :=
                              fun a ha hnp u hu y hy b hdb hp =>
                                hcl_1 a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
                            have hcl_2' := hcl_w Priv' Extra' hPlt' hEge' hcov' hnl' hcl_1'
                            have hiff2 : ∀ loc, (Priv' loc ∨ owned_w2 loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_2 loc ∨ Extra loc) := by
                              intro loc; constructor
                              · rintro (hp | hw2 | he)
                                · rcases (hiff loc).mp (.inl hp) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (.inl a))
                                  · exact .inr (.inr a)
                                · rcases hnew_w loc hw2 with hw1 | hnew
                                  · exact .inr (.inl (.inl (hsub_1 loc (.inr (.inr hw1)))))
                                  · exact .inr (.inl (.inr ⟨hw2, hnew⟩))
                                · rcases (hiff loc).mp (.inr (.inr he)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (.inl a))
                                  · exact .inr (.inr a)
                              · rintro (hp | (ho1 | ⟨hw2, _⟩) | he)
                                · rcases (hiff loc).mpr (.inl hp) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                                · rcases (hiff loc).mpr (.inr (.inl ho1)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                                · exact .inr (.inl hw2)
                                · rcases (hiff loc).mpr (.inr (.inr he)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                            intro m hlt2 hnp2 v hv2 x hx l hdl hpl
                            exact hcl_2' m hlt2 (fun h => hnp2 ((hiff2 m).mp h)) v hv2 x hx l hdl ((hiff2 l).mpr hpl)
                      refine ⟨htot_2, owned_2,
                        ?_, ?_, ?_, ?_, .ownStep hint_1 hown_step_outer,
                        boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hps_sp htot_2⟩
                      · intro loc h; rcases h with h1 | ⟨_, hge1, _⟩
                        · exact hge_1 loc h1
                        · exact Nat.le_trans hm₀ (Nat.le_trans htot_1.1 hge1)
                      · intro loc h; rcases h with h1 | ⟨_, _, hlt2⟩
                        · exact Nat.lt_of_lt_of_le (hlt_1 loc h1) hlen_w
                        · exact hlt2
                      · intro loc h; rcases h with ho | hm | hw2
                        · exact .inl (hsub_1 loc (.inl ho))
                        · exact .inl (hsub_1 loc (.inr (.inl hm)))
                        · rcases hnew_w loc hw2 with hw1 | hnew
                          · exact .inl (hsub_1 loc (.inr (.inr hw1)))
                          · exact .inr ⟨hw2, hnew⟩
                      · intro loc hlt_s h; rcases h with h1 | ⟨_, hge1, _⟩
                        · exact hold_1 loc hlt_s h1
                        · exact absurd hlt_s (Nat.not_lt.mpr (Nat.le_trans htot_1.1 hge1))
                    | @cbStep owned_w1 _ r_cb args_cb h_1 h_2 _ _ hI_w ih =>
                      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
                      have hIw' := hIw r_cb args_cb h_1 h_2 hI_w
                      have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_cb args_cb h_1 h_2
                        ⟨owned_1, hint_1⟩ (hsame_1 B_out hB_out_mem) hIw'.1
                      have hB_same_s1 := hB_outAt_same hsp hB_out_mem hB_outAt htot_1
                      have htot_2 : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_2 := by
                        refine ⟨Nat.le_trans htot_1.1 hIw'.2, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
                        rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                        have hmod_ind : B_outAt.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h_1 loc = B_outAt.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h_1 loc := by
                          unfold EffectSpec.bnd; congr 1
                          simp only [EffectSpec.cov]; congr 1
                          apply List.filter_congr; intro ⟨R, c⟩ hmem
                          cases R with
                          | modState =>
                            have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                              List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                            rw [this] at hB_noMod; cases hB_noMod
                          | fields =>
                            have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                              List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
                            rw [this] at hB_noMod; cases hB_noMod
                          | base _ | reach _ _ => rfl
                        rw [hmod_ind, hB_same_s1.2 loc hlt0] at hch₂
                        have hle1 : (B_outAt.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le
                            ((combineSpecs extra B_outAt).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc) = true :=
                          combineSpecs_bnd_ge_right extra B_outAt (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc
                        have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hcomb_mem
                        exact ⟨v₂, hv₂, Change.Holds.trans htot_1.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
                      exact ⟨htot_2, owned_1, hge_1, fun loc ho => Nat.lt_of_lt_of_le (hlt_1 loc ho) hIw'.2,
                        hsub_1, hold_1, .cbStep hint_1 hout_lt hIw'.1,
                        boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hps_sp htot_2⟩
                  -- 2. Every `I_inner` step satisfies `totalSpec` at `s.h` (for `l < s.h.length`)
                  -- and embeds into `SelfPoly` (when `g.selfPoly = some sp`)!
                  have hRun_props : ∀ {owned_in : Nat → Prop} {h₁ : Heap},
                      CallEffects.InterleavedAt calleePe.own I_inner calleePe.bounds.length
                        (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h
                        (calleePe.noLeakOf (ρ fnSlot)) owned_in h₁ →
                      totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₁ ∧
                      (∀ {sp} (hsp : g.selfPoly = some sp),
                         ∃ owned',
                           (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
                           (∀ loc, owned' loc → loc < h₁.length) ∧
                           (∀ loc, (hspSt hsp).owned loc ∨ owned_in loc → owned' loc) ∧
                           (∀ loc, loc < s.h.length → owned' loc → (hspSt hsp).owned loc) ∧
                           ((sp.isBeforeCb ci.node = true ∧
                             ci.insts.all (fun | .forwardVar .. | .joinInline .. => false | _ => true) = true) →
                             sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
                             ∀ loc, ε.heap.length ≤ loc → loc < h₁.length → owned' loc) ∧
                           CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                             (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                             (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' h₁ ∧
                           ∀ B ∈ sp.pe.bounds, B.Same (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h₁) := by
                    intro owned_in h₁ hrun
                    have hrun_at : CallEffects.InterleavedAt ownAtCaller I_inner calleePe.bounds.length
                        (CallEffects.WorldPreds.ofWorld s.W) ρ s.h (calleePe.noLeakOf (ρ fnSlot)) owned_in h₁ :=
                      interleavedAt_mapOwn_gen hown_dflt_eq hown_mod_eq hown_bnd_eq (fun _ h => h) hrun
                    clear hrun
                    induction hrun_at with
                    | refl =>
                      refine ⟨EffectSpec.holds_refl _ _ _ _, fun {sp} hsp => ?_⟩
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      refine ⟨hst.owned, hst.ownedGe, hst.ownedLt, fun _ h => h.elim id False.elim, fun _ _ ho => ho,
                        fun ⟨hb, _⟩ hd hm loc hge hlt => hst.beforeCb hb hd hm loc hge hlt, hst.interleaved, hst.boundsSame⟩
                    | @ownStep owned_m owned_n h_a h_b h12 hown_step ih =>
                      obtain ⟨htot_a, hsp_a⟩ := ih
                      have htot_b : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b := by
                        refine ⟨Nat.le_trans htot_a.1 hown_step.2.1, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hown_step.2.2.1 loc v₁ hlt0 hv₁
                        have hle := foldl_combineSpecs_ge_init ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc
                        exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ (hch₂.mono hle)⟩
                      refine ⟨htot_b, fun {sp} hsp => ?_⟩
                      have hownEmbed_sp := hownEmbed; simp only [hsp] at hownEmbed_sp
                      have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                      obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      cases hown_out_map : PolyCalls.mapSelfOwn sp ci.node with
                      | none => rw [hown_out_map] at hownEmbed_sp; cases hownEmbed_sp
                      | some ownOuter =>
                        rw [hown_out_map] at hownEmbed_sp
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hownEmbed_sp
                        obtain ⟨hcoe, hfn_or⟩ := hownEmbed_sp
                        have hown_step_outer := hEmbedOwnStep hsp hlt_a hsub_a hold_a
                          (fun _ _ => ⟨rfl, rfl⟩) htot_a.1 rfl
                          (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact Bool.or_eq_true_iff.mpr hcoe)
                          (hfn_or.elim (fun h1 => h1.elim .inl (fun ⟨h2, hw⟩ => .inr (.inl ⟨h2, fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact Bool.or_eq_true_iff.mpr hw⟩))) (fun hfn_cap => .inr (.inr fun PrivE Extra hPlt hEge hnl1 => by
                            obtain ⟨hcc_conf, hfn_cap⟩ := hfn_cap
                            simp only [CallEffects.PolyEffect.noLeakOf, hcc_conf, ↓reduceIte]
                            obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hfn_cap
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            obtain ⟨rfl, hop_own⟩ := hcond
                            rw [hst.links.1 s' op hmem]
                            refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ ε.heap.length ≤ loc) (fun loc hl => ?_)
                              (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
                            rcases hl with hp | ⟨ho | he, _⟩
                            · exact .inl hp
                            · exact .inr (hst.ownedGe loc ho)
                            · exact .inr (hEge loc he))))
                          ⟨ownOuter, hown_out_map⟩ hown_step
                        refine ⟨fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length),
                          ?_, ?_, ?_, ?_, ?_,
                          .ownStep hint_a hown_step_outer,
                          boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                        · intro loc h; rcases h with ha | ⟨_, hgea, _⟩
                          · exact hge_a loc ha
                          · exact Nat.le_trans hm₀ (Nat.le_trans htot_a.1 hgea)
                        · intro loc h; rcases h with ha | ⟨_, _, hltb⟩
                          · exact Nat.lt_of_lt_of_le (hlt_a loc ha) hown_step.2.1
                          · exact hltb
                        · intro loc h; rcases h with ho | hon
                          · exact .inl (hsub_a loc (.inl ho))
                          · rcases hown_step.2.2.2.2.2.1 loc hon with hom | hnew
                            · exact .inl (hsub_a loc (.inr hom))
                            · exact .inr ⟨hon, hnew⟩
                        · intro loc hlt1 h; rcases h with ha | ⟨_, hgea, _⟩
                          · exact hold_a loc hlt1 ha
                          · exact absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))
                        · intro hbef hd_sp hm_sp loc hge hltb
                          by_cases hlta : loc < h_a.length
                          · exact .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
                          · exact hown_step_outer.2.2.2.2.2.2.1 hd_sp hm_sp loc (Nat.le_of_not_lt hlta) hltb
                    | @cbStep owned_m k r_cb args_cb h_a h_b h12 hk hI ih =>
                      obtain ⟨htot_a, hsp_a⟩ := ih
                      have hk_lt : k < ci.insts.length := by rw [hlen_eq]; exact hk
                      obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[k]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                      obtain ⟨vs_k, hvs_k, hcv⟩ := hvs_get k ik hik
                      have hvs_mem : vs_k ∈ varSpecs := List.mem_of_getElem? hvs_k
                      dsimp only [I_inner] at hI
                      split at hI; · exact False.elim hI
                      rename_i hcbs_ne
                      obtain ⟨_, hI⟩ := hI
                      rw [hik] at hI
                      unfold checkCallInstVar at hcv
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                      obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                      cases ik with
                      | empty => exact False.elim hI
                      | closed spec cbSlot polyCodeIdx =>
                        obtain ⟨hsc_a, hlen_ab, ⟨modLoc, hmod_eq, hspec_ab⟩, hanch_ab⟩ := hI
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨pce, hpce, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | wrapper _ _ _ _ => rw [hpcek] at hcv; cases hcv
                        | closed codeSpec =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, horig, hcv⟩ := hcv
                            obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, hcbsOk⟩, ⟨⟨hmapCap, hspecNh⟩, hspecDflt⟩, hwithin⟩, hembedOk⟩ := hall
                            have htot_b : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b := by
                              refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
                              have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                              obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                              obtain ⟨v₂, hv₂, hch₂⟩ := hspec_ab.2 loc v₁ hv₁
                              rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
                                  (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt0] at hch₂
                              have hle := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hvs_mem
                              exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono hle)⟩
                            refine ⟨htot_b, fun {sp} hsp => ?_⟩
                            have hembed_sp := hembedOk; simp only [hsp] at hembed_sp
                            have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                            obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            cases hown_out_map : PolyCalls.mapSelfOwn sp ci.node with
                            | none => rw [hown_out_map] at hembed_sp; cases hembed_sp
                            | some ownOuter =>
                              rw [hown_out_map] at hembed_sp
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembed_sp
                              obtain ⟨hcoe_s, honly_s⟩ := hembed_sp
                              have hown_same_out : ownOuter.Same (CallEffects.WorldPreds.ofWorld W₀) ρ ε.heap s.h :=
                                effectSpec_same_of_noHeap (PolyCalls.mapSelfOwn_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (CallEffects.WorldPreds.ofWorld W₀) ρ hm₀
                              have ⟨hd_oo_eq, hm_oo_eq⟩ := PolyCalls.mapSelfOwn_dflt_hasModState hown_out_map
                              obtain ⟨hs_le_at, hs_keep_at, hs_nomod⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                                (fun loc hp => hst.privSub loc hp) hold
                                (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                                hown_same_out (hwl ▸ hcoe_s) (by intro _ h; cases h)
                                (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                              have hown_s : sp.pe.own.OwnStep (CallEffects.WorldPreds.ofWorld W₀) (Target.selfCallEnv sp.receiverless L d)
                                  ε.heap owned_a (fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
                                  (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                                refine ⟨hsc_a, hlen_ab, ?_, ?_, fun _ => .inl, fun _ h => h, fun _ _ _ hge hlt => .inr ⟨hge, hlt⟩, ?_⟩
                                · intro loc v hlt0 hva
                                  have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt0 hm₀
                                  obtain ⟨v', hvb, hch2⟩ := hspec_ab.2 loc v hva
                                  rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                      (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt_s] at hch2
                                  exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans hm₀ htot_a.1)
                                    (Change.Holds.refl _ _ _) (hch2.mono (hs_le_at loc hlt0))⟩
                                · intro loc hlta hk0 hd_sp hm_sp hno_a
                                  obtain ⟨_, hspec_nomod⟩ := hs_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                                  have hm_oo : ownOuter.hasModState = false := hm_oo_eq.trans hm_sp
                                  obtain ⟨v, hva⟩ : ∃ v, h_a[loc]? = some v := ⟨h_a[loc], List.getElem?_eq_getElem hlta⟩
                                  obtain ⟨v', hvb, hch⟩ := hspec_ab.2 loc v hva
                                  have hspec_k : spec.bnd modLoc ρ h_a loc = .keep := by
                                    by_cases hlt_s : loc < s.h.length
                                    · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                          (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld s.W) ρ htot_a.1).2 loc hlt_s]
                                      by_cases hlt0 : loc < ε.heap.length
                                      · have hle := hs_le_at loc hlt0
                                        rw [hk0 hlt0] at hle
                                        cases hb : spec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc <;>
                                          simp [hb, Change.le, Change.rank] at hle ⊢
                                      · exact hs_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s
                                          (fun ho => hno_a (hsub_a loc (.inl ho))) (.inl hm_oo)
                                    · exact spec_keep_ge_of_noMod s.ok hρ hspecNh hspecDflt hspec_nomod
                                        (Nat.le_of_not_lt hlt_s)
                                  rw [hspec_k] at hch; simp only [Change.Holds] at hch
                                  rw [hvb, hva, hch]
                                · intro PrivE Extra _ _ hPcov hnl1 hcl_a
                                  rcases honly_s with hnc_sp | ⟨honly_s, hcoe_sw⟩
                                  · rw [hnc_sp] at hnl1; cases hnl1.1
                                  have ⟨hs_w_le_at, _, _⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                                    (fun loc hp => hst.privSub loc hp) hold
                                    (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                                    hown_same_out (hwl ▸ hcoe_sw) (by intro _ h; cases h)
                                    (fun loc _ => PolyCalls.mapSelfOwn_bnd_le hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs) (CallEffects.WorldPreds.ofWorld W₀) ε.heap loc)
                                  intro m hltb hnpb v hvb x hx l hdl hpl
                                  have hlt_a : m < h_a.length := by
                                    by_cases h : m < h_a.length
                                    · exact h
                                    · exact absurd (.inr (.inl (.inr ⟨Nat.le_of_not_lt h, hltb⟩))) hnpb
                                  obtain ⟨v0, hva⟩ : ∃ v0, h_a[m]? = some v0 := ⟨h_a[m], List.getElem?_eq_getElem hlt_a⟩
                                  obtain ⟨v1, hvb1, hch⟩ := hspec_ab.2 m v0 hva
                                  have hspec_k : spec.bnd modLoc ρ h_a m = .keep :=
                                    specOnlyPublicOrPriv_keep hcf_of hcf_oa
                                      (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp))) hold hroles
                                      honly_s hs_w_le_at hPcov (.inl hspecNh)
                                      (fun h => hnpb (.inl h)) (fun h => hnpb (.inr (.inl (.inl h))))
                                  rw [hspec_k] at hch; simp only [Change.Holds] at hch
                                  have hv_eq : h_a[m]? = some v := by rw [hva, ← hch, ← hvb1, hvb]
                                  have hl_lt_a : l < h_a.length := hsc_a m hlt_a v hv_eq x hx l hdl
                                  have hpl_a : PrivE l ∨ owned_a l ∨ Extra l := by
                                    rcases hpl with h | (h | ⟨hgea, _⟩) | h
                                    · exact .inl h
                                    · exact .inr (.inl h)
                                    · omega
                                    · exact .inr (.inr h)
                                  exact hcl_a m hlt_a (fun h => h.elim (fun a => hnpb (.inl a))
                                    (fun h => h.elim (fun a => hnpb (.inr (.inl (.inl a)))) (fun a => hnpb (.inr (.inr a)))))
                                    v hv_eq x hx l hdl hpl_a
                              refine ⟨fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length), ?_, ?_, ?_, ?_, ?_,
                                .ownStep hint_a hown_s,
                                boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                              · intro loc h; rcases h with ha | ⟨hgea, _⟩
                                · exact hge_a loc ha
                                · exact Nat.le_trans hm₀ (Nat.le_trans htot_a.1 hgea)
                              · intro loc h; rcases h with ha | ⟨_, hltb⟩
                                · exact Nat.lt_of_lt_of_le (hlt_a loc ha) hlen_ab
                                · exact hltb
                              · intro loc h; exact .inl (hsub_a loc h)
                              · intro loc hlt1 h; rcases h with ha | ⟨hgea, _⟩
                                · exact hold_a loc hlt1 ha
                                · exact absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))
                              · intro hbef hd_sp hm_sp loc hge hltb
                                by_cases hlta : loc < h_a.length
                                · exact .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
                                · exact .inr ⟨Nat.le_of_not_lt hlta, hltb⟩
                      | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                        obtain ⟨sp, hsp, hI_out, hlen_ab⟩ := hI
                        have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                        obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                        let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                        dsimp only at hcv
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, hcv⟩ := hcv
                        obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                        have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
                        have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
                        have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_cb args_cb h_a h_b
                          ⟨owned_a, hint_a⟩ (hsame_a B_out hB_out_mem) hI_out
                        have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
                          have hne_list : calleePe.callbacks.filter (·.effectVar == k) ≠ [] := by
                            intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                          obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                          have hc1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall).2 cb0 hcb0
                          cases harg : argTms[cb0.param]? with
                          | none => rw [harg] at hc1; cases hc1
                          | some a =>
                            rw [harg] at hc1
                            cases a with
                            | var s' =>
                              simp only [Bool.and_eq_true] at hc1
                              have hcfb := hc1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb
                              exact hcfb.1.2.1
                            | _ => cases hc1
                        have hB_same_sa := hB_outAt_same hsp hB_out_mem hB_outAt htot_a
                        have htot_b : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b := by
                          refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
                          have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                          obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                          obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
                          rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                          have hmod_ind : B_outAt.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h_a loc = B_outAt.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h_a loc := by
                            unfold EffectSpec.bnd; congr 1
                            simp only [EffectSpec.cov]; congr 1
                            apply List.filter_congr; intro ⟨R, c⟩ hmem
                            cases R with
                            | modState =>
                              have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                              rw [this] at hB_noMod; cases hB_noMod
                            | fields =>
                              have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
                              rw [this] at hB_noMod; cases hB_noMod
                            | base _ | reach _ _ => rfl
                          rw [hmod_ind, hB_same_sa.2 loc hlt0] at hch₂
                          have hle := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hvs_mem
                          exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono hle)⟩
                        refine ⟨htot_b, fun {sp'} hsp' => ?_⟩
                        have hsp_eq : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst hsp_eq
                        refine ⟨owned_a, hge_a, fun loc ho => Nat.lt_of_lt_of_le (hlt_a loc ho) hlen_ab,
                          hsub_a, hold_a, fun ⟨_, hall'⟩ _ _ => ?_,
                          .cbStep hint_a hout_lt hI_out,
                          boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                        have := List.all_eq_true.mp hall' (.forwardVar outerVar cbLinkParam freshOwnedSlots) (List.mem_of_getElem? hik)
                        cases this
                      | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                        obtain ⟨sp, hsp, hsc_a, hlen_ab, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, hanch_ab⟩ := hI
                        have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                        obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                        let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                        dsimp only at hcv
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, pce, hpce, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | closed _ => rw [hpcek] at hcv; cases hcv
                        | wrapper codeExtra capCbIdx codeBound _ =>
                          have hcap_eq : capCbIdx = capCbIdx' := by
                            have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
                          subst hcap_eq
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
                            have horig_eq : orig = orig' := by
                              rw [horig'] at horig; cases horig; rfl
                            subst horig_eq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨hmapEx, hmapBd⟩, hextraNh⟩, hextraDflt⟩, hwithin⟩, hembedOk⟩, ⟨hfrExOk, hcbsOk⟩⟩ := hall
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
                              have hne_list : calleePe.callbacks.filter (·.effectVar == k) ≠ [] := by
                                intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                              obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                              have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                              simp only [Bool.and_eq_true] at hc1
                              have hcfb := hc1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb
                              exact hcfb.1.2.1
                            cases hown_out_map : PolyCalls.mapSelfOwn sp ci.node with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, hzip_cap⟩, _⟩, _⟩ := horigOk
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hmem_z : (orig.capSlots[i], pce.entry.captures[i]) ∈ orig.capSlots.zip pce.entry.captures := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨i, by simp; omega, by simp⟩
                                have hz := hzip_cap _ hmem_z
                                simp only [decide_eq_true_eq] at hz
                                exact hz.1
                              obtain ⟨htot_b, owned', hge', hlt', hsub', hold', hint', hsame'⟩ :=
                                hJoin_embed hsp hB_out hB_outAt hvs_mem hextraNh hextraDflt hB_noMod
                                  (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                  (hnl_e.elim (fun h1 => .inl (h1.elim .inl (fun ⟨h2, hw⟩ => .inr ⟨h2, fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hw⟩))) .inr)
                                  hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_eq
                                  htot_a hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap
                              refine ⟨htot_b, fun {sp'} hsp' => ?_⟩
                              have hsp_eq : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst hsp_eq
                              refine ⟨owned', hge', hlt', fun loc h => hsub' loc (h.elim .inl (fun hm => .inr (.inl hm))),
                                hold', fun ⟨_, hall'⟩ _ _ => ?_, hint', hsame'⟩
                              have := List.all_eq_true.mp hall' (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots) (List.mem_of_getElem? hik)
                              cases this
                  -- 3. `hanch_inner`: every callback in `calleePe.callbacks` is anchored
                  have hanch_inner : ∀ cb ∈ calleePe.callbacks,
                      CallEffects.Anchored (I_inner cb.effectVar)
                        (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1)) := by
                    intro cb hcb P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨_, _, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    obtain ⟨_, hI⟩ := hI
                    rw [hik] at hI
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, _, B_at, _, hcv⟩ := hcv
                    cases ik with
                    | empty => exact False.elim hI
                    | closed spec cbSlot polyCodeIdx =>
                      obtain ⟨_, _, _, hanch_ab⟩ := hI
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                      | closed codeSpec =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          have h1 := List.all_eq_true.mp hall.1.1.2 cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
                          rw [hcb_eq] at hPcb
                          exact hanch_ab P hPlt hcl hPcb hPr hPargs
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, _⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, _, B_outAt, _, es, hes, oArr, _, hcv⟩ := hcv
                      obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                      simp only [Bool.and_eq_true] at hall
                      have h1 := List.all_eq_true.mp hall.2 cb hcb_in_k
                      cases harg : argTms[cb.param]? with
                      | none => rw [harg] at h1; cases h1
                      | some a =>
                        rw [harg] at h1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = envOf L d es := by
                            rw [← callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1) (s := s')
                              (by simp [PolyCalls.callArgSlotOf, harg])]
                            exact hst.links.1 s' es hlink
                          rw [hcb_eq] at hPcb
                          have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                            simp only [Option.map_eq_some_iff] at hes
                            obtain ⟨⟨k', e'⟩, hfind, rfl⟩ := hes
                            have hpred := List.find?_some hfind
                            simp only [beq_iff_eq] at hpred; subst hpred
                            exact List.mem_of_find?_eq_some hfind
                          exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI_out
                        | _ => cases h1
                    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                      obtain ⟨sp, hsp, _, _, _, hanch_ab⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      obtain ⟨B_out, _, B_outAt, _, es, _, oArr, _, pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | closed _ => rw [hpcek] at hcv; cases hcv
                      | wrapper _ _ _ _ =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, outerCbSlot, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true] at hall
                          have h1 := List.all_eq_true.mp hall.2.2 cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
                          rw [hcb_eq] at hPcb
                          exact hanch_ab P hPlt hcl hPcb hPr hPargs
                  -- Helper: `ClosedOutRef h₁ (Priv ∨ owned_in)` when `anyFresh = true`
                  have hClosed_fresh : ∀ {owned_in : Nat → Prop} {h₁ : Heap},
                      (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true →
                      (calleePe.ownConfined && fnSlot < c.context.length && !(conf.at ci.node).holders.contains fnSlot &&
                        (ownAtCaller.dflt == .keep && ownAtCaller.entries.all fun (R, ch) =>
                          ch.le .scalar || R == .modState || PolyCalls.isPrivOwnedRegion (conf.at ci.node).owned (conf.at ci.node).ownedArr R)) = true →
                      CallEffects.InterleavedAt calleePe.own I_inner calleePe.bounds.length
                        (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h
                        (calleePe.noLeakOf (ρ fnSlot)) owned_in h₁ →
                      CallEffects.ClosedOutRef h₁ (fun l => Priv l ∨ owned_in l) := by
                    intro owned_in h₁ hany hfn_own hrun
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
                      List.all_eq_true, Bool.or_eq_true] at hfn_own
                    obtain ⟨⟨⟨hcc_conf, hfn_lt⟩, hfn_nh⟩, ⟨hown_dflt, hown_ents⟩⟩ := hfn_own
                    have hrun_at : CallEffects.InterleavedAt ownAtCaller I_inner calleePe.bounds.length
                        (CallEffects.WorldPreds.ofWorld s.W) ρ s.h (calleePe.noLeakOf (ρ fnSlot)) owned_in h₁ :=
                      interleavedAt_mapOwn_gen hown_dflt_eq hown_mod_eq hown_bnd_eq (fun _ h => h) hrun
                    have hcl0 : CallEffects.ClosedOutRef s.h Priv :=
                      (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals s.ok)).mpr hcf_cl
                    have hnl0 : calleePe.noLeakOf (ρ fnSlot) Priv := by
                      simp only [CallEffects.PolyEffect.noLeakOf, hcc_conf, ↓reduceIte]
                      have hnh' : fnSlot ∉ (conf.at ci.node).holders := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hfn_nh; cases hfn_nh
                      exact (PolyCalls.noPrivRef_iff_noPriv hfnV).mpr (hcf_hl fnSlot hfn_lt hnh')
                    have hcov0 : ∀ l, l < s.h.length → ¬ Priv l → isConfined s.W l = false →
                        (ownAtCaller.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l).le .scalar = true := by
                      intro l _ hnp hnc
                      have hall_s : ∀ c ∈ ownAtCaller.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l, c.le .scalar = true := by
                        intro c hc
                        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
                        obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
                        rcases hown_ents (R, c') hmem with (hle_s | rfl) | hpr
                        · exact hle_s
                        · simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hRm
                        · exact absurd (PolyCalls.privOwnedRegion_mem_priv hcf_of hcf_oa hpr hRm) hnp
                      unfold EffectSpec.bnd
                      cases hcv : ownAtCaller.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l with
                      | nil => rw [hown_dflt]; rfl
                      | cons c cs =>
                        exact maxChanges_le_of_all (fun x hx => hall_s x (by rw [hcv]; exact hx))
                    refine PolyCalls.InterleavedAt.closedOut_preserved (fun l hp => (hcf_bd l hp).2)
                      hcov0 hnl0 hcl0 hI_len (fun k' r_c args_c h_a h_b P hk' hPlt _ hPsub hcl_a hI => ?_) hrun_at
                    have hk'_lt : k' < ci.insts.length := by rw [hlen_eq]; exact hk'
                    obtain ⟨ik', hik'⟩ : ∃ ik', ci.insts[k']? = some ik' := ⟨_, List.getElem?_eq_getElem hk'_lt⟩
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    rename_i hcbs'_ne
                    obtain ⟨hinert', hI⟩ := hI
                    rw [hik'] at hI
                    -- Extract `freshAnchAll` for `(ik', k')`
                    have hfa_k : ((calleePe.callbacks.filter (·.effectVar == k')).all
                        (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                        match ik' with
                        | .empty => true
                        | .closed _ cbSlot _ =>
                            cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                        | .joinInline _ _ cbSlot _ _ =>
                            cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                        | .forwardVar _ cbLinkParam _ =>
                            cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam) = true := by
                      have hfa : (ci.insts.zipIdx.all fun x =>
                          (calleePe.callbacks.filter (·.effectVar == x.2)).isEmpty ||
                          ((calleePe.callbacks.filter (·.effectVar == x.2)).all
                              (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                            match x.1 with
                            | .empty => true
                            | .closed _ cbSlot _ =>
                                cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                            | .joinInline _ _ cbSlot _ _ =>
                                cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                            | .forwardVar _ cbLinkParam _ =>
                                cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam)) = true := by
                        rcases Bool.or_eq_true_iff.mp hfreshAnchAll with hno | hyes
                        · rw [Bool.not_eq_true'] at hno
                          obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
                          have hbad := List.any_eq_false.mp hno x hx
                          cases x <;> simp at hxp <;> simp [hxp] at hbad
                        · exact hyes
                      have hmem_z : (ik', k') ∈ ci.insts.zipIdx := by
                        rw [List.mem_iff_getElem]
                        exact ⟨k', by simp [hk'_lt], by
                          rw [List.getElem_zipIdx]
                          simp [(List.getElem?_eq_some_iff.mp hik').2]⟩
                      have h1 := List.all_eq_true.mp hfa (ik', k') hmem_z
                      rcases Bool.or_eq_true_iff.mp h1 with hemp | hok
                      · exact absurd hemp hcbs'_ne
                      · cases ik' <;> exact hok
                    simp only [Bool.and_eq_true] at hfa_k
                    obtain ⟨hPr, hPargs⟩ := hinert' hfa_k.1 P
                    have hslot_np : ∀ sl, (sl < c.context.length && !(conf.at ci.node).holders.contains sl) = true →
                        CallEffects.NoPrivRef P (ρ sl) := by
                      intro sl hsl
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsl
                      have hnh' : sl ∉ (conf.at ci.node).holders := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hsl; cases hsl.2
                      have hval_sl : isVal (ρ sl) = true := hval_lt sl hsl.1
                      exact noPrivRef_mono hPsub
                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_sl).mpr (hcf_hl sl hsl.1 hnh'))
                          (refsOk_noPrivRef_ge s.ok (hρ sl) (fun _ h => h)))
                    cases ik' with
                    | empty => exact False.elim hI
                    | closed spec cbSlot _ =>
                      exact hI.2.2.2 P hPlt hcl_a (hslot_np cbSlot hfa_k.2) hPr hPargs
                    | joinInline _ _ cbSlot _ _ =>
                      obtain ⟨_, _, _, _, _, hanch_ab⟩ := hI
                      exact hanch_ab P hPlt hcl_a (hslot_np cbSlot hfa_k.2) hPr hPargs
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, _⟩ := hI
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨_, _, hcv'⟩ := hvs_get k' _ hik'
                      unfold checkCallInstVar at hcv'
                      simp only [hsp, opt_some_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv'
                      obtain ⟨_, _, _, _, _, _, _, _, es, hes, _, _, hcv'⟩ := hcv'
                      obtain ⟨hall', _⟩ := opt_ite_some_none hcv'
                      have hne_list : calleePe.callbacks.filter (·.effectVar == k') ≠ [] := by
                        intro heq; rw [heq] at hcbs'_ne; exact hcbs'_ne rfl
                      obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                      have hc1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall').2 cb0 hcb0
                      cases harg : argTms[cb0.param]? with
                      | none => rw [harg] at hc1; cases hc1
                      | some a =>
                        rw [harg] at hc1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := hc1
                          have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                            simp only [Option.map_eq_some_iff] at hes
                            obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                            have hpred := List.find?_some hfind
                            simp only [beq_iff_eq] at hpred; subst hpred
                            exact List.mem_of_find?_eq_some hfind
                          have hnp_cb : CallEffects.NoPrivRef P (envOf L d es) := by
                            rw [← hst.links.1 s' es hlink]; exact hslot_np s' hfa_k.2
                          exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hnp_cb r_c args_c hPr hPargs h_a h_b hPlt hcl_a hI_out
                        | _ => cases hc1
                  -- 4. `hbound_inner`: every `I_inner` step satisfies `calleePe.bounds`
                  have hbound_inner : ∀ idx B, calleePe.bounds[idx]? = some B →
                      ∀ r_c args_c h₁ h₂,
                        CallEffects.Interleaved calleePe.own I_inner calleePe.bounds.length
                          (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁
                          (calleePe.noLeakOf (ρ fnSlot)) →
                        B.Same (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁ →
                        I_inner idx r_c args_c h₁ h₂ →
                        B.Holds (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) h₁ h₂ := by
                    intro idx B hB r_c args_c h₁ h₂ ⟨owned_1, hrun_1⟩ hBsame hI
                    have hidx_lt : idx < ci.insts.length := by
                      rw [hlen_eq]; exact (List.getElem?_eq_some_iff.mp hB).1
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[idx]? = some ik := ⟨_, List.getElem?_eq_getElem hidx_lt⟩
                    obtain ⟨vs_i, hvs_i, hcv⟩ := hvs_get idx ik hik
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    rename_i hcbs_ne
                    obtain ⟨hinert_i, hI⟩ := hI
                    rw [hik] at hI
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                    rw [hB] at hB_k; cases hB_k
                    have hB_same_at : B_at.Same (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₁ :=
                      (mapEffectSpec_same_iff hB_at (fun _ _ hs => by rw [hexpr] at hs; exact callArgSlotOf_env hs)).mpr hBsame
                    rw [← mapEffectSpec_holds_iff hB_at (fun _ _ hs => by rw [hexpr] at hs; exact callArgSlotOf_env hs)]
                    cases ik with
                    | empty => exact False.elim hI
                    | closed spec cbSlot polyCodeIdx =>
                      obtain ⟨_, hlen_12, ⟨modLoc, hmod_eq, hspec_12⟩, _⟩ := hI
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                      | closed codeSpec =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          obtain ⟨⟨_, ⟨⟨_, hspecNh⟩, hspecDflt⟩, hwithin⟩, _⟩ := hall
                          obtain ⟨htot_1, _⟩ := hRun_props hrun_1
                          refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
                          obtain ⟨v₂, hv₂, hch⟩ := hspec_12.2 loc v hv₁
                          by_cases hlt_s : loc < s.h.length
                          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                (effectSpec_same_of_noHeap hspecNh (CallEffects.WorldPreds.ofWorld s.W) ρ hB_same_at.1).2 loc hlt_s] at hch
                            rw [hB_same_at.2 loc hlt_s]
                            exact ⟨v₂, hv₂, hch.mono (checkWithinBound_sound s.ok hρ hroles hcf_at hold (hwl ▸ hwithin) loc hlt_s)⟩
                          · have hge_s : s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
                            cases hms : spec.hasModState with
                            | true =>
                              have hmg1 := List.all_eq_true.mp hmodGuardAll (.closed spec cbSlot polyCodeIdx, idx) (by
                                rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
                              rw [hexpr] at hB_at
                              simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
                              have hany := bnd_any_ge_of_guard (htotal_eq ▸ hres_wf) htot_1 hρ hroles hcf_at hold hnonScopedLinks hmg1 hge_s
                              rw [hany]
                              exact ⟨v₂, hv₂, by simp [Change.Holds]⟩
                            | false =>
                              rw [spec_keep_ge_of_noMod s.ok hρ hspecNh hspecDflt hms hge_s] at hch
                              exact ⟨v₂, hv₂, hch.mono (by cases B_at.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ loc <;> rfl)⟩
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, hlen_12⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, _, hcv⟩ := hcv
                      obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                      simp only [Bool.and_eq_true] at hall
                      obtain ⟨hfrExOk, hcbsOk⟩ := hall
                      have hne_list : calleePe.callbacks.filter (·.effectVar == idx) ≠ [] := by
                        intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                      obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                      have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                      cases harg : argTms[cb0.param]? with
                      | none => rw [harg] at hc1; cases hc1
                      | some a =>
                        rw [harg] at hc1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, hcfb⟩ := hc1
                          obtain ⟨htot_1, hsp_1⟩ := hRun_props hrun_1
                          obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
                          have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_c args_c h₁ h₂
                            ⟨owned_a, hint_a⟩ (hsame_a B_out (List.mem_of_getElem? hB_out)) hI_out
                          refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
                          cases hfr_e : freshOwnedSlots.isEmpty with
                          | true =>
                            obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
                            rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
                            exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb hcf_of hcf_oa hnonScopedLinks
                              (hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) (.inl hfr_e))⟩
                          | false =>
                            by_cases hp : Priv loc
                            · have hany : (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
                                List.any_eq_true.mpr ⟨.forwardVar outerVar s' freshOwnedSlots, List.mem_of_getElem? hik, by simp [hfr_e]⟩
                              rw [hfr_e, Bool.false_or] at hfrExOk
                              have hcl_1 := hClosed_fresh hany hfrExOk hrun_1
                              have hcfb' := hcfb
                              simp only [checkForwardBound, hfr_e, Bool.false_or, Bool.and_eq_true,
                                decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
                              obtain ⟨⟨⟨⟨⟨hinert_cb, hs'_lt⟩, hs'_nh⟩, _⟩, _⟩, _⟩ := hcfb'
                              have hs'_nh' : s' ∉ (conf.at ci.node).holders := fun hm => by
                                rw [List.contains_iff_mem.mpr hm] at hs'_nh; cases hs'_nh
                              have hPbd := PolyCalls.InterleavedAt.owned_bounds hI_len
                                (interleavedAt_mapOwn_gen hown_dflt_eq hown_mod_eq hown_bnd_eq (fun _ h => h) hrun_1)
                              have hlen_s1 := PolyCalls.InterleavedAt.length_le hI_len
                                (interleavedAt_mapOwn_gen hown_dflt_eq hown_mod_eq hown_bnd_eq (fun _ h => h) hrun_1)
                              have hPlt : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                              have hval_s' : isVal (ρ s') = true := hval_lt s' hs'_lt
                              have hPcb : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (envOf L d es) := by
                                rw [← hst.links.1 s' es hlink]
                                exact noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                  (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_s').mpr (hcf_hl s' hs'_lt hs'_nh'))
                                    (refsOk_noPrivRef_ge s.ok (hρ s') (fun _ h => h)))
                              have hfa_i : (calleePe.callbacks.filter (·.effectVar == idx)).all
                                  (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true := by
                                have hfa : (ci.insts.zipIdx.all fun x =>
                                    (calleePe.callbacks.filter (·.effectVar == x.2)).isEmpty ||
                                    ((calleePe.callbacks.filter (·.effectVar == x.2)).all
                                        (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                                      match x.1 with
                                      | .empty => true
                                      | .closed _ cbSlot _ =>
                                          cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                                      | .joinInline _ _ cbSlot _ _ =>
                                          cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                                      | .forwardVar _ cbLinkParam _ =>
                                          cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam)) = true := by
                                  rcases Bool.or_eq_true_iff.mp hfreshAnchAll with hno | hyes
                                  · rw [Bool.not_eq_true'] at hno
                                    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
                                    have hbad := List.any_eq_false.mp hno x hx
                                    cases x <;> simp at hxp <;> simp [hxp] at hbad
                                  · exact hyes
                                have hmem_z : (.forwardVar outerVar s' freshOwnedSlots, idx) ∈ ci.insts.zipIdx := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨idx, by simp [hidx_lt], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp hik).2]⟩
                                rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hfa _ hmem_z) with hemp | hok
                                · exact absurd hemp hcbs_ne
                                · exact (Bool.and_eq_true _ _ |>.mp hok).1
                              obtain ⟨hPr, hPargs⟩ := hinert_i hfa_i (fun l => Priv l ∨ owned_1 l)
                              have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                                simp only [Option.map_eq_some_iff] at hes
                                obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                                have hpred := List.find?_some hfind
                                simp only [beq_iff_eq] at hpred; subst hpred
                                exact List.mem_of_find?_eq_some hfind
                              have hkeep := ((hsp ▸ sctx).hanch (outerVar, es) hes_mem _ hPcb r_c args_c hPr hPargs
                                h₁ h₂ hPlt hcl_1 hI_out).1 loc (.inl hp)
                              exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
                            · obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
                              rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
                              exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb hcf_of hcf_oa hnonScopedLinks
                                (hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) (.inr hp))⟩
                        | _ => cases hc1
                    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                      obtain ⟨sp, hsp, ⟨m₁, V₁, hok_1, hρ_1⟩, hlen_12, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, hanch_ab⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, _, pce, hpce, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | closed _ => rw [hpcek] at hcv; cases hcv
                      | wrapper codeExtra capCbIdx codeBound =>
                        have hcap_eq : capCbIdx = capCbIdx' := by
                          have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
                        subst hcap_eq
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
                          · have horig_eq : orig = orig' := by rw [horig'] at horig; cases horig; rfl
                            subst horig_eq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨_, hmapBd⟩, hextraNh⟩, hextraDflt⟩, hwithin⟩, hembedOk⟩, ⟨hfrExOk, hcbsOk⟩⟩ := hall
                            have hne_list : calleePe.callbacks.filter (·.effectVar == idx) ≠ [] := by
                              intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                            obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                            have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                            simp only [Bool.and_eq_true] at hc1
                            have hcfb := hc1.2
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
                              have hcfb' := hcfb
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb'
                              exact hcfb'.1.2.1
                            cases hown_out_map : PolyCalls.mapSelfOwn sp ci.node with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, hzip_cap⟩, _⟩, _⟩ := horigOk
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hmem_z : (orig.capSlots[i], pce.entry.captures[i]) ∈ orig.capSlots.zip pce.entry.captures := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨i, by simp; omega, by simp⟩
                                exact of_decide_eq_true (hzip_cap _ hmem_z).1
                              have hcomb_mem : combineSpecs extra B_outAt ∈ varSpecs :=
                                List.mem_of_getElem? hvs_i
                              obtain ⟨htot_1, hsp_1⟩ := hRun_props hrun_1
                              obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
                              -- Induct on `hwrap`, maintaining `B_at.Holds h₁ h_cur`, `SelfPoly`, and (if `!freshOwnedSlots.isEmpty`) `ClosedOutRef`!
                              have hrun_at := interleavedAt_mapOwn_gen hown_dflt_eq hown_mod_eq hown_bnd_eq (fun _ h => h) hrun_1
                              have hPbd := PolyCalls.InterleavedAt.owned_bounds hI_len hrun_at
                              have hlen_s1 := PolyCalls.InterleavedAt.length_le hI_len hrun_at
                              have hcl_1_of_fr : freshOwnedSlots.isEmpty = false →
                                  CallEffects.ClosedOutRef h₁ (fun l => Priv l ∨ owned_1 l) := by
                                intro hfr_ne
                                have hany : (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
                                  List.any_eq_true.mpr ⟨.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots,
                                    List.mem_of_getElem? hik, by simp [hfr_ne]⟩
                                have hfrEx' := hfrExOk
                                rw [hfr_ne, Bool.false_or] at hfrEx'
                                have hfn_own : (calleePe.ownConfined && fnSlot < c.context.length && !(conf.at ci.node).holders.contains fnSlot &&
                                    (ownAtCaller.dflt == .keep && ownAtCaller.entries.all fun (R, ch) =>
                                      ch.le .scalar || R == .modState || PolyCalls.isPrivOwnedRegion (conf.at ci.node).owned (conf.at ci.node).ownedArr R)) = true := by
                                  simp only [Bool.and_eq_true] at hfrEx' ⊢; exact hfrEx'.1.1.1
                                exact hClosed_fresh hany hfn_own hrun_1
                              have hwrap_holds :
                                  (h₁.length ≤ h₂.length ∧
                                   ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ Priv loc) → h₁[loc]? = some v →
                                     ∃ v₂, h₂[loc]? = some v₂ ∧ (B_at.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ loc).Holds h₁.length v v₂) ∧
                                  (freshOwnedSlots.isEmpty = false →
                                    CallEffects.ClosedOutRef h₂ (fun l => Priv l ∨ owned_1 l ∨ owned_w l)) ∧
                                  totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₂ := by
                                clear hlen_12 hanch_ab
                                induction hwrap with
                                | refl =>
                                  refine ⟨⟨Nat.le_refl _, fun loc v _ hv => ⟨v, hv, Change.Holds.refl _ _ _⟩⟩,
                                    (fun hfr_ne => ?_), htot_1⟩
                                  have hcl_1 := hcl_1_of_fr hfr_ne
                                  intro m hm hnp v hv x hx l hdl hpl
                                  exact hcl_1 m hm (fun h => hnp (h.elim .inl (fun ho => .inr (.inl ho)))) v hv x hx l hdl
                                    (hpl.elim .inl (fun h => h.elim .inr False.elim))
                                | @ownStep owned_w1 owned_w2 h_a h_b h12 hown_w ih =>
                                  obtain ⟨hB_a, hcl_a, htot_a⟩ := ih
                                  obtain ⟨_, hlen_w, hmod_w, _, _, _, _, hcl_w⟩ := hown_w
                                  have hB_b : h₁.length ≤ h_b.length ∧
                                      ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ Priv loc) → h₁[loc]? = some v →
                                        ∃ v_b, h_b[loc]? = some v_b ∧ (B_at.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ loc).Holds h₁.length v v_b := by
                                    refine ⟨Nat.le_trans hB_a.1 hlen_w, fun loc v hnp_loc hv₁ => ?_⟩
                                    have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
                                    obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
                                    obtain ⟨v_b, hvb, hch₂⟩ := hmod_w loc v_a hlt1 hva
                                    by_cases hlt_s : loc < s.h.length
                                    · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                          (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ hlen_s1).2 loc hlt_s] at hch₂
                                      have hle := checkWithinBound_sound s.ok hρ hroles hcf_at hold (hwl ▸ hwithin) loc hlt_s
                                      have hle' : (extra.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le (B_at.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc) = true := by
                                        cases hfr_e : freshOwnedSlots.isEmpty with
                                        | true => simpa [hfr_e] using hle
                                        | false =>
                                          have hnp : ¬ Priv loc := hnp_loc.elim (fun h => by rw [hfr_e] at h; cases h) id
                                          simp only [hfr_e, Bool.false_eq_true, ↓reduceIte] at hle
                                          rwa [stripPrivKeep_bnd_of_not_priv hcf_of hcf_oa hnp] at hle
                                      rw [← hB_same_at.2 loc hlt_s] at hle'
                                      exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁ (hch₂.mono hle')⟩
                                    · have hge_s : s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
                                      cases hms : extra.hasModState with
                                      | true =>
                                        have hmg1 := List.all_eq_true.mp hmodGuardAll (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots, idx) (by
                                          rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
                                        rw [hexpr] at hB_at
                                        simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
                                        have hany := bnd_any_ge_of_guard (htotal_eq ▸ hres_wf) htot_1 hρ hroles hcf_at hold hnonScopedLinks hmg1 hge_s
                                        rw [hany]; exact ⟨v_b, hvb, by simp [Change.Holds]⟩
                                      | false =>
                                        rw [spec_keep_ge_of_noMod s.ok hρ hextraNh hextraDflt hms hge_s] at hch₂
                                        exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁
                                          (hch₂.mono (by cases B_at.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ loc <;> rfl))⟩
                                  have htot_b_own : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b := by
                                    refine ⟨Nat.le_trans htot_a.1 hlen_w, fun loc v hv0 => ?_⟩
                                    have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                                    obtain ⟨v_a, hva, hch₁⟩ := htot_a.2 loc v hv0
                                    obtain ⟨v_b, hvb, hch₂⟩ := hmod_w loc v_a (Nat.lt_of_lt_of_le hlt0 hlen_s1) hva
                                    rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
                                        (effectSpec_same_of_noHeap hextraNh (CallEffects.WorldPreds.ofWorld s.W) ρ hlen_s1).2 loc hlt0] at hch₂
                                    have hle1 : (extra.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le ((combineSpecs extra B_outAt).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc) = true :=
                                      combineSpecs_bnd_ge_left _ _ _ _ _ _
                                    have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hcomb_mem
                                    exact ⟨v_b, hvb, Change.Holds.trans hlen_s1 hch₁ ((hch₂.mono hle1).mono hle2)⟩
                                  refine ⟨hB_b, fun hfr_ne => ?_, htot_b_own⟩
                                  have hcl_a' := hcl_a hfr_ne
                                  rw [hfr_ne, Bool.false_or] at hfrExOk
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                                    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hfrExOk
                                  obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, hextra_nl⟩ := hfrExOk
                                  have hPlt1 : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                    h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                                  have hcov1 : ∀ l, l < h₁.length → ¬ (Priv l ∨ owned_1 l) → modLoc.modLoc l = false →
                                      (extra.bnd modLoc ρ h₁ l).le .scalar = true := by
                                    intro l _ hnp hnc
                                    have hall_k : ∀ c ∈ extra.cov modLoc ρ h₁ l, c = .keep := by
                                      intro c hc
                                      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
                                      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
                                      rcases hextra_nl (R, c') hmem with (rfl | rfl) | hpr
                                      · rfl
                                      · simp [EffectRegion.mem, hnc] at hRm
                                      · have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c') hmem
                                        have hRm_s : R.mem (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l = true := by
                                          have := regionMem_of_noHeap hnhR (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₁ l
                                          cases R with
                                          | modState | fields => simp [PolyCalls.isPrivOwnedRegion] at hpr
                                          | base r => rw [← this]; exact hRm
                                          | reach _ _ => simp [PolyCalls.isPrivOwnedRegion] at hpr
                                        exact absurd (PolyCalls.privOwnedRegion_mem_priv hcf_of hcf_oa hpr hRm_s)
                                          (fun hp => hnp (.inl hp))
                                    unfold EffectSpec.bnd
                                    cases hcv : extra.cov modLoc ρ h₁ l with
                                    | nil => rw [hextraDflt]; rfl
                                    | cons c cs =>
                                      exact maxChanges_le_of_all (fun x hx => by rw [hall_k x (by rw [hcv]; exact hx)]; rfl)
                                  have hnl1 : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
                                      CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ orig.capSlots[i]) := by
                                    have hcb_nh' : cbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                      rw [List.contains_iff_mem.mpr hm] at hcb_nh; cases hcb_nh
                                    have hval_cb : isVal (ρ cbSlot) = true :=
                                      hval_lt cbSlot hcb_lt
                                    have hcb_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ cbSlot) :=
                                      noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_cb).mpr (hcf_hl cbSlot hcb_lt hcb_nh'))
                                          (refsOk_noPrivRef_ge s.ok (hρ cbSlot) (fun _ h => h)))
                                    obtain ⟨fs, oid, hcb_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                                    intro i hi _ x hx l hdl
                                    apply hcb_np x _ l hdl
                                    rw [hcb_eq]
                                    simp only [CallEffects.tmVals, List.mem_cons, List.mem_append]
                                    exact .inr (.inr (mem_tmValsArgs_of_mem (List.mem_map.mpr ⟨orig.capSlots[i], List.getElem_mem hi, rfl⟩) hx))
                                  have hcl_in : CallEffects.ClosedOutRef h_a (fun l => (Priv l ∨ owned_1 l) ∨ owned_w1 l ∨ False) :=
                                    fun a ha hnp u hu y hy b hdb hp =>
                                      hcl_a' a ha (fun h => hnp (h.elim (fun h1 => .inl (.inl h1))
                                        (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3)))))
                                        u hu y hy b hdb
                                        (hp.elim (fun h => h.elim .inl (fun h2 => .inr (.inl h2)))
                                          (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim))
                                  have hcl_out := hcl_w (fun l => Priv l ∨ owned_1 l) (fun _ => False)
                                    hPlt1 (fun _ h => False.elim h) hcov1 hnl1 hcl_in
                                  intro m hm hnp v hv x hx l hdl hpl
                                  exact hcl_out m hm (fun h => hnp (h.elim (fun h1 => h1.elim .inl (fun h2 => .inr (.inl h2)))
                                    (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim)))
                                    v hv x hx l hdl
                                    (hpl.elim (fun h1 => .inl (.inl h1))
                                      (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3))))
                                | @cbStep owned_w1 _ r_o args_o h_a h_b h12 _ hI_o ih =>
                                  obtain ⟨hB_a, hcl_a, htot_a⟩ := ih
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      (hnl_e.elim (fun h1 => .inl (h1.elim .inl (fun ⟨h2, hw⟩ => .inr ⟨h2, fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hw⟩))) .inr)
                                      hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_eq
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) h12
                                  have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
                                    ⟨owned_wa, hint_wa⟩ (hsame_wa B_out (List.mem_of_getElem? hB_out)) hI_o.1
                                  have hB_same_1a_or : B_outAt.Same modLoc ρ h₁ h_a ∨ B_at.Same (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ h_a := by
                                    rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
                                    · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
                                      have hall_keep : B_at.entries.all (fun (R, c) =>
                                          c == .keep && (regionReadsNoHeap R || match R with | .reach _ _ => true | _ => false)) = true := by
                                        rw [List.all_eq_true]
                                        intro ⟨R, ch⟩ hmem
                                        have h1 := List.all_eq_true.mp hcb_top.2 (R, ch) hmem
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 ⊢
                                        refine ⟨h1.1, h1.2.elim .inl (fun h2 => .inr ?_)⟩
                                        cases R <;> simp at h2 ⊢
                                      refine .inr (same_of_holds_allKeep hok_1 hρ_1 hcb_top.1.2 hall_keep ?_ hB_a.1 hB_a.2)
                                      intro x acc ch hmem m hm
                                      cases hfr_e : freshOwnedSlots.isEmpty with
                                      | true => exact .inl rfl
                                      | false =>
                                        right
                                        have h1 := List.all_eq_true.mp hcb_top.2 (.reach x acc, ch) hmem
                                        simp only [Bool.and_eq_true, regionReadsNoHeap, Bool.false_or,
                                          hfr_e, decide_eq_true_eq, Bool.not_eq_true'] at h1
                                        obtain ⟨hx_lt, hx_nh⟩ := h1.2
                                        have hx_nh' : x ∉ (conf.at ci.node).holders := fun hm' => by
                                          rw [List.contains_iff_mem.mpr hm'] at hx_nh; cases hx_nh
                                        have hval_x : isVal (ρ x) = true :=
                                          hval_lt x hx_lt
                                        have hx_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ x) :=
                                          noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                            (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_x).mpr (hcf_hl x hx_lt hx_nh'))
                                              (refsOk_noPrivRef_ge s.ok (hρ x) (fun _ h => h)))
                                        have hcl_1' := (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals hok_1)).mp (hcl_1_of_fr hfr_e)
                                        have hno := PolyCalls.noPriv_reachMem hcl_1' ((PolyCalls.noPrivRef_iff_noPriv hval_x).mp hx_np) hm
                                        exact fun hp => hno (.inl hp)
                                    · by_cases hcb_eq : codeBound = ⟨[], .any⟩
                                      · subst hcb_eq
                                        have hBout : ⟨[], .any⟩ = B_outAt := by
                                          simpa [mapEffectSpec] using hmapBd'
                                        rw [← hBout]
                                        exact .inl ⟨hB_a.1, fun _ _ => rfl⟩
                                      · exact .inl (hI_o.2.2.1 (fun pce' hpce' => by
                                          rw [hpce] at hpce'; cases hpce'; rw [hpcek]; exact hcb_eq) B_out B_outAt hB_out hB_outAt)
                                  have hB_mod_eq : ∀ h_x loc, B_outAt.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h_x loc = B_outAt.bnd modLoc ρ h_x loc := by
                                    intro h_x loc
                                    unfold EffectSpec.bnd; congr 1
                                    simp only [EffectSpec.cov]; congr 1
                                    apply List.filter_congr; intro ⟨R, c⟩ hmem
                                    cases R with
                                    | modState =>
                                      have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                        List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                                      rw [this] at hB_noMod; cases hB_noMod
                                    | fields =>
                                      have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                        List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
                                      rw [this] at hB_noMod; cases hB_noMod
                                    | base _ | reach _ _ => rfl
                                  have hanch_o : freshOwnedSlots.isEmpty = false →
                                      (∀ l, (Priv l ∨ owned_1 l ∨ owned_w1 l) → h_b[l]? = h_a[l]?) ∧
                                      CallEffects.ClosedOutRef h_b (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l) := by
                                    intro hfr_ne
                                    have hcl_a' := hcl_a hfr_ne
                                    have hcfb' := hcfb
                                    simp only [checkForwardBound, hfr_ne, Bool.false_or, Bool.and_eq_true,
                                      decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
                                    obtain ⟨⟨⟨⟨⟨hinert_out, hocs_lt⟩, hocs_nh⟩, _⟩, _⟩, _⟩ := hcfb'
                                    have hocs_nh' : outerCbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                      rw [List.contains_iff_mem.mpr hm] at hocs_nh; cases hocs_nh
                                    have hlen_1a := PolyCalls.InterleavedAt.length_le (fun _ _ _ _ _ _ h => h.2.1) h12
                                    have hbd_w := PolyCalls.InterleavedAt.owned_bounds (fun _ _ _ _ _ _ h => h.2.1) h12
                                    have hPlt_a : ∀ l, Priv l ∨ owned_1 l ∨ owned_w1 l → l < h_a.length := fun l h =>
                                      h.elim (fun h1 => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) hlen_1a)
                                        (fun h => h.elim (fun h2 => Nat.lt_of_lt_of_le (hPbd l h2).2 hlen_1a)
                                          (fun h3 => (hbd_w l h3).2))
                                    have hPsub_s : ∀ l, Priv l ∨ owned_1 l ∨ owned_w1 l → Priv l ∨ s.h.length ≤ l := fun l h =>
                                      h.elim .inl (fun h => h.elim (fun h2 => .inr (hPbd l h2).1)
                                        (fun h3 => .inr (Nat.le_trans hlen_s1 (hbd_w l h3).1)))
                                    have hlink_ocs : (outerCbSlot, es) ∈ (sp.links.at ci.node).links := by
                                      simp only [List.contains_iff_mem] at horigOk
                                      exact horigOk.1.2
                                    have hval_ocs : isVal (ρ outerCbSlot) = true :=
                                      hval_lt outerCbSlot hocs_lt
                                    have hPcb : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l) (envOf L d es) := by
                                      rw [← hst.links.1 outerCbSlot es hlink_ocs]
                                      exact noPrivRef_mono hPsub_s
                                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_ocs).mpr (hcf_hl outerCbSlot hocs_lt hocs_nh'))
                                          (refsOk_noPrivRef_ge s.ok (hρ outerCbSlot) (fun _ h => h)))
                                    obtain ⟨hPr_o, hPargs_o⟩ := hI_o.2.2.2 es hes hinert_out (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l)
                                    have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                                      simp only [Option.map_eq_some_iff] at hes
                                      obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                                      have hpred := List.find?_some hfind
                                      simp only [beq_iff_eq] at hpred; subst hpred
                                      exact List.mem_of_find?_eq_some hfind
                                    exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem _ hPcb r_o args_o hPr_o hPargs_o
                                      h_a h_b hPlt_a hcl_a' hI_o.1
                                  have htot_b_cb : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h_b := by
                                    have hB_same_sa := hB_outAt_same hsp (List.mem_of_getElem? hB_out) hB_outAt htot_a
                                    refine ⟨Nat.le_trans htot_a.1 hI_o.2.1, fun loc v hv0 => ?_⟩
                                    have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                                    obtain ⟨v_a, hva, hch₁⟩ := htot_a.2 loc v hv0
                                    obtain ⟨v_b, hvb, hch₂⟩ := hB_out_holds.2 loc v_a hva
                                    rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                                    have hmod_sw : B_outAt.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h_a loc = B_outAt.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h_a loc := by
                                      unfold EffectSpec.bnd; congr 1; simp only [EffectSpec.cov]; congr 1
                                      apply List.filter_congr; intro ⟨R, c⟩ hmem
                                      cases R with
                                      | modState =>
                                        have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                          List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                                        rw [this] at hB_noMod; cases hB_noMod
                                      | fields =>
                                        have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                          List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
                                        rw [this] at hB_noMod; cases hB_noMod
                                      | base _ | reach _ _ => rfl
                                    rw [hmod_sw, hB_same_sa.2 loc hlt0] at hch₂
                                    have hle1 : (B_outAt.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc).le ((combineSpecs extra B_outAt).bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc) = true :=
                                      combineSpecs_bnd_ge_right _ _ _ _ _ _
                                    have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc hcomb_mem
                                    exact ⟨v_b, hvb, Change.Holds.trans htot_a.1 hch₁ ((hch₂.mono hle1).mono hle2)⟩
                                  refine ⟨⟨Nat.le_trans hB_a.1 hI_o.2.1, fun loc v hnp_loc hv₁ => ?_⟩,
                                    (fun hfr_ne => (hanch_o hfr_ne).2), htot_b_cb⟩
                                  have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
                                  obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
                                  obtain ⟨v_b, hvb, hch₂⟩ := hB_out_holds.2 loc v_a hva
                                  rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                                  rcases hB_same_1a_or with hB_same_1a | hB_at_same
                                  · rw [hB_mod_eq h_a loc, hB_same_1a.2 loc hlt1, ← hB_mod_eq h₁ loc] at hch₂
                                    have hle := checkForwardBound_bnd hcfb hcf_of hcf_oa hnonScopedLinks
                                      (hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_1) hnp_loc
                                      (modLoc₀ := CallEffects.WorldPreds.ofWorld W₀) (modLoc₁ := CallEffects.WorldPreds.ofWorld s.W) (h₁ := h₁) (m := loc)
                                    exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
                                  · have hle := checkForwardBound_bnd hcfb hcf_of hcf_oa hnonScopedLinks
                                      (hkeep_reach_of_tot hsp (List.mem_of_getElem? hB_out) hB_outAt htot_a) hnp_loc
                                      (modLoc₀ := CallEffects.WorldPreds.ofWorld W₀) (modLoc₁ := CallEffects.WorldPreds.ofWorld s.W) (h₁ := h_a) (m := loc)
                                    rw [hB_at_same.2 loc hlt1] at hle
                                    exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
                              refine ⟨hwrap_holds.1.1, fun loc v hv₁ => ?_⟩
                              cases hfr_e : freshOwnedSlots.isEmpty with
                              | true => exact hwrap_holds.1.2 loc v (.inl hfr_e) hv₁
                              | false =>
                                by_cases hp : Priv loc
                                · have hfrEx' := hfrExOk
                                  rw [hfr_e, Bool.false_or] at hfrEx'
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfrEx'
                                  obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, _⟩ := hfrEx'
                                  have hcb_nh' : cbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                    rw [List.contains_iff_mem.mpr hm] at hcb_nh; cases hcb_nh
                                  have hval_cb : isVal (ρ cbSlot) = true :=
                                    hval_lt cbSlot hcb_lt
                                  have hPlt1 : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                    h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                                  have hcb_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ cbSlot) :=
                                    noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                      (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_cb).mpr (hcf_hl cbSlot hcb_lt hcb_nh'))
                                        (refsOk_noPrivRef_ge s.ok (hρ cbSlot) (fun _ h => h)))
                                  have hinert_all : (calleePe.callbacks.filter (·.effectVar == idx)).all
                                      (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true := by
                                    rw [List.all_eq_true]
                                    intro cb hcbm
                                    have hcb1 := List.all_eq_true.mp hcbsOk cb hcbm
                                    simp only [Bool.and_eq_true, hfr_e, Bool.false_or] at hcb1
                                    exact hcb1.1.2
                                  obtain ⟨hPr_c, hPargs_c⟩ := hinert_i hinert_all (fun l => Priv l ∨ owned_1 l)
                                  have hkeep := (hanch_ab (fun l => Priv l ∨ owned_1 l) hPlt1 (hcl_1_of_fr hfr_e) hcb_np hPr_c hPargs_c).1 loc (.inl hp)
                                  exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
                                · exact hwrap_holds.1.2 loc v (.inr hp) hv₁
                  -- 5. `hcbOk_inner`: calling any callback of `calleePe` satisfies `I_inner`
                  have hcbOk_inner : ∀ cb ∈ calleePe.callbacks,
                      let cbVal := callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1)
                      cbVal ≠ .undef → cbVal ≠ .nul →
                      ∀ (m' : Nat) (hm' : m' < s.n) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') s.W) V' →
                        WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cbVal →
                          CallEffects.Interleaved calleePe.own I_inner calleePe.bounds.length
                            (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁
                            (calleePe.noLeakOf (ρ fnSlot)) →
                          (∀ B, calleePe.bounds[cb.effectVar]? = some B →
                            B.Same (CallEffects.WorldPreds.ofWorld s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁) →
                          ∀ r_c, isVal r_c = true → (cbSigs_inner cb.param).1 m' V' r_c → RefsOk V' r_c →
                          ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
                            (cbSigs_inner cb.param).2.1 m' V' args_c →
                            cb.PreHolds (argTms.map (instantiate 0 ρ)) r_c args_c h₁ →
                            ∃ res_c, CallArguments.Invoke ⟨cbVal, r_c, args_c⟩ res_c ∧
                              SafePostExcV (excOf G) (cbSigs_inner cb.param).2.2
                                (fun _ _ h₂ _ => I_inner cb.effectVar r_c args_c h₁ h₂)
                                (fun _ _ _ _ => True) m' V' h₁ res_c := by
                    intro cb hcb cbVal hne_u hne_n m' hm' V' hW' hadm' h₁ hok₁ hcbR ⟨owned_1, hrun_1⟩ hBsame
                      r_c hr_val hr_sig hr_ref args_c ha_val ha_ref ha_sig hpre_c
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨vs_i, hvs_i, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    have hcbs_ne : (calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty = false := by
                      cases h : (calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty with
                      | false => rfl
                      | true => rw [List.isEmpty_iff.mp h] at hcb_in_k; cases hcb_in_k
                    have hinert_cb : InertArgs cb.effectVar r_c args_c := by
                      intro hall_in P
                      have hin1 := List.all_eq_true.mp hall_in cb hcb_in_k
                      dsimp only [cbSigs_inner] at hr_sig ha_sig
                      cases hu : extractCbArrowUnique G (paramTys.getD cb.param []) with
                      | none => rw [hu] at hr_sig; exact False.elim hr_sig
                      | some pair =>
                        rw [hu] at hr_sig ha_sig
                        have ⟨h1, h2⟩ := PolyCalls.isInertCbParam_sound hin1 (extractCbArrowUnique_exists hu) P
                        exact ⟨h1 m' V' r_c hr_sig, h2 m' V' args_c ha_sig⟩
                    have hsc_1 : CallEffects.HeapScoped h₁ := heapOk_scoped hok₁
                    have hmod_V' : ∀ m, m < s.h.length → isConfined V' m = isConfined s.W m ∧ isFieldLoc V' m = isFieldLoc s.W m :=
                      wext_worldPreds_eq s.ok hW'
                    have hframed_supp : ∀ fs ∈ g.framedAt (some conf) ci.node, fs.SupportedIn stepK ρm s.h h₁ := by
                      intro fs hfs
                      have htot_m : ci.resultSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρm s.h h₁ :=
                        (specMentionsNone_holds_maskScoped hres_ns _ _ _).mpr (htotal_eq ▸ (hRun_props hrun_1).1)
                      have hmod_c : ∀ loc, loc < ε.heap.length → isConfined s.W loc = isConfined W₀ loc :=
                        fun loc hlt => isConfined_of_roles_eq hroles hlt
                      unfold PolyCalls.Goal.framedAt at hfs
                      simp only [hci_find] at hfs
                      split at hfs
                      · rename_i hpo
                        simp only [List.mem_append, List.mem_singleton] at hfs
                        rcases hfs with rfl | rfl
                        · exact modSpec_supportedIn_of_holds hres_wf htot_m hmod_c (CallEffects.WorldPreds.fieldOk_ofWorld s.W) hpub_sub hkS hρ_m hcf_m hold_m
                        · rw [hci_width, ← hwl]
                          exact outside_supportedIn_of_privOwned hpo htot_m hcf_m stepK
                      · simp only [List.mem_singleton] at hfs
                        subst hfs
                        exact modSpec_supportedIn_of_holds hres_wf htot_m hmod_c (CallEffects.WorldPreds.fieldOk_ofWorld s.W) hpub_sub hkS hρ_m hcf_m hold_m
                    have hmem_zi : (ik, cb.effectVar) ∈ ci.insts.zipIdx := by
                      rw [List.mem_iff_getElem]
                      exact ⟨cb.effectVar, by simp [hk_lt], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp hik).2]⟩
                    have hci_k_ok := List.all_eq_true.mp hciScopedOk (ik, cb.effectVar) hmem_zi
                    dsimp only at hci_k_ok
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                    cases ik with
                    | empty =>
                      dsimp only at hcv
                      obtain ⟨hok_e, _⟩ := opt_ite_some_none hcv
                      have h1 := List.all_eq_true.mp hok_e cb hcb_in_k
                      simp only [Bool.and_eq_true] at h1
                      have h2 := h1.2
                      cases harg : argTms[cb.param]? with
                      | none =>
                        have hcb_u : cbVal = .undef := by
                          simp [cbVal, callEnv, List.getD_eq_getElem?_getD, harg]
                        exact absurd hcb_u hne_u
                      | some a =>
                        rw [harg] at h2
                        have hcb_a : cbVal = instantiate 0 ρ a := by
                          simp [cbVal, callEnv, List.getD_eq_getElem?_getD, harg]
                        cases a with
                        | undef => exact absurd (by simpa [instantiate] using hcb_a) hne_u
                        | nul => exact absurd (by simpa [instantiate] using hcb_a) hne_n
                        | var sl =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                          obtain ⟨⟨hsl, hpl⟩, huon⟩ := h2
                          have hcb_sl : cbVal = ρ sl := by simpa [instantiate] using hcb_a
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl, Option.getD_some] at hpl huon
                          rcases PolyCalls.isUndefOrNulTy_sound hpl huon (he.2 sl _ (List.getElem?_eq_getElem hsl)) with hu | hn
                          · have hne_m : ρm sl ≠ .undef := by
                              have hne_r : ρ sl ≠ .undef := hcb_sl ▸ hne_u
                              unfold ρm ScopedCallbacks.maskScoped
                              split
                              · exact ScopedCallbacks.maskVal_ne_undef_iff.mpr hne_r
                              · exact hne_r
                            exact absurd hu hne_m
                          · have hne_m : ρm sl ≠ .nul := by
                              have hne_r : ρ sl ≠ .nul := hcb_sl ▸ hne_n
                              unfold ρm ScopedCallbacks.maskScoped
                              split
                              · exact ScopedCallbacks.maskVal_ne_nul_iff.mpr hne_r
                              · exact hne_r
                            exact absurd hn hne_m
                        | _ => cases h2
                    | closed spec cbSlot polyCodeIdx =>
                      dsimp only at hcv
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, hpce, hcv⟩ := hcv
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
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          obtain ⟨⟨⟨horigOk, hcbsOk⟩, ⟨⟨hmapCap, _⟩, _⟩, _⟩, _⟩ := hall
                          have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          simp only [hpce, horig, Bool.and_eq_true] at hci_k_ok
                          obtain ⟨hcap_ns, hfacts_all⟩ := hci_k_ok
                          have hfacts_ok := List.all_eq_true.mp hfacts_all cb hcb_in_k
                          have hcb_eq : cbVal = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
                          obtain ⟨fs, oid, hcl_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                          obtain ⟨⟨⟨⟨⟨⟨⟨ha_eq, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, hzip_cap⟩ := horigOk
                          have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
                              pce.entry.start (orig.capSlots.map ρ) .call false orig.comp) oid := by
                            rw [hcb_eq, hcl_eq, ha_eq, he_eq, hk_eq, hst_eq, hkd_eq, hrst_eq]
                          have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
                              (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
                                (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) := by
                            rw [hcb_obj]; exact .graph hr_val ha_val rfl
                          refine ⟨_, hinv, ?_⟩
                          have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
                              pce.entry.start (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) :=
                            graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
                          have hcaps_val : ∀ c ∈ orig.capSlots.map ρ, isVal c = true := by
                            intro v hv; obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
                            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsl
                            have hi' : i < pce.entry.captures.length := by omega
                            have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                              rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                            simp only [decide_eq_true_eq] at hz
                            exact hval_lt orig.capSlots[i] hz.1
                          have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map ρ).length),
                              meaning G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map ρ)[i] := by
                            intro i hi
                            simp only [List.length_map] at hi
                            have hi' : i < pce.entry.captures.length := by omega
                            have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                              rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                            simp only [decide_eq_true_eq] at hz
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
                            have hns_i : S.contains orig.capSlots[i] = false :=
                              Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hcap_ns orig.capSlots[i] (List.getElem_mem hi))
                            have hty_s := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
                            rw [ScopedCallbacks.maskScoped_not_mem hns_i] at hty_s
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
                            rw [← hz.2]
                            exact (meaning_adm G _).mono m' _ V' hW' _
                              ((meaning_adm G _).down_le s.n m' (Nat.le_of_lt hm') s.W _ hty_s)
                          have ⟨hr_e, ha_e, hres_sub⟩ : meaning G pce.entry.row.receiver m' V' r_c ∧
                              ArgsShort (pce.entry.row.arguments.map (meaning G)) m' V' (args_c.take pce.entry.row.arguments.length) ∧
                              (∀ k'' V'' u, meaning G pce.entry.row.result k'' V'' u → (cbSigs_inner cb.param).2.2 k'' V'' u) := by
                            have h1' := h1.2
                            cases hu0 : extractCbArrowUnique G (paramTys.getD cb.param []) with
                            | none => rw [hu0] at h1'; cases h1'
                            | some sig =>
                              rcases sig with ⟨rc_s, args_s, res_s⟩
                              rw [hu0] at h1'
                              obtain ⟨hrc_m, hargs_m, hres_m⟩ := PolyCalls.cbRowMatches_result (G := G) h1'
                              dsimp only [cbSigs_inner] at hr_sig ha_sig ⊢
                              rw [hu0] at hr_sig ha_sig ⊢
                              exact ⟨hrc_m ▸ hr_sig.2, hargs_m m' V' args_c ha_sig, hres_m⟩
                          have hpce_s := (hpolyCodes pce (List.mem_of_getElem? hpce)).2
                          rw [hpcek] at hpce_s
                          have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map ρ) cbVal orig.comp
                            hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ hscoped_ρ cbSlot) hge_ref hr_e ha_e
                            (by simp [hlen_cap]) hcaps_ty
                            (ScopedCallbacks.checkScopedFactsAtCall_sound hfacts_ok hkS hframed_supp hpre_c)
                          have hsafe_anch := invoke_anchored_safe hadm' hok₁ hinv hsafe_raw
                          refine SafePostExcV.consequence_below' (fun _ _ _ u hu => hu)
                            (fun k'' _ V'' u hu => hres_sub k'' V'' u hu)
                            (fun k'' _ V'' h₂ u ⟨hspec_c, hlen_12, hanch_12⟩ => ?_)
                            (fun _ _ _ _ _ _ => trivial) hsafe_anch
                          dsimp only [I_inner]
                          rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
                          refine ⟨hinert_cb, hsc_1, hlen_12, ⟨CallEffects.WorldPreds.ofWorld V', hmod_V', ?_⟩, hcb_eq ▸ hanch_12⟩
                          refine (mapEffectSpec_holds_iff hmapCap (fun pos sl hpos => ?_)).mpr hspec_c
                          split at hpos
                          · rename_i hge_p
                            have hlt_c : pos - (1 + pce.entry.arity) < orig.capSlots.length := (List.getElem?_eq_some_iff.mp hpos).1
                            have hsl_eq : orig.capSlots[pos - (1 + pce.entry.arity)] = sl := (List.getElem?_eq_some_iff.mp hpos).2
                            have hlen_p : (r_c :: CallArguments.parameters pce.entry.arity args_c).length = 1 + pce.entry.arity := by
                              simp [parameters_len]; omega
                            simp only [envOf]
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [parameters_len]; omega), Option.getD_some]
                            rw [List.getElem_append_right (by omega)]
                            rw [List.getElem_append_left (by simp [hlen_p]; omega)]
                            rw [List.getElem_map]
                            have hidx_eq : pos - (r_c :: CallArguments.parameters pce.entry.arity args_c).length =
                                pos - (1 + pce.entry.arity) := by omega
                            simp only [hidx_eq, hsl_eq]
                          · cases hpos
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      dsimp only at hcv
                      cases hsp : g.selfPoly with
                      | none => rw [hsp] at hcv; cases hcv
                      | some sp =>
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, hcv⟩ := hcv
                        obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                        simp only [Bool.and_eq_true] at hall
                        have h1 := List.all_eq_true.mp hall.2 cb hcb_in_k
                        simp only [hsp] at hci_k_ok
                        have hfwd_ok := List.all_eq_true.mp hci_k_ok cb hcb_in_k
                        cases harg : argTms[cb.param]? with
                        | none => rw [harg] at h1; cases h1
                        | some a =>
                          rw [harg] at h1
                          cases a with
                          | var s' =>
                            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
                            obtain ⟨⟨⟨rfl, hlink⟩, harr_eq⟩, hcfb⟩ := h1
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            have hcb_eq : cbVal = envOf L d es := by
                              dsimp only [cbVal]
                              rw [← callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1) (s := s')
                                (by simp [PolyCalls.callArgSlotOf, harg])]
                              exact hst.links.1 s' es hlink
                            have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                              simp only [Option.map_eq_some_iff] at hes
                              obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                              have hpred := List.find?_some hfind
                              simp only [beq_iff_eq] at hpred; subst hpred
                              exact List.mem_of_find?_eq_some hfind
                            obtain ⟨_, hsp_1⟩ := hRun_props hrun_1
                            obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
                            have hsig_eq : ((cbSigs_inner cb.param).1 m' V' r_c ∧ (cbSigs_inner cb.param).2.1 m' V' args_c →
                                ((hsp ▸ sctx).cbSigs es).1 m' V' r_c ∧ ((hsp ▸ sctx).cbSigs es).2.1 m' V' args_c) ∧
                                ((hsp ▸ sctx).cbSigs es).2.2 = (cbSigs_inner cb.param).2.2 := by
                              have hcb_out_sig := (hsp ▸ sctx).hcbSigs (outerVar, es) hes_mem
                              obtain ⟨hrc_eq, harg_eq, hres_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
                              refine ⟨fun ⟨hr1, ha1⟩ => ?_, ?_⟩
                              · dsimp only [cbSigs_inner] at hr1 ha1
                                rw [harr_eq] at hr1 ha1
                                rw [hrc_eq, harg_eq]; exact ⟨hr1, ha1⟩
                              · dsimp only [cbSigs_inner]; rw [harr_eq, hres_eq]
                            obtain ⟨hr_o, ha_o⟩ := hsig_eq.1 ⟨hr_sig, ha_sig⟩
                            have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' hle_n
                            have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) W₀) V' :=
                              WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') hwext) hW'
                            have hpre_out : sp.cbPreHolds (outerVar, es) (Target.selfCallEnv sp.receiverless L d) r_c args_c h₁ := by
                              intro c0 hc0 hev0 _
                              exact ScopedCallbacks.checkForwardPre_sound hfwd_ok
                                (fun pOut s0 hl0 => by
                                  have h1 := hst.links.1 s0 (if sp.receiverless then pOut else pOut + 1) hl0
                                  cases hr : sp.receiverless <;> simp [Target.selfCallEnv, hr] at h1 ⊢ <;> exact h1)
                                hpre_c c0 hc0 hev0
                            obtain ⟨res_c, hinv, hsafe⟩ := (hsp ▸ sctx).hcbOk (outerVar, es) hes_mem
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
                      dsimp only at hcv
                      cases hsp : g.selfPoly with
                      | none => rw [hsp] at hcv; cases hcv
                      | some sp =>
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, pce, hpce, hcv⟩ := hcv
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
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨hmapEx, hmapBd⟩, hextraNh⟩, hextraDflt⟩, _⟩, hembedOk⟩, ⟨_, hcbsOk⟩⟩ := hall
                            have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                            simp only [hsp, hpce, horig, hpcek, Bool.and_eq_true] at hci_k_ok
                            obtain ⟨houterPreEmpty, hcapOk, hfacts_all⟩ := hci_k_ok
                            have hfacts_ok := List.all_eq_true.mp hfacts_all cb hcb_in_k
                            have hcb_eq : cbVal = ρ cbSlot :=
                              (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                                (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            obtain ⟨fs, oid, hcl_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at horigOk
                            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha_eq, hex_eq⟩, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, hzip_cap⟩, hlink_ocs⟩, hcap_arr⟩ := horigOk
                            have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
                                pce.entry.start (orig.capSlots.map ρ) .call false orig.comp) oid := by
                              rw [hcb_eq, hcl_eq, ha_eq, hex_eq, he_eq, hk_eq, hst_eq, hkd_eq]
                            have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
                                (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
                                  (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) := by
                              rw [hcb_obj]; exact .graph hr_val ha_val rfl
                            refine ⟨_, hinv, ?_⟩
                            have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
                                pce.entry.start (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) :=
                              graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
                            have hcaps_val : ∀ c ∈ orig.capSlots.map ρ, isVal c = true := by
                              intro v hv; obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
                              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsl
                              have hi' : i < pce.entry.captures.length := by omega
                              have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                              simp only [decide_eq_true_eq] at hz
                              exact hval_lt orig.capSlots[i] hz.1
                            have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map ρ).length),
                                if capNonEscaping && i == capCbIdx then
                                  CallEffects.ScopedArg (meaning G (pce.entry.captures.getD i [])) m' V' (orig.capSlots.map ρ)[i]
                                else
                                  meaning G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map ρ)[i] := by
                              intro i hi
                              simp only [List.length_map] at hi
                              have hi' : i < pce.entry.captures.length := by omega
                              have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                              simp only [decide_eq_true_eq] at hz
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
                              have hty_m : meaning G pce.entry.captures[i] m' V' (ρm orig.capSlots[i]) := by
                                have hty_s := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
                                rw [← hz.2]
                                exact (meaning_adm G _).mono m' _ V' hW' _
                                  ((meaning_adm G _).down_le s.n m' (Nat.le_of_lt hm') s.W _ hty_s)
                              have hcap_i := List.all_eq_true.mp hcapOk (orig.capSlots[i], i) (by
                                rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by rw [List.getElem_zipIdx]; simp⟩)
                              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcap_i
                              cases hcs_in : S.contains orig.capSlots[i] with
                              | false =>
                                have hcs_nm : orig.capSlots[i] ∉ S := fun hm => by
                                  rw [List.contains_iff_mem.mpr hm] at hcs_in; cases hcs_in
                                have hty_r : meaning G pce.entry.captures[i] m' V' (ρ orig.capSlots[i]) := by
                                  simpa [ρm, ScopedCallbacks.maskScoped, hcs_nm] using hty_m
                                split
                                · exact .inl hty_r
                                · exact hty_r
                              | true =>
                                rcases hcap_i with hbad | hsc_cap
                                · rw [hcs_in] at hbad; cases hbad
                                · have hsc_cap' : (capNonEscaping && i == capCbIdx) = true := by
                                    rw [Bool.and_comm]; exact hsc_cap
                                  rw [hsc_cap']; simp only [↓reduceIte]
                                  have hcs_m : orig.capSlots[i] ∈ S := List.contains_iff_mem.mp hcs_in
                                  have hty_mv : meaning G pce.entry.captures[i] m' V' (ScopedCallbacks.maskVal (ρ orig.capSlots[i])) := by
                                    simpa [ρm, ScopedCallbacks.maskScoped, hcs_m] using hty_m
                                  exact scopedArg_of_maskVal hty_mv (hS orig.capSlots[i] hcs_m).2
                            have ⟨hr_e, ha_e, hres_sub⟩ : meaning G pce.entry.row.receiver m' V' r_c ∧
                                ArgsShort (pce.entry.row.arguments.map (meaning G)) m' V' (args_c.take pce.entry.row.arguments.length) ∧
                                (∀ k'' V'' u, meaning G pce.entry.row.result k'' V'' u → (cbSigs_inner cb.param).2.2 k'' V'' u) := by
                              have h1' := h1.1.1.2
                              cases hu0 : extractCbArrowUnique G (paramTys.getD cb.param []) with
                              | none => rw [hu0] at h1'; cases h1'
                              | some sig =>
                                rcases sig with ⟨rc_s, args_s, res_s⟩
                                rw [hu0] at h1'
                                obtain ⟨hrc_m, hargs_m, hres_m⟩ := PolyCalls.cbRowMatches_result (G := G) h1'
                                dsimp only [cbSigs_inner] at hr_sig ha_sig ⊢
                                rw [hu0] at hr_sig ha_sig ⊢
                                exact ⟨hrc_m ▸ hr_sig.2, hargs_m m' V' args_c ha_sig, hres_m⟩
                            have hcap_cb_eq : (orig.capSlots.map ρ).getD capCbIdx .nul = envOf L d es := by
                              have hlt_cb : capCbIdx < orig.capSlots.length := (List.getElem?_eq_some_iff.mp houterCb).1
                              have hcb_el : orig.capSlots[capCbIdx] = outerCbSlot := (List.getElem?_eq_some_iff.mp houterCb).2
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt_cb]), Option.getD_some,
                                List.getElem_map, hcb_el]
                              exact hst.links.1 outerCbSlot es hlink_ocs
                            have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                              simp only [Option.map_eq_some_iff] at hes
                              obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                              have hpred := List.find?_some hfind
                              simp only [beq_iff_eq] at hpred; subst hpred
                              exact List.mem_of_find?_eq_some hfind
                            have hmapCap_env : ∀ pos sl,
                                (if pos ≥ 1 + pce.entry.arity then orig.capSlots[pos - (1 + pce.entry.arity)]? else none) = some sl →
                                ρ sl = envOf (r_c :: CallArguments.parameters pce.entry.arity args_c ++
                                  (orig.capSlots.map ρ ++ [cbVal])) .nul pos := by
                              intro pos sl hpos
                              split at hpos
                              · rename_i hge_p
                                have hlt_c : pos - (1 + pce.entry.arity) < orig.capSlots.length := (List.getElem?_eq_some_iff.mp hpos).1
                                have hsl_eq : orig.capSlots[pos - (1 + pce.entry.arity)] = sl := (List.getElem?_eq_some_iff.mp hpos).2
                                have hlen_p : (r_c :: CallArguments.parameters pce.entry.arity args_c).length = 1 + pce.entry.arity := by
                                  simp [parameters_len]; omega
                                simp only [envOf]
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [parameters_len]; omega), Option.getD_some,
                                    List.getElem_append_right (by omega),
                                    List.getElem_append_left (by simp [hlen_p]; omega),
                                    List.getElem_map]
                                have hidx_eq : pos - (r_c :: CallArguments.parameters pce.entry.arity args_c).length =
                                    pos - (1 + pce.entry.arity) := by omega
                                simp only [hidx_eq, hsl_eq]
                              · cases hpos
                            let I_cb_w : Val → List Val → Heap → Heap → Prop := fun r a h_a h_b =>
                              (hsp ▸ sctx).I_outer outerVar r a h_a h_b ∧
                              h_a.length ≤ h_b.length ∧
                              ((∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                                  match pce'.kind with | .wrapper _ _ cb _ => cb ≠ ⟨[], .any⟩ | _ => True) →
                                ∀ B_o B_oAt, sp.pe.bounds[outerVar]? = some B_o →
                                  mapEffectSpec (selfNodeSlot sp ci.node) B_o = some B_oAt →
                                  B_oAt.Same (CallEffects.WorldPreds.ofWorld V') ρ h₁ h_a) ∧
                              (∀ es', (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es' →
                                PolyCalls.isInertCbParam G (inputs.getD es' []) = true →
                                ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = false := by
                              have hcfb' := h1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb'
                              exact hcfb'.1.2.1
                            have hB_mod_eq : ∀ h_x loc, B_outAt.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h_x loc = B_outAt.bnd (CallEffects.WorldPreds.ofWorld V') ρ h_x loc := by
                              intro h_x loc
                              unfold EffectSpec.bnd; congr 1
                              simp only [EffectSpec.cov]; congr 1
                              apply List.filter_congr; intro ⟨R, c⟩ hmem
                              cases R with
                              | modState =>
                                have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                  List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                                rw [this] at hB_noMod; cases hB_noMod
                              | fields =>
                                have : B_outAt.entries.any (fun (R, _) => R == .modState || R == .fields) = true :=
                                  List.any_eq_true.mpr ⟨(.fields, c), hmem, by simp⟩
                                rw [this] at hB_noMod; cases hB_noMod
                              | base _ | reach _ _ => rfl
                            cases hown_out_map : PolyCalls.mapSelfOwn sp ci.node with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                  rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                                exact of_decide_eq_true hz.1
                              have hcomb_mem : combineSpecs extra B_outAt ∈ varSpecs :=
                                List.mem_of_getElem? hvs_i
                              obtain ⟨htot_1, hsp_1⟩ := hRun_props hrun_1
                              obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
                              have hpce_s := (hpolyCodes pce (List.mem_of_getElem? hpce)).2
                              rw [hpcek] at hpce_s
                              have hcbSig_cap : cbSigOf G (meaning G) (pce.entry.captures.getD capCbIdx [])
                                  (interT undefT (meaning G oArr.1)) (ArgsShort (oArr.2.1.map (meaning G)))
                                  (meaning G oArr.2.2) :=
                                PolyCalls.extractCbArrowUnique_exists hcap_arr
                              have hnl_caps_iff : ∀ P,
                                  (∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i])) →
                                  ∀ (i : Nat) (hi : i < (orig.capSlots.map ρ).length), i ≠ capCbIdx →
                                    CallEffects.NoPrivRef P (orig.capSlots.map ρ)[i] := by
                                intro P h i hi hne
                                rw [List.getElem_map]
                                exact h i (by simpa using hi) hne
                              have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map ρ) cbVal orig.comp
                                (interT undefT (meaning G oArr.1), ArgsShort (oArr.2.1.map (meaning G)), meaning G oArr.2.2) I_cb_w
                                hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ hscoped_ρ cbSlot) hge_ref hr_e ha_e
                                (by simp [hrst_eq]) hcaps_ty
                                (ScopedCallbacks.checkScopedFactsAtCall_sound hfacts_ok hkS hframed_supp hpre_c) hcbSig_cap
                                (by
                                  rw [hcap_cb_eq]
                                  intro P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo
                                  exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo.1)
                                (by
                                  intro r_o args_o h_a h_b ⟨owned_w, hwrap_c⟩ hcbSame hIo
                                  have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      (hnl_e.elim (fun h1 => .inl (h1.elim .inl (fun ⟨h2, hw⟩ => .inr ⟨h2, fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hw⟩))) .inr)
                                      hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_V'
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
                                  have hB_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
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
                                        hB_mod_eq h_a loc] at hch
                                    exact ⟨v', hv', hch⟩)
                                (by
                                  dsimp only; rw [hcap_cb_eq]
                                  intro hne_u' hne_n' m'' hm'' V'' hW'' hadm'' h_a hok_a hcbR_a ⟨owned_w, hwrap_c⟩ hcbSame
                                    r_o hr_val_o hr_sig_o hr_ref_o args_o ha_val_o ha_ref_o ha_sig_o
                                  have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      (hnl_e.elim (fun h1 => .inl (h1.elim .inl (fun ⟨h2, hw⟩ => .inr ⟨h2, fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hw⟩))) .inr)
                                      hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_V'
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
                                  have hcb_out_sig := (hsp ▸ sctx).hcbSigs (outerVar, es) hes_mem
                                  obtain ⟨hrc_eq, harg_eq, hres_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
                                  have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' hle_n
                                  have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) W₀) V' :=
                                    WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') hwext) hW'
                                  have hm''_lt : m'' < k₀ := Nat.lt_trans hm'' hm'_lt
                                  have hW''_0 : WExt (trunc m'' (Nat.le_of_lt hm''_lt) W₀) V'' :=
                                    WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm'') hW'_0) hW''
                                  have hpre_out : sp.cbPreHolds (outerVar, es) (Target.selfCallEnv sp.receiverless L d) r_o args_o h_a := by
                                    intro c0 hc0 hev0 _
                                    have hn := List.all_eq_true.mp houterPreEmpty c0 (List.mem_filter.mpr ⟨hc0, beq_iff_eq.mpr hev0⟩)
                                    simp only [Option.isNone_iff_eq_none] at hn
                                    simp [PolyCalls.cbPreHoldsEnv, hn]
                                  obtain ⟨res_o, hinv_o, hsafe_o⟩ := (hsp ▸ sctx).hcbOk (outerVar, es) hes_mem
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
                              refine ⟨hinert_cb, sp, hsp, ⟨m', V', hok₁, fun x => RefsOk_mono hW' (RefsOk_trunc (Nat.le_of_lt hm') (hρ x))⟩,
                                hlen_12, ⟨CallEffects.WorldPreds.ofWorld V', orig, capCbIdx, horig,
                                  fun pce' hp' => by rw [hpce] at hp'; cases hp'; rw [hpcek],
                                  hmod_V', ⟨owned_w, ?_⟩⟩, hcb_eq ▸ hanch_12⟩
                              exact interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_fin
                  -- 6. Invoke `hpolyRun` and weaken to the goal postcondition!
                  have hrun_safe := hpolyRun I_inner cbSigs_inner hcbSigs_inner hanch_inner hbound_inner hcbOk_inner
                  rw [← hty_eq, ← hterm_eq, htotal_eq]
                  refine SafePostExcV.weaken (fun k' V' h' u ⟨hcallPost, ⟨owned_fin, hrun_fin⟩⟩ => ?_)
                    (fun _ _ _ _ _ => trivial) hrun_safe
                  obtain ⟨htot_fin, hsp_fin⟩ := hRun_props hrun_fin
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
