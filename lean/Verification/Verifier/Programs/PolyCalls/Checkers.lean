module

public import Verification.Verifier.Programs.PolyCalls.Defs

@[expose] public section

namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 5: `EffectSpec.Same` preservation & `InterleavedAt` anchoring/embedding -/

/-- Whether an `EffectRegion` `R` is provably disjoint from a `.reach x acc`
region when `x` is public (`isPublic x = true`) and roles are preserved. -/
def regionDisjointFromReach (R : EffectRegion) (x : Nat) (acc : List CallEffects.AccPath)
    (isPublic : Nat → Bool) : Bool :=
  match R with
  | .modState => isPublic x
  | .fields => false
  | .base r => regionDisjointReach r acc
  | .reach _ _ => false

/-- Whether `sp` keeps every location in `.reach x acc` (`sp.bnd modLoc ρ h l = .keep`
for every `l ∈ reachMem acc ρ h x`). -/
def specKeepsReach (sp : EffectSpec) (x : Nat) (acc : List CallEffects.AccPath)
    (isPublic : Nat → Bool)
    (isKeptPub : Nat → List CallEffects.AccPath → Bool := fun _ _ => false) : Bool :=
  let covered := sp.entries.any fun (R, c) =>
    c == .keep && match R with
      | .reach x' acc' => x' == x && acc' == acc
      | _ => false
  (covered || sp.dflt == .keep) &&
  sp.entries.all fun (R, c) =>
    c == .keep || regionDisjointFromReach R x acc (fun y => isPublic y || isKeptPub y acc)

theorem specKeepsReach_sound {n : Nat} {W : WorldT n} {h : Heap} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {sp : EffectSpec} {x : Nat} {acc : List CallEffects.AccPath} {isPublic : Nat → Bool}
    {isKeptPub : Nat → List CallEffects.AccPath → Bool}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) (hwf : AccPath.prefixClosed acc = true)
    (hpub_mod : ∀ y l, (isPublic y || isKeptPub y acc) = true → reachMem acc ρ h y l = true → modLoc.modLoc l = false)
    (hk : specKeepsReach sp x acc isPublic isKeptPub = true)
    {l : Nat} (hm : reachMem acc ρ h x l = true) :
    sp.bnd modLoc ρ h l = .keep := by
  simp only [specKeepsReach, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨hcov_or_dflt, hall⟩ := hk
  have hall_keep : ∀ c ∈ sp.cov modLoc ρ h l, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with rfl | hdisj
    · rfl
    · cases R with
      | modState =>
        simp only [regionDisjointFromReach] at hdisj
        simp only [EffectRegion.mem] at hRm
        rw [hpub_mod x l hdisj hm] at hRm; cases hRm
      | fields =>
        simp [regionDisjointFromReach] at hdisj
      | base r =>
        simp only [regionDisjointFromReach] at hdisj
        exact False.elim (regionDisjointReach_sound hok hρ hρ hwf hdisj hRm hm)
      | reach _ _ =>
        simp [regionDisjointFromReach] at hdisj
  have hmax : ∀ cs : List Change, (∀ c ∈ cs, c = .keep) → CallEffects.maxChanges cs = .keep := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h1
      have hd : d = .keep := h1 d (by simp)
      have hr : CallEffects.maxChanges rest = .keep := ih (fun c hc => h1 c (by simp [hc]))
      change Change.max d (CallEffects.maxChanges rest) = .keep
      rw [hd, hr]; rfl
  unfold EffectSpec.bnd
  cases hcs : sp.cov modLoc ρ h l with
  | nil =>
    rcases hcov_or_dflt with ⟨⟨R, c⟩, hmem, rfl, hR⟩ | hdflt
    · cases R with
      | reach x' acc' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hR
        obtain ⟨rfl, rfl⟩ := hR
        have hmem_cov : Change.keep ∈ sp.cov modLoc ρ h l := by
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter]
          exact ⟨(.reach x' acc', .keep), ⟨hmem, hm⟩, rfl⟩
        rw [hcs] at hmem_cov; cases hmem_cov
      | _ => cases hR
    · exact hdflt
  | cons c cs =>
    apply hmax (c :: cs)
    intro c' hc'
    rw [← hcs] at hc'
    exact hall_keep c' hc'

/-- Whether every heap-reading entry of `B` is a prefix-closed `.reach x acc`
kept by `sp`, so any transition satisfying `sp.Holds` preserves `B.Same`. -/
def specPreservesSame (sp B : EffectSpec) (isPublic : Nat → Bool)
    (isKeptPub : Nat → List CallEffects.AccPath → Bool := fun _ _ => false) : Bool :=
  B.wf && B.entries.all fun (R, _) =>
    regionReadsNoHeap R ||
    match R with
    | .reach x acc => specKeepsReach sp x acc isPublic isKeptPub
    | _ => false

theorem specPreservesSame_sound {n : Nat} {W : WorldT n} {h₀ h₁ h₂ : Heap}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {sp B : EffectSpec} {isPublic : Nat → Bool}
    {isKeptPub : Nat → List CallEffects.AccPath → Bool}
    (hok₁ : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hpub_mod : ∀ y acc l, isPublic y = true → reachMem acc ρ h₁ y l = true → modLoc.modLoc l = false)
    (hps : specPreservesSame sp B isPublic isKeptPub = true)
    (hsame : B.Same modLoc ρ h₀ h₁)
    (hstep : sp.Holds modLoc ρ h₁ h₂)
    (hkept_mod : ∀ y acc l, isKeptPub y acc = true → reachMem acc ρ h₁ y l = true → modLoc.modLoc l = false := by
      intro _ _ _ h; cases h) :
    B.Same modLoc ρ h₀ h₂ := by
  simp only [specPreservesSame, Bool.and_eq_true, List.all_eq_true] at hps
  obtain ⟨hwfB, hall⟩ := hps
  refine ⟨Nat.le_trans hsame.1 hstep.1, fun l hlt => ?_⟩
  rw [← hsame.2 l hlt]
  have hcov : B.cov modLoc ρ h₂ l = B.cov modLoc ρ h₁ l := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro ⟨R, c⟩ hmem
    have h1 := hall (R, c) hmem
    rcases Bool.or_eq_true_iff.mp h1 with hnh | hrc
    · exact regionMem_of_noHeap hnh modLoc ρ h₁ h₂ l
    · cases R with
      | reach x acc =>
        have hwf_acc : AccPath.prefixClosed acc = true := by
          have := List.all_eq_true.mp hwfB (.reach x acc, c) hmem
          simpa [EffectRegion.wf] using this
        have hkeep : ∀ m, reachMem acc ρ h₁ x m = true → h₂[m]? = h₁[m]? := by
          intro m hm
          have hltm : m < h₁.length := reachMem_lt_length hok₁ hρ hwf_acc hm
          obtain ⟨v, hv⟩ : ∃ v, h₁[m]? = some v := ⟨h₁[m], List.getElem?_eq_getElem hltm⟩
          have hbnd := specKeepsReach_sound hok₁ hρ hwf_acc
            (fun y l' hp hr => by
              rcases Bool.or_eq_true_iff.mp hp with hp | hkp
              · exact hpub_mod y acc l' hp hr
              · exact hkept_mod y acc l' hkp hr) hrc hm
          obtain ⟨v', hv', hch⟩ := hstep.2 m v hv
          rw [hbnd] at hch
          simp only [Change.Holds] at hch
          rw [hv', hv, hch]
        exact reachMem_stable hwf_acc hkeep l
      | _ => simp at hrc
  simp [EffectSpec.bnd, hcov]

/-- **Preservation of `ClosedOutRef` across `InterleavedAt`**: when `Priv₀` lies
below `h₀.length`, covers every non-`@state` `h₀`-old location that `own` may
mutate, satisfies `noLeak Priv₀`, and is unreachable from every callback,
`ClosedOutRef h (Priv₀ ∨ owned)` is maintained at every step. -/
theorem InterleavedAt.closedOut_preserved {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    {Priv₀ : Nat → Prop}
    (hPriv_lt : ∀ l, Priv₀ l → l < h₀.length)
    (hPriv_cov : ∀ l, l < h₀.length → ¬ Priv₀ l → modLoc.modLoc l = false → (own.bnd modLoc ρ h₀ l).le .scalar = true)
    (hnoLeak : noLeak Priv₀)
    (hclosed₀ : CallEffects.ClosedOutRef h₀ Priv₀)
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hI_anch : ∀ k r args h₁ h₂ (P : Nat → Prop),
      k < nVars → (∀ l, P l → l < h₁.length) → (∀ l, Priv₀ l → P l) →
      (∀ l, P l → Priv₀ l ∨ h₀.length ≤ l) →
      CallEffects.ClosedOutRef h₁ P → I k r args h₁ h₂ →
      (∀ l, P l → h₂[l]? = h₁[l]?) ∧ CallEffects.ClosedOutRef h₂ P)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    CallEffects.ClosedOutRef h (fun l => Priv₀ l ∨ owned l) := by
  induction hint with
  | refl =>
    intro m hlt hnp v hv
    have hnp0 : ¬ Priv₀ m := fun hp => hnp (.inl hp)
    intro x hx l hdl hp
    rcases hp with hp0 | hf
    · exact hclosed₀ m hlt hnp0 v hv x hx l hdl hp0
    · exact hf
  | @ownStep owned₁ owned₂ h₁ h₂ _ hown ih =>
    intro m hlt2 hnp2 v hv2 x hx l hdl hp2
    have ih' : CallEffects.ClosedOutRef h₁ (fun l => Priv₀ l ∨ owned₁ l ∨ False) := by
      intro a ha hnp u hu y hy b hdb hp
      exact ih a ha (fun h => hnp (h.elim .inl (fun ho => .inr (.inl ho)))) u hu y hy b hdb
        (hp.elim .inl (fun h => h.elim .inr False.elim))
    obtain ⟨_, _, _, _, _, _, _, hcl_own⟩ := hown
    have hcl2 := hcl_own Priv₀ (fun _ => False) hPriv_lt (fun _ h => False.elim h) hPriv_cov hnoLeak ih'
    have hnp' : ¬ (Priv₀ m ∨ owned₂ m ∨ False) := by
      intro h; rcases h with h | h | h
      · exact hnp2 (.inl h)
      · exact hnp2 (.inr h)
      · exact h
    have hp2' : Priv₀ l ∨ owned₂ l ∨ False := by
      rcases hp2 with h | h
      · exact .inl h
      · exact .inr (.inl h)
    exact hcl2 m hlt2 hnp' v hv2 x hx l hdl hp2'
  | @cbStep owned₁ k r_cb args_cb h₁ h₂ h1 hk hI ih =>
    have hbd := InterleavedAt.owned_bounds hI_len h1
    have hlen1 := InterleavedAt.length_le hI_len h1
    refine (hI_anch k r_cb args_cb h₁ h₂ (fun l => Priv₀ l ∨ owned₁ l) hk ?_ (fun _ hp => .inl hp) ?_ ih hI).2
    · intro l hp
      rcases hp with hp0 | ho1
      · exact Nat.lt_of_lt_of_le (hPriv_lt l hp0) hlen1
      · exact (hbd l ho1).2
    · intro l hp
      rcases hp with hp0 | ho1
      · exact .inl hp0
      · exact .inr (hbd l ho1).1

/-! ## Section 6: Proved checkers (`ClosureTable`, `checkWithinBound`, `PolyCodeEntry`) -/

/-- Semantic invariant of a `ClosureTable` at CFG node `l`: every `(s, orig)`
entry guarantees that `ρ s` is a closure object whose code is `orig.code`
capturing `orig.capSlots.map ρ`. -/
def ClosureAt (ct : ClosureTable) (l : Nat) (ρ : Env) : Prop :=
  ∀ s orig, (s, orig) ∈ ct.at l →
    ∃ fs oid, ρ s = .objAt fs (.graph orig.arity orig.exprs orig.conts orig.start
      (orig.capSlots.map ρ) orig.kind orig.rest orig.comp) oid

/-- Map a single `ClosureOrigin` across an edge mapping `m?` (with `pushed`
indicating whether the edge pushed a result at slot 0). -/
def mapClosureOrigin (m? : Option (List Nat)) (pushed : Bool) (orig : ClosureOrigin) :
    Option ClosureOrigin := do
  let caps' ← orig.capSlots.mapM fun c =>
    let src := if pushed then c + 1 else c
    match m? with
    | none => some src
    | some ms => ms.idxOf? src
  pure { orig with capSlots := caps' }

/-- Check that every `(s', orig')` required at target `t.label` is backed by a
matching entry at `l` (or by a newly created `.makeAt (.graph ...)` at slot 0
when `pushed = true`). -/
def checkClosureEdge (expr : Tm) (pre : List (Nat × ClosureOrigin))
    (t : Target) (pushed : Bool) (post : List (Nat × ClosureOrigin)) : Bool :=
  let created? : Option ClosureOrigin := match expr with
    | .makeAt (.graph ar E K st caps k rest comp) _ _ =>
        match caps.mapM (fun c => match c with | .var i => some i | _ => none) with
        | some cs => some ⟨ar, E, K, st, cs, k, rest, comp⟩
        | none => none
    | _ => none
  let srcOf (s' : Nat) : Nat := slot t.mapping s'
  post.all fun (s', orig') =>
    let src := srcOf s'
    if pushed && src == 0 then
      match created? with
      | some orig =>
        orig.arity == orig'.arity && orig.exprs == orig'.exprs && orig.conts == orig'.conts &&
        orig.start == orig'.start && orig.kind == orig'.kind && orig.rest == orig'.rest &&
        orig.comp == orig'.comp &&
        orig.capSlots.length == orig'.capSlots.length &&
        (orig.capSlots.zip orig'.capSlots).all fun (c, c') =>
          let targetSrc := if pushed then c + 1 else c
          srcOf c' == targetSrc
      | none => false
    else
      let oldSlot := if pushed then src - 1 else src
      pre.any fun (s, orig) =>
        s == oldSlot &&
        orig.arity == orig'.arity && orig.exprs == orig'.exprs && orig.conts == orig'.conts &&
        orig.start == orig'.start && orig.kind == orig'.kind && orig.rest == orig'.rest &&
        orig.comp == orig'.comp &&
        orig.capSlots.length == orig'.capSlots.length &&
        (orig.capSlots.zip orig'.capSlots).all fun (c, c') =>
          let targetSrc := if pushed then c + 1 else c
          srcOf c' == targetSrc

/-- Check `ClosureTable` at start node (must be empty) and every visited node. -/
def checkClosureStart (ct : ClosureTable) (start : Nat) : Bool :=
  (ct.at start).isEmpty

def checkClosureNode (ct : ClosureTable) (l : Nat) (node : Node) : Bool :=
  let pre := ct.at l
  (LocalConfinement.normalExits node).all (fun (t, pushed) =>
    checkClosureEdge node.expression pre t pushed (ct.at t.label)) &&
  match node.handler with
  | none => true
  | some h => (ct.at h.label).isEmpty

theorem closureAt_of_start {ct : ClosureTable} {start : Nat} {ρ : Env}
    (h : checkClosureStart ct start = true) : ClosureAt ct start ρ := by
  intro s orig hm
  simp only [checkClosureStart, List.isEmpty_iff] at h
  rw [h] at hm; cases hm

private theorem zip_map_eq_of_srcOf {cs cs' : List Nat} {m? : Option (List Nat)}
    {pushed : Bool} {v : Val} {ρ : Env}
    (hlen : cs.length = cs'.length)
    (hall : ∀ p ∈ cs.zip cs',
      slot m? p.2 = (if pushed then p.1 + 1 else p.1)) :
    cs'.map (mapEnv m? (if pushed then push v ρ else ρ)) = cs.map ρ := by
  induction cs generalizing cs' with
  | nil =>
    cases cs' with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c rest ih =>
    cases cs' with
    | nil => simp at hlen
    | cons c' rest' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhd := hall (c, c') (by simp)
      have htl := ih hlen (fun p hp => hall p (by simp [hp]))
      simp only [List.map_cons, htl]
      congr 1
      change (if pushed then push v ρ else ρ) (slot m? c') = ρ c
      rw [hhd]
      cases pushed <;> simp [push]

private theorem makeAt_graph_eval {k : Nat} {h h' : Heap} {ar st : Nat} {E : List Tm}
    {K : List (ControlFlow.Continuation × Option ControlFlow.Target)}
    {caps : List Tm} {kind : Invoke} {rest : Bool} {comp : ComponentTag}
    {ns : List PropKey} {inits : List Tm} {v : Val}
    (hv : isVal v = true)
    (hsteps : Steps k h (.makeAt (.graph ar E K st caps kind rest comp) ns inits) h' v) :
    ∃ fs oid, v = .objAt fs (.graph ar E K st caps kind rest comp) oid := by
  induction k generalizing h inits with
  | zero =>
    cases hsteps; simp [isVal] at hv
  | succ k' ih =>
    cases hsteps with
    | next hs hrest =>
      cases hs with
      | makeArg _ _ _ => exact ih hrest
      | makeFields _ _ =>
        cases hrest with
        | refl => exact ⟨_, _, rfl⟩
        | next hs2 _ => exact False.elim (value_no_step (by simp [isVal]) hs2)

theorem checkClosureNode_sound_normal {ct : ClosureTable} {l : Nat} {node : Node}
    {ρ : Env} {h h' : Heap} {k : Nat} {v : Val}
    (hchk : checkClosureNode ct l node = true)
    (hat : ClosureAt ct l ρ)
    (hval : isVal v = true)
    (hsteps : Steps k h (instantiate 0 ρ node.expression) h' v) :
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      ClosureAt ct t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) := by
  simp only [checkClosureNode, Bool.and_eq_true, List.all_eq_true] at hchk
  intro t pushed hmem s' orig' hs'
  have hedge := List.all_eq_true.mp (hchk.1 (t, pushed) hmem) (s', orig') hs'
  dsimp only [checkClosureEdge] at hedge
  split at hedge
  · rename_i hpush0
    simp only [Bool.and_eq_true, beq_iff_eq] at hpush0
    obtain ⟨rfl, hsrc0⟩ := hpush0
    cases hexpr : node.expression with
    | makeAt cc ns inits =>
      rw [hexpr] at hedge
      cases cc with
      | graph ar E K st caps kind rest comp =>
        dsimp only at hedge
        split at hedge
        · rename_i orig horig
          split at horig
          · rename_i cs hcs
            simp only [Option.some.injEq] at horig
            subst horig
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hedge
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, he⟩, hk⟩, hst⟩, hkd⟩, hrst⟩, hcp⟩, hlen⟩, hzip⟩ := hedge
            have hcaps_eq : caps.map (instantiate 0 ρ) = cs.map ρ := by
              clear hexpr hsteps hlen hzip
              induction caps generalizing cs with
              | nil => cases hcs; rfl
              | cons c ct ih =>
                simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.pure_def, Option.some.injEq] at hcs
                obtain ⟨i, hi, rest', hrest', rfl⟩ := hcs
                cases c with
                | var j =>
                  simp at hi; subst hi
                  simp [instantiate, ih rest' hrest']
                | _ => cases hi
            rw [hexpr] at hsteps
            simp only [instantiate, instantiateArgs_eq_map, hcaps_eq] at hsteps
            obtain ⟨fs, oid, hv_eq⟩ := makeAt_graph_eval hval hsteps
            refine ⟨fs, oid, ?_⟩
            change (if true = true then push v ρ else ρ) (slot t.mapping s') = _
            have hcap_map := zip_map_eq_of_srcOf (m? := t.mapping) (pushed := true) (v := v) (ρ := ρ) hlen hzip
            simp only [↓reduceIte] at hcap_map
            rw [hsrc0]
            simp only [↓reduceIte, push]
            rw [hcap_map, hv_eq, ha, he, hk, hst, hkd, hrst, hcp]
          · cases horig
        · cases hedge
      | _ => simp at hedge
    | _ => rw [hexpr] at hedge; simp at hedge
  · rename_i hnot0
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hedge
    obtain ⟨⟨s, orig⟩, hmem_pre, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_eq, ha⟩, he⟩, hk⟩, hst⟩, hkd⟩, hrst⟩, hcp⟩, hlen⟩, hzip⟩⟩ := hedge
    obtain ⟨fs, oid, hρs⟩ := hat s orig hmem_pre
    refine ⟨fs, oid, ?_⟩
    change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = _
    have hcap_map := zip_map_eq_of_srcOf (m? := t.mapping) (pushed := pushed) (v := v) (ρ := ρ) hlen hzip
    rw [hcap_map, ← ha, ← he, ← hk, ← hst, ← hkd, ← hrst, ← hcp]
    cases pushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢
      rw [← hs_eq, hρs]
    | true =>
      simp only [↓reduceIte] at hs_eq ⊢
      have hne0 : slot t.mapping s' ≠ 0 := by
        intro h0; exact hnot0 (by simp [h0])
      cases hidx : slot t.mapping s' with
      | zero => exact absurd hidx hne0
      | succ k =>
        rw [hidx] at hs_eq
        simp only [Nat.add_sub_cancel] at hs_eq
        simp [push, ← hs_eq, hρs]

theorem checkClosureNode_sound_handler {ct : ClosureTable} {l : Nat} {node : Node}
    {h : Target} {ρ' : Env}
    (hchk : checkClosureNode ct l node = true)
    (hh : node.handler = some h) :
    ClosureAt ct h.label ρ' := by
  simp only [checkClosureNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  intro s orig hm
  rw [hchk.2] at hm; cases hm

/-! ## Section 7: `SafePostExcV` combinators, `invoke_noPrivRef`, `HeapScoped`, `InterleavedAt.embed` -/

/-- Intersect a `SafePostExcV` derivation with a world-independent heap postcondition
from another `SafePostExcV` on the exact same term and starting heap (via `Step.det`). -/
theorem safePostExcV_and_heap_post {Ξ T : Fam} {Q : WPost} {R : WExcV}
    {P : Heap → Val → Prop} :
    ∀ {n : Nat} {W₁ W₂ : WorldT n} {h : Heap} {t : Tm},
      SafePostExcV Ξ T Q R n W₁ h t →
      SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ h' v => P h' v)
        (fun _ _ _ _ => True) n W₂ h t →
      SafePostExcV Ξ T (fun k V h' v => Q k V h' v ∧ P h' v) R n W₁ h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h1 _; exact h1
  | succ n ih =>
    intro W₁ W₂ h t h1 h2
    obtain ⟨hrf1, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    refine ⟨hrf1, ?_⟩
    rcases h1 with (⟨hv, hT, hQ⟩ | ⟨v, hra, hsc, hx, hR⟩) | ⟨U₁, h', t', hx1, hu1, step1, hh1, hs1⟩
    · rcases h2 with (⟨_, _, hP⟩ | ⟨v2, hra2, _, _, _⟩) | ⟨_, _, _, _, _, step2, _, _⟩
      · exact .inl (.inl ⟨hv, hT, hQ, hP⟩)
      · exact False.elim (by rw [raises_not_val hra2] at hv; cases hv)
      · exact False.elim (value_no_step hv step2)
    · exact .inl (.inr ⟨v, hra, hsc, hx, hR⟩)
    · rcases h2 with (⟨hv2, _, _⟩ | ⟨v2, hra2, _, _, _⟩) | ⟨U₂, h2', t2', _, _, step2, _, hs2⟩
      · exact False.elim (value_no_step hv2 step1)
      · exact False.elim (raises_no_step hra2 step1)
      · obtain ⟨rfl, rfl⟩ := Step_det step1 step2
        exact .inr ⟨U₁, h', t', hx1, hu1, step1, hh1, ih hs1 hs2⟩

/-- Record the witnessing `Steps` sequence on normal termination of `SafePostExcV`. -/
theorem safePostExcV_with_steps {Ξ T : Fam} {Q : WPost} {R : WExcV} :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm},
      SafePostExcV Ξ T Q R n W h t →
      SafePostExcV Ξ T (fun k V h' v => Q k V h' v ∧ ∃ steps, isVal v = true ∧ Steps steps h t h' v) R n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, hT, hQ⟩ | ⟨v, hra, hsc, hx, hR⟩) | ⟨U, h', t', hx, hu, step, hh, hs'⟩
    · exact .inl (.inl ⟨hv, hT, hQ, 0, hv, .refl⟩)
    · exact .inl (.inr ⟨v, hra, hsc, hx, hR⟩)
    · refine .inr ⟨U, h', t', hx, hu, step, hh, SafePostExcV.weaken ?_ (fun _ _ _ _ h => h) (ih hs')⟩
      intro _ _ h'' v ⟨hQ, steps, hv, hst⟩
      exact ⟨hQ, steps + 1, hv, .next step hst⟩

private theorem tmValsArgs_mem_iff {xs : List Tm} {v : Val} :
    v ∈ CallEffects.tmValsArgs xs ↔ ∃ x ∈ xs, v ∈ CallEffects.tmVals x := by
  induction xs with
  | nil => simp [CallEffects.tmValsArgs]
  | cons a rest ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hv⟩)
      · exact ⟨a, .inl rfl, h⟩
      · exact ⟨x, .inr hx, hv⟩
    · rintro ⟨x, rfl | hx, hv⟩
      · exact .inl hv
      · exact .inr ⟨x, hx, hv⟩

private theorem tmVals_parameters {n : Nat} {args : List Tm} {x : Val}
    (hx : x ∈ CallEffects.tmValsArgs (CallArguments.parameters n args)) :
    x ∈ CallEffects.tmValsArgs args := by
  induction n generalizing args with
  | zero => simp [CallArguments.parameters, CallEffects.tmValsArgs] at hx
  | succ n ih =>
    cases args with
    | nil =>
      simp only [CallArguments.parameters, CallEffects.tmValsArgs, CallEffects.tmVals, List.nil_append] at hx
      exact ih hx
    | cons a rest =>
      simp only [CallArguments.parameters, CallEffects.tmValsArgs, List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · exact .inl h1
      · exact .inr (ih h2)

/-- **Every `CallArguments.Invoke` preserves `NoPrivRef`**: if `cb`, `r`, and
every actual argument hold no reference into `Priv`, then the invoked term `res`
holds no reference into `Priv`. -/
theorem invoke_noPrivRef {Priv : Nat → Prop} {cb r : Val} {args : List Val} {res : Tm}
    (hi : CallArguments.Invoke ⟨cb, r, args⟩ res)
    (hcb : CallEffects.NoPrivRef Priv cb)
    (hr : CallEffects.NoPrivRef Priv r)
    (hargs : ∀ a ∈ args, CallEffects.NoPrivRef Priv a) :
    CallEffects.NoPrivRef Priv res := by
  cases hi with
  | @bound fs target r₀ pre oid _ _ =>
    intro x hx l hdl
    simp only [CallEffects.tmVals, List.mem_append] at hx
    rcases hx with (ht | hr0) | hpa
    · exact hcb x (by simp [CallEffects.tmVals, ht]) l hdl
    · exact hcb x (by simp [CallEffects.tmVals, hr0]) l hdl
    · rw [tmValsArgs_mem_iff] at hpa
      obtain ⟨a, ha, hxa⟩ := hpa
      rcases List.mem_append.mp ha with hp | hag
      · exact hcb x (by simp [CallEffects.tmVals, tmValsArgs_mem_iff]; right; right; right; exact ⟨a, hp, hxa⟩) l hdl
      · exact hargs a hag x hxa l hdl
  | @graph r args fs ar E K st caps kind rest comp oid _ _ _ =>
    intro x hx l hdl
    have hE : ∀ y ∈ CallEffects.tmValsArgs E, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m :=
      fun y hy => hcb y (by simp [CallEffects.tmVals, hy])
    have hcaps : ∀ y ∈ CallEffects.tmValsArgs caps, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m :=
      fun y hy => hcb y (by simp [CallEffects.tmVals, hy])
    have hargsAll : ∀ y ∈ CallEffects.tmValsArgs args, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m := by
      intro y hy
      obtain ⟨a, ha, hya⟩ := tmValsArgs_mem_iff.mp hy
      exact hargs a ha y hya
    unfold CallArguments.graphEntry at hx
    cases rest with
    | false =>
      simp only [CallEffects.tmVals, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hE x h1 l hdl
      · rw [tmValsArgs_mem_iff] at h2
        obtain ⟨a, ha, hxa⟩ := h2
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hr x hxa l hdl
        · rcases List.mem_append.mp ha with hp | hcs
          · exact hargsAll x (tmVals_parameters (tmValsArgs_mem_iff.mpr ⟨a, hp, hxa⟩)) l hdl
          · rcases List.mem_append.mp hcs with hc | hself
            · exact hcaps x (tmValsArgs_mem_iff.mpr ⟨a, hc, hxa⟩) l hdl
            · simp only [List.mem_singleton] at hself; subst hself; exact hcb x hxa l hdl
    | true =>
      simp only [CallEffects.tmVals, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | (h2 | h3)
      · have hdrop : ∀ y ∈ CallEffects.tmValsArgs (args.drop ar), y ∈ CallEffects.tmValsArgs args := by
          intro y hy
          obtain ⟨a, ha, hya⟩ := tmValsArgs_mem_iff.mp hy
          exact tmValsArgs_mem_iff.mpr ⟨a, List.mem_of_mem_drop ha, hya⟩
        exact hargsAll x (hdrop x h1) l hdl
      · exact hE x h2 l hdl
      · rw [tmValsArgs_mem_iff] at h3
        obtain ⟨a, ha, hxa⟩ := h3
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [CallEffects.tmVals] at hxa
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hr x hxa l hdl
          · rcases List.mem_append.mp ha with hp | hcs
            · exact hargsAll x (tmVals_parameters (tmValsArgs_mem_iff.mpr ⟨a, hp, hxa⟩)) l hdl
            · rcases List.mem_append.mp hcs with hc | hself
              · exact hcaps x (tmValsArgs_mem_iff.mpr ⟨a, hc, hxa⟩) l hdl
              · simp only [List.mem_singleton] at hself; subst hself; exact hcb x hxa l hdl

/-- Every `HeapOk` heap is `HeapScoped`: every stored value references only
locations `< h.length`. -/
theorem heapScoped_of_heapOk {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    CallEffects.HeapScoped h := by
  intro m _ v hv x hx l hdl
  have hrf : RefsOk W v := hok.refs_at hv
  have hmem_vals : x ∈ TolerantFrames.Reach.vals TolerantFrames.Reach.allC TolerantFrames.Reach.Realm.all true true v := by
    rw [← tmVals_eq_vals]; exact hx
  have hrfx : TolerantFrames.Reach.RefsOkN W x :=
    TolerantFrames.Reach.vals_refsOkN (TolerantFrames.Reach.RefsOk.refsOkN hrf) hmem_vals
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_role : ∀ {r}, roleAt W l = some r → l < h.length := by
    intro r hr
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hr).1
  rcases hdl with ⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, len, i, rfl⟩ | ⟨ls, rfl, hmem⟩ | ⟨f, buf, cs, rfl, hmem⟩
  · have hsr := hrfx (.slot k l) (TolerantFrames.Reach.slot_mem_refs (c := c) (i := i) (lookup_mem_pair hlk)) (by simp)
    simp only [RefOk] at hsr
    cases hr : roleAt W l with
    | none => rw [hr] at hsr; exact hsr.elim
    | some r => exact lt_of_role hr
  · have hsr := hrfx (.view l f len (fs.lookup arraySpineKey).isNone) (by simp [refs]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, _, hc⟩ := hsr.2; cases hc
    | some r => exact lt_of_role hrl
  · have hsr := hrfx (.elem l) (by simp [refs, spineRefs, hmem]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, hc⟩ := hsr; cases hc
    | some r => exact lt_of_role hrl
  · have hsr := hrfx (.elem l) (by simp [refs, hmem]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, hc⟩ := hsr; cases hc
    | some r => exact lt_of_role hrl

/-- **Embedding a nested `InterleavedAt` run into an enclosing `InterleavedAt`**. -/
theorem InterleavedAt.embed
    {own₁ own₂ : EffectSpec}
    {I₁ I₂ : Nat → Val → List Val → Heap → Heap → Prop}
    {n₁ n₂ : Nat} {modLoc₁ modLoc₂ : CallEffects.WorldPreds} {ρ₁ ρ₂ : Env}
    {h₀ h₁ h₂ : Heap} {noLeak₁ noLeak₂ : (Nat → Prop) → Prop} {owned₁ owned₂ : Nat → Prop}
    (hstart : InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned₁ h₁)
    (howned₁_lt : ∀ l, owned₁ l → l < h₁.length)
    (hlen01 : h₀.length ≤ h₁.length)
    (hI₂_len : ∀ k r args h_a h_b, k < n₂ → I₂ k r args h_a h_b → h_a.length ≤ h_b.length)
    (hown_le : ∀ l, l < h₀.length →
      (own₂.bnd modLoc₂ ρ₂ h₁ l).le (own₁.bnd modLoc₁ ρ₁ h₀ l) = true)
    (hown_keep : own₁.dflt = .keep → own₁.hasModState = false →
      own₂.dflt = .keep ∧ own₂.hasModState = false ∧
      ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
        own₂.bnd modLoc₂ ρ₂ h₁ l = .keep)
    (hnoLeak_emb : ∀ (Priv Extra : Nat → Prop),
      (∀ l, Priv l → l < h₀.length) →
      (∀ l, Extra l → h₀.length ≤ l) →
      (∀ l, l < h₀.length → ¬ Priv l → modLoc₁.modLoc l = false → (own₁.bnd modLoc₁ ρ₁ h₀ l).le .scalar = true) →
      noLeak₁ Priv →
      (own₂.dflt = .keep ∧ own₂.hasModState = false ∧
        ∀ l, l < h₁.length → ¬ Priv l → ¬ owned₁ l → own₂.bnd modLoc₂ ρ₂ h₁ l = .keep) ∨
      (noLeak₂ (fun l => Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)) ∧
        ∀ l, l < h₁.length → ¬ (Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)) → modLoc₂.modLoc l = false →
          (own₂.bnd modLoc₂ ρ₂ h₁ l).le .scalar = true))
    (hcb_step : ∀ owned_cur k r args h_a h_b,
      k < n₂ →
      InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_cur h_a →
      (∀ l, owned_cur l → l < h_a.length) →
      (∀ l, owned₁ l → owned_cur l) →
      (∀ l, l < h₁.length → owned_cur l → owned₁ l) →
      I₂ k r args h_a h_b →
      ∃ owned_next,
        (∀ l, owned_next l → l < h_b.length) ∧
        (∀ l, owned_cur l → owned_next l) ∧
        (∀ l, l < h₁.length → owned_next l → owned_cur l) ∧
        InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_next h_b)
    (hrun : InterleavedAt own₂ I₂ n₂ modLoc₂ ρ₂ h₁ noLeak₂ owned₂ h₂) :
    ∃ owned_end,
      (∀ l, owned_end l → l < h₂.length) ∧
      (∀ l, owned₁ l ∨ owned₂ l → owned_end l) ∧
      (∀ l, l < h₁.length → owned_end l → owned₁ l) ∧
      InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_end h₂ := by
  induction hrun with
  | refl =>
    exact ⟨owned₁, howned₁_lt, fun l h => h.elim id False.elim, fun _ _ ho => ho, hstart⟩
  | @ownStep owned₂_m owned₂_n h_a h_b h12 hown2 ih =>
    obtain ⟨owned_mid, hlt_mid, hsub_mid, hold_mid, hint_mid⟩ := ih
    obtain ⟨hsc2, hlen2, hmod2, hkeep2, hmono2, hnew2, hdef2, hcl2⟩ := hown2
    have hlen1a := InterleavedAt.length_le hI₂_len h12
    let owned_next : Nat → Prop := fun l => owned_mid l ∨ (owned₂_n l ∧ h_a.length ≤ l ∧ l < h_b.length)
    have hown1 : own₁.OwnStep modLoc₁ ρ₁ h₀ owned_mid owned_next h_a h_b noLeak₁ := by
      refine ⟨hsc2, hlen2, ?_, ?_, fun _ => .inl, fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
      · intro l v hlt0 hva
        obtain ⟨v', hvb, hch2⟩ := hmod2 l v (Nat.lt_of_lt_of_le hlt0 hlen01) hva
        have hch1 := hch2.mono (hown_le l hlt0)
        exact ⟨v', hvb, Change.Holds.trans hlen01 (Change.Holds.refl _ _ _) hch1⟩
      · intro l hlta hk0 hd1 hm1 hno_mid
        obtain ⟨hd2, hm2, hk2⟩ := hown_keep hd1 hm1
        have hno1 : ¬ owned₁ l := fun ho => hno_mid (hsub_mid l (.inl ho))
        have hno2 : ¬ owned₂_m l := fun ho => hno_mid (hsub_mid l (.inr ho))
        apply hkeep2 l hlta _ hd2 hm2 hno2
        intro hlt1
        if hlt0 : l < h₀.length then
          have hle := hown_le l hlt0
          rw [hk0 hlt0] at hle
          cases h2b : own₂.bnd modLoc₂ ρ₂ h₁ l <;> simp [h2b, Change.le, Change.rank] at hle ⊢
        else
          exact hk2 l (Nat.le_of_not_lt hlt0) hlt1 hno1
      · intro hd1 hm1 l hge hlt
        obtain ⟨hd2, hm2, _⟩ := hown_keep hd1 hm1
        exact .inr ⟨hdef2 hd2 hm2 l hge hlt, hge, hlt⟩
      · intro Priv Extra hPlt hEge hPcov hnl1 hcl_a
        rcases hnoLeak_emb Priv Extra hPlt (fun l he => (hEge l he).1) hPcov hnl1 with ⟨hd2, hm2, hall_keep⟩ | ⟨hnl2, hcov2⟩
        · intro m hltb hnpb v hvb
          have hma : m < h_a.length :=
            if h : m < h_a.length then h
            else False.elim (hnpb (.inr (.inl (.inr ⟨hdef2 hd2 hm2 m (Nat.le_of_not_lt h) hltb, Nat.le_of_not_lt h, hltb⟩))))
          have hnpP : ¬ Priv m := fun hp => hnpb (.inl hp)
          have hnpM : ¬ owned_mid m := fun hm => hnpb (.inr (.inl (.inl hm)))
          have hnpE : ¬ Extra m := fun he => hnpb (.inr (.inr he))
          have hno1 : ¬ owned₁ m := fun ho => hnpM (hsub_mid m (.inl ho))
          have hno2 : ¬ owned₂_m m := fun ho => hnpM (hsub_mid m (.inr ho))
          have hkeep_m : h_b[m]? = h_a[m]? :=
            hkeep2 m hma (fun hlt1 => hall_keep m hlt1 hnpP hno1) hd2 hm2 hno2
          rw [hkeep_m] at hvb
          intro x hx l hdl hpl
          rcases hpl with hp | (hm | ⟨_, hgea, _⟩) | he
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inl hp)
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inr (.inl hm))
          · have hltl := hsc2 m hma v hvb x hx l hdl
            omega
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inr (.inr he))
        · let Priv' : Nat → Prop := fun l => Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)
          let Extra' : Nat → Prop := fun l => (owned_mid l ∨ Extra l) ∧ h₁.length ≤ l
          have hPlt' : ∀ l, Priv' l → l < h₁.length := fun l hp =>
            hp.elim (fun h => Nat.lt_of_lt_of_le (hPlt l h) hlen01) (fun h => h.2)
          have hEge' : ∀ l, Extra' l → h₁.length ≤ l ∧ l < h_a.length := fun l ⟨hmo, hge⟩ =>
            ⟨hge, hmo.elim (hlt_mid l) (fun he => (hEge l he).2)⟩
          have hiff : ∀ l, (Priv' l ∨ owned₂_m l ∨ Extra' l) ↔ (Priv l ∨ owned_mid l ∨ Extra l) := by
            intro l
            constructor
            · rintro (hp | ho2 | ⟨hmo, _⟩)
              · rcases hp with hp | ⟨ho1 | he, _⟩
                · exact .inl hp
                · exact .inr (.inl (hsub_mid l (.inl ho1)))
                · exact .inr (.inr he)
              · exact .inr (.inl (hsub_mid l (.inr ho2)))
              · exact hmo.elim (fun hm => .inr (.inl hm)) (fun he => .inr (.inr he))
            · rintro (hp | hm | he)
              · exact .inl (.inl hp)
              · by_cases hlt1 : l < h₁.length
                · exact .inl (.inr ⟨.inl (hold_mid l hlt1 hm), hlt1⟩)
                · exact .inr (.inr ⟨.inl hm, Nat.le_of_not_lt hlt1⟩)
              · by_cases hlt1 : l < h₁.length
                · exact .inl (.inr ⟨.inr he, hlt1⟩)
                · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlt1⟩)
          have hcl_a' : CallEffects.ClosedOutRef h_a (fun l => Priv' l ∨ owned₂_m l ∨ Extra' l) := by
            intro a ha hnp u hu y hy b hdb hp
            exact hcl_a a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
          have hcl_b' := hcl2 Priv' Extra' hPlt' hEge' hcov2 hnl2 hcl_a'
          have hiff2 : ∀ l, (Priv' l ∨ owned₂_n l ∨ Extra' l) ↔ (Priv l ∨ owned_next l ∨ Extra l) := by
            intro l
            constructor
            · rintro (hp | ho2n | he)
              · rcases (hiff l).mp (.inl hp) with a | a | a
                · exact .inl a
                · exact .inr (.inl (.inl a))
                · exact .inr (.inr a)
              · rcases hnew2 l ho2n with ho2m | hnew
                · exact .inr (.inl (.inl (hsub_mid l (.inr ho2m))))
                · exact .inr (.inl (.inr ⟨ho2n, hnew⟩))
              · rcases (hiff l).mp (.inr (.inr he)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (.inl a))
                · exact .inr (.inr a)
            · rintro (hp | (hm | ⟨ho2n, _⟩) | he)
              · rcases (hiff l).mpr (.inl hp) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
              · rcases (hiff l).mpr (.inr (.inl hm)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
              · exact .inr (.inl ho2n)
              · rcases (hiff l).mpr (.inr (.inr he)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
          intro m hltb hnpb v hvb x hx l hdl hpl
          exact hcl_b' m hltb (fun h => hnpb ((hiff2 m).mp h)) v hvb x hx l hdl ((hiff2 l).mpr hpl)
    refine ⟨owned_next, ?_, ?_, ?_, .ownStep hint_mid hown1⟩
    · intro l hl
      rcases hl with hm | ⟨_, _, hltb⟩
      · exact Nat.lt_of_lt_of_le (hlt_mid l hm) hlen2
      · exact hltb
    · intro l hl
      rcases hl with ho1 | ho2n
      · exact .inl (hsub_mid l (.inl ho1))
      · rcases hnew2 l ho2n with ho2m | hnew
        · exact .inl (hsub_mid l (.inr ho2m))
        · exact .inr ⟨ho2n, hnew⟩
    · intro l hlt1 hl
      rcases hl with hm | ⟨_, hgea, _⟩
      · exact hold_mid l hlt1 hm
      · omega
  | @cbStep owned₂_m k r args h_a h_b h12 hk hI2 ih =>
    obtain ⟨owned_mid, hlt_mid, hsub_mid, hold_mid, hint_mid⟩ := ih
    obtain ⟨owned_next, hlt_next, hsub_next, hold_next, hint_next⟩ :=
      hcb_step owned_mid k r args h_a h_b hk hint_mid hlt_mid (fun l h => hsub_mid l (.inl h)) hold_mid hI2
    exact ⟨owned_next, hlt_next, fun l h => hsub_next l (hsub_mid l h), fun l hlt1 hn => hold_mid l hlt1 (hold_next l hlt1 hn), hint_next⟩

/-! ## Section 8: Generalized `EffectSpec.coversWith`, `regionDisjointAt`, and bound checks -/

/-- Sufficient check that `s₁` entails `s₂` given any sound region-disjointness
oracle `disj`. -/
def coversWith (disj : EffectRegion → EffectRegion → Bool) (s₁ s₂ : EffectSpec) : Bool :=
  s₁ == s₂ ||
  (s₁.entries.all (fun (r₁, c₁) =>
    c₁ == .keep ||
    s₂.entries.any (fun (r₂, c₂) => r₁.sub r₂ && c₁.le c₂) ||
    (c₁.le s₂.dflt && s₂.entries.all fun (r₂, c₂) => c₁.le c₂ || disj r₁ r₂)) &&
   s₁.dflt.le s₂.dflt &&
   s₂.entries.all fun (r₂, c₂) =>
     s₁.dflt.le c₂ || s₁.entries.any fun (r₁, _) => r₂.sub r₁)

theorem coversWith_sound {n : Nat} {W : WorldT n} {h : Heap} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {disj : EffectRegion → EffectRegion → Bool} {s₁ s₂ : EffectSpec}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hdisj : ∀ r₁ r₂ l, l < h.length → disj r₁ r₂ = true → r₁.mem modLoc ρ h l = true → r₂.mem modLoc ρ h l = false)
    (hc : coversWith disj s₁ s₂ = true) (l : Nat) (hlt : l < h.length) :
    (s₁.bnd modLoc ρ h l).le (s₂.bnd modLoc ρ h l) = true := by
  have hcls := Footprints.intrinsicClasses_ok hok hρ
  simp only [coversWith, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | hc
  · exact Change.le_refl _
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hc
  unfold EffectSpec.bnd
  cases hcov1 : s₁.cov modLoc ρ h l with
  | nil =>
    cases hcov2 : s₂.cov modLoc ρ h l with
    | nil => exact hdflt
    | cons c₂ cs₂ =>
      have hc2_mem : c₂ ∈ s₂.cov modLoc ρ h l := by rw [hcov2]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc2_mem
      obtain ⟨⟨r₂, c₂'⟩, ⟨hmem2, hr2m⟩, rfl⟩ := hc2_mem
      have h2' := h2 (r₂, c₂') hmem2
      simp only [Bool.or_eq_true, List.any_eq_true] at h2'
      rcases h2' with hle | ⟨⟨r₁, c₁⟩, hmem1, hsub⟩
      · exact change_le_trans' hle (le_maxChanges_of_mem' (by simp))
      · have hr1m : r₁.mem modLoc ρ h l = true := EffectRegion.sub_sound hcls hsub hlt hr2m
        have hc1_mem : c₁ ∈ s₁.cov modLoc ρ h l :=
          List.mem_map.mpr ⟨(r₁, c₁), List.mem_filter.mpr ⟨hmem1, hr1m⟩, rfl⟩
        rw [hcov1] at hc1_mem; cases hc1_mem
  | cons c₁ cs₁ =>
    apply CallEffects.maxChanges_le_of_all
    intro c hc_mem
    rw [← hcov1] at hc_mem
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨r₁, c₁'⟩, ⟨hmem1, hr1m⟩, rfl⟩ := hc_mem
    have h1' := h1 (r₁, c₁') hmem1
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h1'
    rcases h1' with (rfl | ⟨⟨r₂, c₂⟩, hmem2, hsub, hle⟩) | ⟨hd, hall2⟩
    · cases s₂.cov modLoc ρ h l <;> simp [Change.le, Change.rank]
    · have hr2m : r₂.mem modLoc ρ h l = true := EffectRegion.sub_sound hcls hsub hlt hr1m
      have hc2_mem : c₂ ∈ s₂.cov modLoc ρ h l :=
        List.mem_map.mpr ⟨(r₂, c₂), List.mem_filter.mpr ⟨hmem2, hr2m⟩, rfl⟩
      cases hcov2 : s₂.cov modLoc ρ h l with
      | nil => rw [hcov2] at hc2_mem; cases hc2_mem
      | cons d ds =>
        rw [hcov2] at hc2_mem
        exact change_le_trans' hle (le_maxChanges_of_mem' hc2_mem)
    · cases hcov2 : s₂.cov modLoc ρ h l with
      | nil => exact hd
      | cons d ds =>
        have hd_mem : d ∈ s₂.cov modLoc ρ h l := by rw [hcov2]; simp
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hd_mem
        obtain ⟨⟨r₂, c₂⟩, ⟨hmem2, hr2m⟩, rfl⟩ := hd_mem
        rcases hall2 (r₂, c₂) hmem2 with hle | hdj
        · exact change_le_trans' hle (le_maxChanges_of_mem' (by simp))
        · have hf := hdisj r₁ r₂ l hlt hdj hr1m
          rw [hf] at hr2m; cases hr2m

/-- Whether `R` is a direct own-location region of an `owned`/`ownedArr`/`freshFields` slot. -/
def isLocalEffectRegion (owned ownedArr freshF : List Nat) : EffectRegion → Bool
  | .base r => Confinement.localRegion owned ownedArr freshF r
  | _ => false

/-- Whether `R` is a direct `Priv`-owned region (strictly inside `ConfinedAt`'s `Priv`). -/
def isPrivOwnedRegion (owned ownedArr : List Nat) : EffectRegion → Bool
  | .base (.field x fk) | .base (.path x [] fk) =>
      if fk == arraySpineKey then ownedArr.contains x else owned.contains x
  | .base (.fields x) | .base (.pathFields x []) => owned.contains x
  | .base (.spine x []) | .base (.cells x) | .base (.pathCells x []) => ownedArr.contains x
  | _ => false

/-- Root slot of an `EffectRegion` when all its locations are reachable from that slot. -/
def effectRegionRoot : EffectRegion → Option Nat
  | .base r => Confinement.regionRootOf r
  | .reach x _ => some x
  | .modState => none
  | .fields => none

/-- Sound region-disjointness oracle at a CFG node with `LocalConfinement` state
`(width, owned, ownedArr, freshF, holders, pub)`. -/
def regionDisjointAt (width : Nat) (owned ownedArr freshF holders pub : List Nat)
    (R₁ R₂ : EffectRegion)
    (isKeptPub : EffectRegion → Bool := fun _ => false) : Bool :=
  let isPub (R : EffectRegion) : Bool :=
    (match effectRegionRoot R with | some x => pub.contains x | none => false) || isKeptPub R
  let isNonHolder : EffectRegion → Bool
    | .base r => Confinement.outsideRegion width holders r
    | .reach x _ => x < width && !holders.contains x
    | .modState => false
    | .fields => false
  (R₁.wf && R₂.wf && R₁.disjoint R₂) ||
  (isLocalEffectRegion owned ownedArr freshF R₁ && isPub R₂) ||
  (isLocalEffectRegion owned ownedArr freshF R₂ && isPub R₁) ||
  (isPrivOwnedRegion owned ownedArr R₁ && isNonHolder R₂) ||
  (isPrivOwnedRegion owned ownedArr R₂ && isNonHolder R₁) ||
  (R₁ == .modState && isPub R₂) ||
  (R₂ == .modState && isPub R₁)

private theorem noPriv_stepVal {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv)
    {s : String} {v w : Val} (hv : Confinement.NoPriv Priv v) (hw : w ∈ CallEffects.stepVal h s v) :
    Confinement.NoPriv Priv w := by
  unfold CallEffects.stepVal at hw
  split at hw
  · obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hw
    cases opt with
    | none => cases hval
    | some loc =>
      simp only [Option.bind_some] at hval
      have hnp_loc : ¬ Priv loc :=
        Confinement.outsideRegion_not_priv (ρ := fun _ => v) (width := 1) (holders := [])
          hcl (fun _ _ _ => hv) (r := .cells 0) (by simp [Confinement.outsideRegion])
          (by simp [Region.mem, hopt])
      have hlt_loc : loc < h.length := (List.getElem?_eq_some_iff.mp hval).1
      exact hcl loc hlt_loc hnp_loc w hval
  · cases hlk : (Footprints.fieldsOf v).lookup (.str s) with
    | none => rw [hlk] at hw; cases hw
    | some loc =>
      rw [hlk] at hw
      dsimp only at hw
      cases hv' : h[loc]? with
      | none => rw [hv'] at hw; cases hw
      | some u =>
        rw [hv'] at hw
        simp only [List.mem_singleton] at hw; subst hw
        have hnp_loc : ¬ Priv loc := hv.of_next (a := .key (.str s)) hlk
        have hlt_loc : loc < h.length := (List.getElem?_eq_some_iff.mp hv').1
        exact hcl loc hlt_loc hnp_loc w hv'

private theorem noPriv_reachVals {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv) :
    ∀ (p : List String) {v u : Val}, Confinement.NoPriv Priv v → u ∈ CallEffects.reachVals h v p →
      Confinement.NoPriv Priv u
  | [], _, _, hv, hu => by
      simp only [CallEffects.reachVals, List.foldl_nil, List.mem_singleton] at hu
      subst hu; exact hv
  | s :: rest, v, u, hv, hu => by
    have ⟨w, hw, hu'⟩ := (CallEffects.reachVals_append h v [s] rest u).mp hu
    have hw' : w ∈ CallEffects.stepVal h s v := by simpa [CallEffects.reachVals] using hw
    exact noPriv_reachVals hcl rest (noPriv_stepVal hcl hv hw') hu'

theorem noPriv_reachMem {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv)
    {ρ : Env} {x : Nat} {acc : List CallEffects.AccPath} {l : Nat}
    (hx : Confinement.NoPriv Priv (ρ x)) (hm : CallEffects.reachMem acc ρ h x l = true) :
    ¬ Priv l := by
  simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm
  obtain ⟨e, -, v, hvMem, hloc⟩ := hm
  have hdv : Confinement.NoPriv Priv v := noPriv_reachVals hcl e.path hx hvMem
  unfold CallEffects.accEntryLocs at hloc
  rcases List.mem_append.mp hloc with hf | ha
  · obtain ⟨f, -, hlk⟩ := List.mem_filterMap.mp hf
    exact hdv.of_next (a := .key (.str f)) hlk
  · split at ha
    · simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, id_eq] at ha
      rcases ha with (hlk | hds) | ⟨o, ho, rfl⟩
      · exact hdv.of_next (a := .key arraySpineKey) hlk
      · exact hdv.of_next (a := .view) hds
      · exact Confinement.outsideRegion_not_priv (ρ := fun _ => v) (width := 1) (holders := [])
          hcl (fun _ _ _ => hdv) (r := .cells 0) (by simp [Confinement.outsideRegion])
          (by simp [Region.mem, ho])
    · cases ha

theorem privOwnedRegion_mem_priv {h : Heap} {ρ : Env} {owned ownedArr : List Nat}
    {Priv : Nat → Prop}
    (hof : Confinement.OwnedFields ρ owned Priv)
    (hoa : Confinement.OwnedArrays h ρ ownedArr Priv)
    {R : EffectRegion} (hp : isPrivOwnedRegion owned ownedArr R = true)
    {l : Nat} (hm : R.mem modLoc ρ h l = true) : Priv l := by
  cases R with
  | base r =>
    cases r with
    | field x fk =>
      simp only [isPrivOwnedRegion] at hp
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      split at hp
      · rename_i heq
        have hfk : fk = arraySpineKey := by simpa using heq
        subst hfk
        have hx := List.contains_iff_mem.mp hp
        have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
          cases hρx : ρ x with
          | objAt fs c oid => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
          | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
        exact (hoa x hx).1 l hel
      · rename_i hne
        have hne' : fk ≠ arraySpineKey := fun h => hne (by simp [h])
        exact hof x (List.contains_iff_mem.mp hp) l (by
          simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter]
          exact ⟨(fk, l), ⟨lookup_mem_pair hm, by simp [hne']⟩, rfl⟩)
    | fields x =>
      simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
      simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hm
      exact hof x hp l hm
    | spine x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        exact (hoa x hp).1 l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | cells x =>
      simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
      simp only [EffectRegion.mem, Region.mem, List.contains_iff_mem] at hm
      exact (hoa x hp).2.1 l hm
    | path x p fk =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        split at hp
        · rename_i heq
          have hfk : fk = arraySpineKey := by simpa using heq
          subst hfk
          have hx := List.contains_iff_mem.mp hp
          have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
            cases hρx : ρ x with
            | objAt fs c oid => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
            | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
          exact (hoa x hx).1 l hel
        · rename_i hne
          have hne' : fk ≠ arraySpineKey := fun h => hne (by simp [h])
          exact hof x (List.contains_iff_mem.mp hp) l (by
            simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter]
            exact ⟨(fk, l), ⟨lookup_mem_pair hm, by simp [hne']⟩, rfl⟩)
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff] at hm
        exact hof x hp l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | pathCells x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
        exact (hoa x hp).2.1 l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | _ => simp [isPrivOwnedRegion] at hp
  | _ => simp [isPrivOwnedRegion] at hp

theorem regionDisjointAt_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    {isKeptPub : EffectRegion → Bool}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedAt conf width node ρ h₀.length h)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h)
    {R₁ R₂ : EffectRegion}
    (hdj : regionDisjointAt (width node) (conf.at node).owned (conf.at node).ownedArr
      (conf.at node).freshFields (conf.at node).holders (conf.at node).publicSlots R₁ R₂ isKeptPub = true)
    {l : Nat} (hlt : l < h.length) (hm₁ : R₁.mem (CallEffects.WorldPreds.ofWorld W) ρ h l = true)
    (hkeptPub : ∀ R l', isKeptPub R = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
      intro _ _ h; cases h) :
    R₂.mem (CallEffects.WorldPreds.ofWorld W) ρ h l = false := by
  obtain ⟨Priv, hbd, hcl, hof, hoa, -, hhl, -⟩ := hconf
  have hpub_mem : ∀ R l', ((match effectRegionRoot R with | some x => (conf.at node).publicSlots.contains x | none => false) = true ∨ isKeptPub R = true) →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
    intro R l' hp hRm
    rcases hp with hp | hkp
    · cases hrt : effectRegionRoot R with
      | none => rw [hrt] at hp; cases hp
      | some x =>
        rw [hrt] at hp
        have hx_mem : x ∈ (conf.at node).publicSlots := List.contains_iff_mem.mp hp
        have hne : (conf.at node).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
        obtain ⟨hocl, hox⟩ := hold.1 hne
        cases R with
        | base r =>
          exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm
        | reach y acc =>
          simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
          exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm
        | modState | fields => cases hrt
    · exact hkeptPub R l' hkp hRm
  have hlocal_ge : ∀ R l', isLocalEffectRegion (conf.at node).owned (conf.at node).ownedArr
      (conf.at node).freshFields R = true → R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → h₀.length ≤ l' := by
    intro R l' hl hRm
    cases R with
    | base r => exact LocalConfinement.localRegion_mem_ge (fun l h => (hbd l h).1) hof hoa hold.2 (by simpa [isLocalEffectRegion] using hl) hRm
    | _ => cases hl
  have hnonh_not_priv : ∀ (R : EffectRegion) (l' : Nat),
      (match R with
        | .base r => Confinement.outsideRegion (width node) (conf.at node).holders r
        | .reach x _ => x < width node && !(conf.at node).holders.contains x
        | .modState => false
        | .fields => false) = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ¬ Priv l' := by
    intro R l' hnh hRm
    cases R with
    | base r =>
      exact Confinement.outsideRegion_not_priv hcl hhl hnh hRm
    | reach x acc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnh
      have hnot_h : x ∉ (conf.at node).holders := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnh; cases hnh.2
      exact noPriv_reachMem hcl (hhl x hnh.1 hnot_h) hRm
    | modState | fields => cases hnh
  cases hm₂ : R₂.mem (CallEffects.WorldPreds.ofWorld W) ρ h l with
  | false => rfl
  | true =>
    exfalso
    simp only [regionDisjointAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdj
    rcases hdj with (((((⟨⟨hwf1, hwf2⟩, h0⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨rfl, h2⟩) | ⟨rfl, h2⟩
    · exact EffectRegion.disjoint_sound hok hρ hρ (CallEffects.WorldPreds.fieldOk_ofWorld W) hwf1 hwf2 h0 hlt hm₁ hm₂
    · have := hlocal_ge R₁ l h1 hm₁; have := (hpub_mem R₂ l h2 hm₂).1; omega
    · have := hlocal_ge R₂ l h1 hm₂; have := (hpub_mem R₁ l h2 hm₁).1; omega
    · exact hnonh_not_priv R₂ l h2 hm₂ (privOwnedRegion_mem_priv hof hoa h1 hm₁)
    · exact hnonh_not_priv R₁ l h2 hm₁ (privOwnedRegion_mem_priv hof hoa h1 hm₂)
    · have := ModuleOwnership.oldPublic_not_isConfined hroles (hpub_mem R₂ l h2 hm₂)
      simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld] at hm₁; rw [this] at hm₁; cases hm₁
    · have := ModuleOwnership.oldPublic_not_isConfined hroles (hpub_mem R₁ l h2 hm₁)
      simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld] at hm₂; rw [this] at hm₂; cases hm₂

/-- Drop `Priv`-owned heap-free `.keep` entries from `sp`; when an inline
callback is anchored (`cbSlot ∉ holders`, inert params), `AnchStep` preserves
every `Priv` location directly so `extra` only needs to be within the remaining
bound. -/
def stripPrivKeep (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  { sp with entries := sp.entries.filter fun (R, ch) =>
      !(ch == .keep && regionReadsNoHeap R && isPrivOwnedRegion nc.owned nc.ownedArr R) }

/-- Check that `sub` is within `sup` at a CFG node with `LocalConfinement` state. -/
def checkWithinBound (width : Nat) (nc : LocalConfinement.NodeConf) (sub sup : EffectSpec)
    (isKeptPub : EffectRegion → Bool := fun _ => false) : Bool :=
  coversWith (fun R₁ R₂ => regionDisjointAt width nc.owned nc.ownedArr nc.freshFields nc.holders nc.publicSlots R₁ R₂ isKeptPub) sub sup

theorem checkWithinBound_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    {sub sup : EffectSpec}
    {isKeptPub : EffectRegion → Bool}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedAt conf width node ρ h₀.length h)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h)
    (hchk : checkWithinBound (width node) (conf.at node) sub sup isKeptPub = true)
    (l : Nat) (hlt : l < h.length)
    (hkeptPub : ∀ R l', isKeptPub R = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
      intro _ _ h; cases h) :
    (sub.bnd (CallEffects.WorldPreds.ofWorld W) ρ h l).le (sup.bnd (CallEffects.WorldPreds.ofWorld W) ρ h l) = true :=
  coversWith_sound hok hρ (fun _ _ _ hlt' hdj hm => regionDisjointAt_sound hok hρ hroles hconf hold hdj hlt' hm hkeptPub) hchk l hlt

/-- Direct own-location `.keep` entries contributed by `freshOwnedSlots` under
`Anchored` + inert callback parameters. -/
def freshKeepEntries (owned ownedArr : List Nat) (freshOwnedSlots : List Nat) :
    List (EffectRegion × Change) :=
  freshOwnedSlots.flatMap fun s =>
    (if owned.contains s then [(.base (.fields s), .keep)] else []) ++
    (if ownedArr.contains s then [(.base (.spine s []), .keep), (.base (.cells s), .keep)] else [])

/-- Whether every access-path node in `acc_in` shifted by prefix `pfx` is covered
by an entry in `acc_out` (same path, superset of keys, array flag implied). -/
def accSubsetAt (pfx : List String) (acc_in acc_out : List CallEffects.AccPath) : Bool :=
  acc_in.all fun e =>
    acc_out.any fun e' =>
      e'.path == pfx ++ e.path &&
      e.keys.all (fun k => e'.keys.contains k) &&
      (!e.array || e'.array)

/-- Top-down search along proved `HeapLinks` (alias links and field-read links)
showing that `reach s_in acc_in` is a sub-reach of `reach s_out acc_out` (walking
from `curSlot` at `curPath`, initialized at `s_out`, `[]`). Every traversed field
read must be declared at `curPath` in `acc_out`, so keeping `reach s_out acc_out`
keeps every field link along the chain intact at every intermediate heap. -/
def subReachFrom (links : HeapLinks.Links) (acc_out : List CallEffects.AccPath)
    (s_in : Nat) (acc_in : List CallEffects.AccPath) : Nat → Nat → List String → Bool
  | 0, _, _ => false
  | fuel + 1, curSlot, curPath =>
    (curSlot == s_in && accSubsetAt curPath acc_in acc_out) ||
    links.any fun lk =>
      if lk.alias then
        (lk.cell == curSlot && subReachFrom links acc_out s_in acc_in fuel lk.value curPath) ||
        (lk.value == curSlot && subReachFrom links acc_out s_in acc_in fuel lk.cell curPath)
      else if !lk.optional && lk.cell == curSlot then
        match lk.field with
        | .str f =>
          f != "[*]" &&
          (acc_out.any fun e => e.path == curPath && e.keys.contains f) &&
          subReachFrom links acc_out s_in acc_in fuel lk.value (curPath ++ [f])
        | .sym _ => false
      else false

private theorem reachVals_append (h : Heap) (v : Val) (p q : List String) :
    CallEffects.reachVals h v (p ++ q) =
      (CallEffects.reachVals h v p).flatMap fun u => CallEffects.reachVals h u q := by
  unfold CallEffects.reachVals
  rw [List.foldl_append]
  have go : ∀ (q : List String) (vs : List Val),
      q.foldl (fun ws step => ws.flatMap (CallEffects.stepVal h step)) vs =
      vs.flatMap fun u => q.foldl (fun ws step => ws.flatMap (CallEffects.stepVal h step)) [u] := by
    intro q
    induction q with
    | nil => intro vs; simp
    | cons step rest ih =>
      intro vs
      simp only [List.foldl_cons]
      rw [ih (vs.flatMap (CallEffects.stepVal h step))]
      have h1 : ∀ u, rest.foldl (fun ws s => ws.flatMap (CallEffects.stepVal h s))
          ([u].flatMap (CallEffects.stepVal h step)) =
          (CallEffects.stepVal h step u).flatMap fun w =>
            rest.foldl (fun ws s => ws.flatMap (CallEffects.stepVal h s)) [w] := by
        intro u; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact ih _
      rw [List.flatMap_assoc]
      congr 1; funext u; exact (h1 u).symm
  exact go q (p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h step)) [v])

private theorem accEntryLocs_sub {h : Heap} {e e' : CallEffects.AccPath} {u : Val} {m : Nat}
    (hkeys : e.keys.all (fun k => e'.keys.contains k) = true)
    (harr : (!e.array || e'.array) = true)
    (hm : m ∈ CallEffects.accEntryLocs h e u) :
    m ∈ CallEffects.accEntryLocs h e' u := by
  simp only [CallEffects.accEntryLocs, List.mem_append, List.mem_filterMap] at hm ⊢
  rcases hm with ⟨k, hk, hlk⟩ | ha
  · left
    exact ⟨k, List.contains_iff_mem.mp (List.all_eq_true.mp hkeys k hk), hlk⟩
  · right
    cases he : e.array with
    | false => simp [he] at ha
    | true =>
      rw [he] at harr ha
      have he' : e'.array = true := by simpa using harr
      simpa [he'] using ha

theorem subReachFrom_sound {links : HeapLinks.Links} {acc_out acc_in : List CallEffects.AccPath}
    {s_out s_in : Nat} {ρ : Env} {h_s h₁ : Heap}
    (hlinks : HeapLinks.Holds links ρ h_s)
    (hkeep : ∀ lf, CallEffects.reachMem acc_out ρ h_s s_out lf = true → h₁[lf]? = h_s[lf]?) :
    ∀ fuel curSlot curPath,
      ρ curSlot ∈ CallEffects.reachVals h_s (ρ s_out) curPath →
      ρ curSlot ∈ CallEffects.reachVals h₁ (ρ s_out) curPath →
      subReachFrom links acc_out s_in acc_in fuel curSlot curPath = true →
      ∀ m, CallEffects.reachMem acc_in ρ h₁ s_in m = true →
        CallEffects.reachMem acc_out ρ h₁ s_out m = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [subReachFrom] at h
  | succ fuel ih =>
    intro curSlot curPath hmem_s hmem_1 hsub m hm_in
    simp only [subReachFrom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hsub
    rcases hsub with ⟨rfl, hacc⟩ | ⟨lk, hlk_mem, hstep⟩
    · simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm_in ⊢
      obtain ⟨e, he_mem, u, hu_mem, hm_loc⟩ := hm_in
      have h1 := List.all_eq_true.mp hacc e he_mem
      obtain ⟨e', he'_mem, hcond⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hpath, hkeys⟩, harr⟩ := hcond
      refine ⟨e', he'_mem, u, ?_, accEntryLocs_sub hkeys harr hm_loc⟩
      rw [hpath, reachVals_append]
      exact List.mem_flatMap.mpr ⟨ρ curSlot, hmem_1, hu_mem⟩
    · have hlk := hlinks lk hlk_mem
      cases hal : lk.alias with
      | true =>
        rw [hal] at hstep
        simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hstep
        simp only [hal, ↓reduceIte] at hlk
        rcases hstep with ⟨rfl, hrec⟩ | ⟨rfl, hrec⟩
        · exact ih lk.value curPath (hlk ▸ hmem_s) (hlk ▸ hmem_1) hrec m hm_in
        · exact ih lk.cell curPath (hlk.symm ▸ hmem_s) (hlk.symm ▸ hmem_1) hrec m hm_in
      | false =>
        rw [hal] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · rename_i hcf
          simp only [Bool.not_eq_true'] at hcf
          obtain ⟨hnotopt, rfl⟩ := hcf
          cases hfld : lk.field with
          | sym _ => rw [hfld] at hstep; cases hstep
          | str f =>
            rw [hfld] at hstep
            simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hstep
            obtain ⟨⟨hne_star, ⟨e, he_mem, he_path, hf_in⟩⟩, hrec⟩ := hstep
            simp only [hal, Bool.false_eq_true, ↓reduceIte, hnotopt, hfld] at hlk
            obtain ⟨flds, cc, oid, lf, hobj, hlf_lk, hlf_val⟩ := hlk
            have hlf_fields : (Footprints.fieldsOf (ρ lk.cell)).lookup (.str f) = some lf := by
              simpa [hobj, Footprints.fieldsOf] using hlf_lk
            have hlf_reach : CallEffects.reachMem acc_out ρ h_s s_out lf = true := by
              simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem]
              refine ⟨e, he_mem, ρ lk.cell, he_path ▸ hmem_s, ?_⟩
              simp only [CallEffects.accEntryLocs, List.mem_append, List.mem_filterMap]
              exact .inl ⟨f, hf_in, hlf_fields⟩
            have hlf_eq : h₁[lf]? = some (ρ lk.value) := (hkeep lf hlf_reach).trans hlf_val
            have hstep_s : ρ lk.value ∈ CallEffects.stepVal h_s f (ρ lk.cell) := by
              simp [CallEffects.stepVal, hne_star, hlf_fields, hlf_val]
            have hstep_1 : ρ lk.value ∈ CallEffects.stepVal h₁ f (ρ lk.cell) := by
              simp [CallEffects.stepVal, hne_star, hlf_fields, hlf_eq]
            have hmem_s' : ρ lk.value ∈ CallEffects.reachVals h_s (ρ s_out) (curPath ++ [f]) := by
              rw [reachVals_append]
              exact List.mem_flatMap.mpr ⟨ρ lk.cell, hmem_s, by simp [CallEffects.reachVals, hstep_s]⟩
            have hmem_1' : ρ lk.value ∈ CallEffects.reachVals h₁ (ρ s_out) (curPath ++ [f]) := by
              rw [reachVals_append]
              exact List.mem_flatMap.mpr ⟨ρ lk.cell, hmem_1, by simp [CallEffects.reachVals, hstep_1]⟩
            exact ih lk.value (curPath ++ [f]) hmem_s' hmem_1' hrec m hm_in
        · cases hstep

/-- Check that every entry of `B_outer` (augmented with `freshOwnedSlots` kept
by `Anchored` and sub-reach chains in `links`) is within `B_inner` (`B_outer.bnd ≤ B_inner.bnd`). -/
def checkForwardBound {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (cbParamTy : Ty ι) (cbSlot : Nat)
    (width : Nat) (nc : LocalConfinement.NodeConf)
    (freshOwnedSlots : List Nat) (B_outer B_inner : EffectSpec)
    (links : HeapLinks.Links := []) : Bool :=
  let freshOk := freshOwnedSlots.isEmpty ||
    (isInertCbParam G cbParamTy && cbSlot < width && !nc.holders.contains cbSlot &&
     freshOwnedSlots.all fun s => nc.owned.contains s || nc.ownedArr.contains s)
  -- No `.modState` / `.fields` divergence above `h₀.length`:
  let noModDiv :=
    !B_outer.entries.any (fun (R, _) => R == .modState || R == .fields) &&
    !B_inner.entries.any (fun (R, _) => R == .modState || R == .fields)
  -- For `¬ Priv l`, `B_outer.bnd ≤ B_inner.bnd` at ANY heap `h_a` keeping `B_outer`'s reach entries:
  let bndOk :=
    B_inner == B_outer ||
    (B_outer.dflt == .any && B_inner.dflt == .any &&
     B_outer.entries.all (fun (_, c) => c == .keep) &&
     B_inner.entries.all (fun (R, c) =>
       c == .keep &&
       (B_outer.entries.contains (R, .keep) ||
        (!freshOwnedSlots.isEmpty && regionReadsNoHeap R && isPrivOwnedRegion nc.owned nc.ownedArr R) ||
        match R with
        | .reach s_in acc_in =>
          B_outer.entries.any fun (R_out, c_out) =>
            c_out == .keep && match R_out with
              | .reach s_out acc_out => subReachFrom links acc_out s_in acc_in 4 s_out []
              | _ => false
        | _ => false)))
  freshOk && noModDiv && bndOk

/-- Whether slot `x` is entry-linked to an entry-public slot (a slot `< nEntry`
not in `modHolders`), so `DirectOldPublic W₀ h₀ (ρ x)` holds at every node. -/
def isEntryPublicSlot (modHolders : Option (List Nat)) (nEntry : Nat)
    (links : List (Nat × Nat)) (x : Nat) : Bool :=
  match modHolders with
  | some mh => links.any fun (s, origPos) => s == x && origPos < nEntry && !mh.contains origPos
  | none => false

/-- A heap-independent region rooted at a `DirectOldPublic W₀ h₀` slot selects
only `OldPublic W₀ h₀` locations, regardless of heap mutations after entry. -/
theorem directOldPublic_noHeap_mem {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {R : EffectRegion} {x l : Nat}
    (hnh : regionReadsNoHeap R = true)
    (hrt : effectRegionRoot R = some x)
    (hpub : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x))
    (hm : R.mem modLoc ρ h l = true) :
    ModuleOwnership.OldPublic W₀ h₀ l := by
  cases R with
  | modState | fields => cases hrt
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field y fk =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      cases hlk : (Footprints.fieldsOf (ρ y)).lookup fk with
      | none => rw [hlk] at hm; cases hm
      | some l' =>
        rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
        exact hpub.1 fk l' (lookup_mem_pair hlk)
    | fields y =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp only [EffectRegion.mem, Region.mem, List.elem_iff, Footprints.fieldLocs,
        List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
      exact hpub.1 fk l' hfl
    | spine y p =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hρy : ρ y with
        | objAt fs c oid =>
          rw [hρy] at hm
          simp only [HeapKnowledge.elementsOf] at hm
          cases hlk : fs.lookup arraySpineKey with
          | some s =>
            rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
            exact hpub.1 arraySpineKey s (by rw [hρy]; exact lookup_mem_pair hlk)
          | none =>
            rw [hlk] at hm
            cases c with
            | view s fmt len =>
              simp only [Option.some.injEq] at hm; subst hm
              exact hpub.2.1 s (by simp [hρy, HeapKnowledge.descriptorSpine])
            | _ => cases hm
        | _ => rw [hρy] at hm; simp [HeapKnowledge.elementsOf] at hm
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path y p fk =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hlk : (Footprints.fieldsOf (ρ y)).lookup fk with
        | none => rw [hlk] at hm; cases hm
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact hpub.1 fk l' (lookup_mem_pair hlk)
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields y p =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff,
          Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
        exact hpub.1 fk l' hfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | _ => simp [regionReadsNoHeap] at hnh

/-- Check that a callee's `own_inner` (at caller slots) embeds into `own_outer`
(at caller slots) for `InterleavedAt.embed`. Entries satisfying `maybeOwn` are
direct field regions rooted at a `maybeOwned` slot `(s, e)` whose entry-param
branch is covered by `sp.pe.own` and whose fresh-object branch lies in `owned₁`. -/
def checkOwnEmbed (width : Nat) (nc : LocalConfinement.NodeConf)
    (noCbYet : Bool) (own_inner own_outer : EffectSpec)
    (entryPub : Nat → Bool := fun _ => false)
    (maybeOwn : EffectRegion → Change → Bool := fun _ _ => false)
    (isKeptPub : EffectRegion → Bool := fun _ => false) : Bool :=
  -- Strip direct `Priv`-owned and `maybeOwn`-covered entries of `own_inner`.
  let filtered : EffectSpec :=
    { entries := own_inner.entries.filter fun (R, c) =>
        c != .keep && !isPrivOwnedRegion nc.owned nc.ownedArr R && !maybeOwn R c
      dflt := own_inner.dflt }
  checkWithinBound width nc filtered own_outer isKeptPub &&
  (own_outer.dflt != .keep || own_outer.hasModState || !own_inner.hasModState) &&
  -- Obligation `hown_keep`: for `h₀.length ≤ l < h₁.length` with `¬ owned₁ l`
  -- (and either `!own_outer.hasModState` or `isConfined W l = false`), `own_inner.bnd = .keep`.
  ((noCbYet && own_outer.dflt == .keep && !own_outer.hasModState) ||
   (own_inner.dflt == .keep &&
    own_inner.entries.all fun (R, c) =>
      c == .keep ||
      (R == .modState && own_outer.hasModState) ||
      isPrivOwnedRegion nc.owned nc.ownedArr R ||
      maybeOwn R c ||
      match effectRegionRoot R with
      | some x => nc.publicSlots.contains x || (regionReadsNoHeap R && entryPub x)
      | none => false))


end Verification.PolyCalls
