module

public import Verification.Verifier.Programs.PolyCalls.Checkers

@[expose] public section

namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 9: `EntryLinkTable`, `PolyCodeEntry`, `checkForwardBound_sound`, `checkOwnEmbed_sound`, and node checkers -/

/-- Semantic invariant of `EntryLinkTable` at `(l, ρ)`:
1. Every `(s, e) ∈ links` satisfies `ρ s = entry e`.
2. Every `s ∈ modOwned` satisfies `ConfinedOrFresh h₀.length W₀ (ρ s)`.
3. Every `(s, e) ∈ maybeOwned` satisfies `ρ s = entry e` or every non-spine field
   location of `ρ s` lies in `owned`. -/
def LinksAt {k₀ : Nat} (W₀ : WorldT k₀) (h₀ : Heap) (entry : Env)
    (tbl : EntryLinkTable) (l : Nat) (ρ : Env)
    (owned : Nat → Prop := fun _ => False) : Prop :=
  (∀ s e, (s, e) ∈ (tbl.at l).links → ρ s = entry e) ∧
  (∀ s, s ∈ (tbl.at l).modOwned → ModuleOwnership.ConfinedOrFresh h₀.length W₀ (ρ s)) ∧
  (∀ s e, (s, e) ∈ (tbl.at l).maybeOwned →
    ρ s = entry e ∨ ∀ loc ∈ Footprints.fieldLocs (ρ s), owned loc)

theorem LinksAt.mono_owned {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned₁ owned₂ : Nat → Prop}
    (hsub : ∀ loc, owned₁ loc → owned₂ loc) (h : LinksAt W₀ h₀ entry tbl l ρ owned₁) :
    LinksAt W₀ h₀ entry tbl l ρ owned₂ :=
  ⟨h.1, h.2.1, fun s e hm => (h.2.2 s e hm).imp_right fun hf loc hfl => hsub loc (hf loc hfl)⟩

def checkEntryLinksStart (tbl : EntryLinkTable) (start : Nat) (ce : EffectSpecCheck.ConfinedEntry) : Bool :=
  let st := tbl.at start
  st.links.all (fun (s, e) => s == e) &&
  st.modOwned.all ce.modOwned.contains &&
  st.maybeOwned.all (fun (s, e) => s == e)

def checkEntryLinksEdge (width : Nat) (expr : Tm) (preOwned : List Nat) (pre : EntryLinkNode)
    (t : Target) (pushed : Bool) (post : EntryLinkNode) (retAlias : Option Nat := none) : Bool :=
  let srcOf (s' : Nat) : Nat := slot t.mapping s'
  let linksOk := post.links.all fun (s', e) =>
    let src := srcOf s'
    if pushed && src == 0 then
      (match expr with
       | .var i => i < width && pre.links.contains (i, e)
       | _ => false) ||
      (match retAlias with
       | some a => pre.links.contains (a, e)
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.links.contains (oldSlot, e)
  let modOk := post.modOwned.all fun s' =>
    let src := srcOf s'
    if pushed && src == 0 then
      (match expr with
       | .var i => i < width && pre.modOwned.contains i
       | _ => false) ||
      (match retAlias with
       | some a => pre.modOwned.contains a
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.modOwned.contains oldSlot
  let freshObj := Purity.inspectTerm expr && ProgramCertificates.checkScope width expr && LocalConfinement.isFreshObjectTerm expr
  let maybeOk := post.maybeOwned.all fun (s', e) =>
    let src := srcOf s'
    if pushed && src == 0 then
      freshObj ||
      (match expr with
       | .var i => i < width && (pre.links.contains (i, e) || pre.maybeOwned.contains (i, e) || preOwned.contains i)
       | _ => false) ||
      (match retAlias with
       | some a => pre.links.contains (a, e) || pre.maybeOwned.contains (a, e) || preOwned.contains a
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.links.contains (oldSlot, e) || pre.maybeOwned.contains (oldSlot, e) || preOwned.contains oldSlot
  linksOk && modOk && maybeOk

def checkEntryLinksNode (tbl : EntryLinkTable) (width l : Nat) (node : Node)
    (retAlias : Option Nat := none) (preOwned : List Nat := []) : Bool :=
  let pre := tbl.at l
  (LocalConfinement.normalExits node).all (fun (t, pushed) =>
    checkEntryLinksEdge width node.expression preOwned pre t pushed (tbl.at t.label) retAlias) &&
  match node.handler with
  | none => true
  | some h => (tbl.at h.label).links.isEmpty && (tbl.at h.label).modOwned.isEmpty &&
      (tbl.at h.label).maybeOwned.isEmpty

theorem linksAt_of_start {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {start : Nat} {ce : EffectSpecCheck.ConfinedEntry}
    {owned : Nat → Prop}
    (hce : ce.Holds h₀ W₀ entry)
    (hchk : checkEntryLinksStart tbl start ce = true) :
    LinksAt W₀ h₀ entry tbl start entry owned := by
  simp only [checkEntryLinksStart, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hchk
  refine ⟨fun s e hm => by have hse : s = e := hchk.1.1 (s, e) hm; rw [hse],
    fun s hm => hce.1 s (hchk.1.2 s hm),
    fun s e hm => .inl (by have hse : s = e := hchk.2 (s, e) hm; rw [hse])⟩

private theorem var_eval_eq {k : Nat} {h h' : Heap} {v u : Val}
    (hv : isVal v = true) (hsteps : Steps k h v h' u) : u = v := by
  cases hsteps with
  | refl => rfl
  | next hs _ => exact False.elim (value_no_step hv hs)

theorem checkEntryLinksNode_sound_normal {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {width l : Nat} {node : Node} {retAlias : Option Nat}
    {preOwned : List Nat} {owned owned' : Nat → Prop}
    {ρ : Env} {h h' : Heap} {k : Nat} {v : Val}
    (hchk : checkEntryLinksNode tbl width l node retAlias preOwned = true)
    (hat : LinksAt W₀ h₀ entry tbl l ρ owned)
    (hρ_val : ∀ i, i < width → isVal (ρ i) = true)
    (hsteps : Steps k h (instantiate 0 ρ node.expression) h' v)
    (hval_v : isVal v = true)
    (hret : ∀ a, retAlias = some a → v = ρ a)
    (hmono : ∀ loc, owned loc → owned' loc)
    (hpreOwn : ∀ i ∈ preOwned, ∀ loc ∈ Footprints.fieldLocs (ρ i), owned loc)
    (hfresh : Purity.inspectTerm node.expression = true →
      ProgramCertificates.checkScope width node.expression = true →
      LocalConfinement.isFreshObjectTerm node.expression = true →
      ∀ loc, h.length ≤ loc → loc < h'.length → owned' loc) :
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      LinksAt W₀ h₀ entry tbl t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) owned' := by
  simp only [checkEntryLinksNode, Bool.and_eq_true, List.all_eq_true] at hchk
  intro t pushed hmem
  have hedge := hchk.1 (t, pushed) hmem
  simp only [checkEntryLinksEdge, Bool.and_eq_true, List.all_eq_true] at hedge
  have hslot_maybe : ∀ x e,
      ((tbl.at l).links.contains (x, e) || (tbl.at l).maybeOwned.contains (x, e) || preOwned.contains x) = true →
      ρ x = entry e ∨ ∀ loc ∈ Footprints.fieldLocs (ρ x), owned' loc := by
    intro x e h1
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
    rcases h1 with (hl | hm) | ho
    · exact .inl (hat.1 x e hl)
    · exact (hat.2.2 x e hm).imp_right fun hf loc hfl => hmono loc (hf loc hfl)
    · exact .inr fun loc hfl => hmono loc (hpreOwn x ho loc hfl)
  refine ⟨fun s' e hs' => ?_, fun s' hs' => ?_, fun s' e hs' => ?_⟩
  · have h1 := hedge.1.1 (s', e) hs'
    dsimp only at h1
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      rcases Bool.or_eq_true_iff.mp h1 with hvar | hra
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.1 i e hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          have hv_eq := hret a hr
          change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.1 a e (List.contains_iff_mem.mp hra)
    · rename_i hnot0
      simp only [List.contains_iff_mem] at h1
      change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = entry e
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hat.1 _ e h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hat.1 m e h1
  · have h1 := hedge.1.2 s' hs'
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      rcases Bool.or_eq_true_iff.mp h1 with hvar | hra
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if true = true then push v ρ else ρ) (slot t.mapping s'))
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.2.1 i hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          have hv_eq := hret a hr
          change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if true = true then push v ρ else ρ) (slot t.mapping s'))
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.2.1 a (List.contains_iff_mem.mp hra)
    · rename_i hnot0
      simp only [List.contains_iff_mem] at h1
      change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if pushed = true then push v ρ else ρ) (slot t.mapping s'))
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hat.2.1 _ h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hat.2.1 m h1
  · have h1 := hedge.2 (s', e) hs'
    dsimp only at h1
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      simp only [Bool.or_eq_true] at h1
      change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e ∨
        ∀ loc ∈ Footprints.fieldLocs ((if true = true then push v ρ else ρ) (slot t.mapping s')), owned' loc
      rw [hsrc0]; simp only [↓reduceIte, push]
      rcases h1 with (hfo | hvar) | hra
      · simp only [Bool.and_eq_true] at hfo
        refine .inr fun loc hfl => ?_
        have hbd : h.length ≤ loc ∧ loc < h'.length := by
          cases hex : node.expression with
          | makeAt cc ns args =>
            rw [hex] at hfo hsteps
            cases cc <;> try simp [LocalConfinement.isFreshObjectTerm] at hfo
            simp only [instantiate] at hsteps
            exact Confinement.steps_makeAt_fresh hsteps hval_v loc hfl
          | merge d a b =>
            rw [hex] at hfo hsteps
            simp only [instantiate] at hsteps
            exact Confinement.steps_merge_fresh hsteps hval_v loc hfl
          | makeKey a b =>
            rw [hex] at hfo hsteps
            simp only [instantiate] at hsteps
            exact Confinement.steps_makeKey_fresh hsteps hval_v loc hfl
          | _ => rw [hex] at hfo; simp [LocalConfinement.isFreshObjectTerm] at hfo
        exact hfresh hfo.1.1 hfo.1.2 hfo.2 loc hbd.1 hbd.2
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          rw [hv_eq]; exact hslot_maybe i e hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          rw [hret a hr]; exact hslot_maybe a e hra
    · rename_i hnot0
      change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = entry e ∨
        ∀ loc ∈ Footprints.fieldLocs ((if pushed = true then push v ρ else ρ) (slot t.mapping s')), owned' loc
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hslot_maybe _ e h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hslot_maybe m e h1

theorem checkEntryLinksNode_sound_handler {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {width l : Nat} {node : Node} {retAlias : Option Nat}
    {preOwned : List Nat} {owned' : Nat → Prop} {h : Target} {ρ' : Env}
    (hchk : checkEntryLinksNode tbl width l node retAlias preOwned = true) (hh : node.handler = some h) :
    LinksAt W₀ h₀ entry tbl h.label ρ' owned' := by
  simp only [checkEntryLinksNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  refine ⟨fun s e hm => ?_, fun s hm => ?_, fun s e hm => ?_⟩
  · rw [hchk.2.1.1] at hm; cases hm
  · rw [hchk.2.1.2] at hm; cases hm
  · rw [hchk.2.2] at hm; cases hm

/-- Whether every clause of `T` in `G` is `.undef` or `.nul` (so any value of
type `T` is `undefined` or `null`, justifying `CallInstKind.empty`). -/
def isUndefOrNulTy {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (T : Ty ι) : Bool :=
  (PositiveRules.expand G T).all fun cl =>
    match cl with
    | .undef | .nul => true
    | _ => false

theorem isUndefOrNulTy_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (T : Ty ι) : isUndefOrNulTy (reassign G η) T = isUndefOrNulTy G T := by
  simp only [isUndefOrNulTy, Parametricity.expand_reassign]

theorem isUndefOrNulTy_sound {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {T : Ty ι}
    {k : Nat} {W : WorldT k} {v : Val}
    (hplain : G.plainTy T = true)
    (h : isUndefOrNulTy G T = true) (hv : meaning G T k W v) : v = .undef ∨ v = .nul := by
  have hv' : ∃ c ∈ PositiveRules.expand G T, clauseSem G c k W v := by
    simpa [meaning, Tower.setSem] using (PositiveRules.expand_sem G T hplain k W v).mp hv
  obtain ⟨c, hc, hcm⟩ := hv'
  have h1 := List.all_eq_true.mp h c hc
  cases c with
  | undef => exact .inl (by simpa [clauseSem, rowSem, PositiveNormalization.semWithArgsWith, undefT] using hcm.1)
  | nul => exact .inr (by simpa [clauseSem, rowSem, PositiveNormalization.semWithArgsWith, nulT] using hcm.1)
  | _ => simp at h1

/-- Verified inline closure kind for polymorphic call instantiation. -/
inductive PolyCodeKind where
  /-- Closed inline callback verified with `EffectSpec` `codeSpec` over its
  entry frame `[recv, p_0, ..., p_{ar-1}, cap_0, ..., cap_{m-1}]`. -/
  | closed (codeSpec : CallEffects.EffectSpec)
  /-- Inline forwarding or `Join<E, extra>` wrapper closure verified with
  `own = extra`, calling its captured outer callback at capture index
  `capCbIdx` (frame slot `1 + arity + capCbIdx`) under bound `codeBound`.
  When `capNonEscaping = true`, the captured outer callback may itself be a
  `nonEscaping` scoped callback (`ScopedArg`). -/
  | wrapper (extra : CallEffects.EffectSpec) (capCbIdx : Nat) (codeBound : CallEffects.EffectSpec)
      (capNonEscaping : Bool := false)
  deriving DecidableEq, Repr

/-- One verified inline closure entry accompanying `CodeEntry` for polymorphic
call sites. `entryFacts` holds any scoped entry facts (`Callback-Inv` /
`Callback-Pre`) verified at the closure's call site rather than globally. -/
structure PolyCodeEntry (ι : Type) where
  entry : CodeEntry ι
  kind : PolyCodeKind
  entryFacts : List HeapKnowledge.IndexAtom := []
  deriving DecidableEq

/-- Semantic soundness of a list of verified inline `PolyCodeEntry`s:
- `.closed codeSpec`: executing the closure body terminates safely within
  `codeSpec.Holds` relative to the closure's entry frame, returning a value of
  `e.row.result` (and throwing within `excOf`).
- `.wrapper extra capCbIdx codeBound`: executing the closure body given any
  anchored, `codeBound`-bounded outer callback effect `I_cb` for capture
  `capCbIdx` terminates safely within `Interleaved extra (fun _ => I_cb) 1`,
  returning a value of `e.row.result` (and throwing within `excOf`). -/
def PolyCodesSound {ι : Type} (G : NormalGraph ι) (pcs : List (PolyCodeEntry ι)) : Prop :=
  ∀ pce ∈ pcs,
    let e := pce.entry
    e.spine = none ∧
    match pce.kind with
    | .closed codeSpec =>
        ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning (reassign G η) e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning (reassign G η))) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length), meaning (reassign G η) (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          SafePostExcV (excOf (reassign G η)) (meaning (reassign G η) e.row.result)
            (fun _ _ h' _ => codeSpec.Holds (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h')
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)
    | .wrapper extra capCbIdx codeBound capNonEscaping =>
        ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag)
          (cbSig_cap : Fam × ArgFam × Fam)
          (I_cb : Val → List Val → Heap → Heap → Prop),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning (reassign G η) e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning (reassign G η))) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length),
            if capNonEscaping && i == capCbIdx then
              CallEffects.ScopedArg (meaning (reassign G η) (e.captures.getD i [])) m V caps[i]
            else
              meaning (reassign G η) (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          cbSigOf (reassign G η) (meaning (reassign G η)) (e.captures.getD capCbIdx []) cbSig_cap.1 cbSig_cap.2.1 cbSig_cap.2.2 →
          CallEffects.Anchored I_cb (caps.getD capCbIdx .nul) →
          (∀ r_c args_c h₁ h₂,
            CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
            codeBound.Same (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
            I_cb r_c args_c h₁ h₂ →
            codeBound.Holds (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h₁ h₂) →
          (let cb := caps.getD capCbIdx .nul
           cb ≠ .undef → cb ≠ .nul →
           ∀ (m' : Nat) (hm' : m' < m) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') V) V' →
             WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cb →
               CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
                 (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
               codeBound.Same (CallEffects.WorldPreds.ofWorld V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
               ∀ r_c, isVal r_c = true → cbSig_cap.1 m' V' r_c → RefsOk V' r_c →
               ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
                 cbSig_cap.2.1 m' V' args_c →
                 ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
                   SafePostExcV (excOf (reassign G η)) cbSig_cap.2.2
                     (fun _ _ h₂ _ => I_cb r_c args_c h₁ h₂)
                     (fun _ _ _ _ => True) m' V' h₁ res_c) →
          SafePostExcV (excOf (reassign G η)) (meaning (reassign G η) e.row.result)
            (fun _ _ h' _ => CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h'
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]))
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)

private theorem bnd_eq_keep_iff_of_all_keep {sp : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h : Heap} {l : Nat}
    (hdflt : sp.dflt = .any) (hall : ∀ p ∈ sp.entries, p.2 = .keep) :
    sp.bnd modLoc ρ h l = .keep ↔ ∃ R, (R, .keep) ∈ sp.entries ∧ R.mem modLoc ρ h l = true := by
  have hmax_keep : ∀ cs : List Change, cs ≠ [] → (∀ c ∈ cs, c = .keep) → CallEffects.maxChanges cs = .keep := by
    intro cs hne hallc
    cases cs with
    | nil => exact absurd rfl hne
    | cons d rest =>
      clear hne
      induction rest generalizing d with
      | nil =>
        have hd := hallc d (by simp)
        change Change.max d .keep = .keep; rw [hd]; rfl
      | cons d2 rs ih =>
        have hd := hallc d (by simp)
        have hrest := ih d2 (fun c hc => hallc c (by simp [hc]))
        change Change.max d (CallEffects.maxChanges (d2 :: rs)) = .keep
        rw [hd, hrest]; rfl
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h l with
  | nil =>
    rw [hdflt]
    constructor
    · intro h1; cases h1
    · rintro ⟨R, hmem, hRm⟩
      have hc : Change.keep ∈ sp.cov modLoc ρ h l :=
        List.mem_map.mpr ⟨(R, .keep), List.mem_filter.mpr ⟨hmem, hRm⟩, rfl⟩
      rw [hcov] at hc; cases hc
  | cons c cs =>
    dsimp only
    have hallc : ∀ x ∈ c :: cs, x = .keep := by
      intro x hx
      rw [← hcov] at hx
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
      exact hall p hp
    have hmk := hmax_keep (c :: cs) (by simp) hallc
    rw [hmk]
    constructor
    · intro _
      have hc : c ∈ sp.cov modLoc ρ h l := by rw [hcov]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
      have hck : c' = .keep := hall (R, c') hmem
      subst hck
      exact ⟨R, hmem, hRm⟩
    · intro _; rfl

private theorem bnd_eq_keep_or_any_of_all_keep {sp : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h : Heap} {l : Nat}
    (hdflt : sp.dflt = .any) (hall : ∀ p ∈ sp.entries, p.2 = .keep) :
    sp.bnd modLoc ρ h l = .keep ∨ sp.bnd modLoc ρ h l = .any := by
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h l with
  | nil => exact .inr hdflt
  | cons c cs =>
    left
    dsimp only
    have hallc : ∀ x ∈ c :: cs, x = .keep := by
      intro x hx
      rw [← hcov] at hx
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
      exact hall p hp
    clear hcov
    induction cs generalizing c with
    | nil =>
      have hc := hallc c (by simp)
      change Change.max c .keep = .keep; rw [hc]; rfl
    | cons d rs ih =>
      have hc := hallc c (by simp)
      have hrest := ih d (fun x hx => hallc x (by simp [hx]))
      change Change.max c (CallEffects.maxChanges (d :: rs)) = .keep
      rw [hc, hrest]; rfl

/-- Soundness of `checkOwnEmbed`: proves both `hown_le` (for `l < h₀.length`)
and `hown_keep` (for `h₀.length ≤ l < h₁.length` with `¬ owned₁ l`) for
`InterleavedAt.embed`. -/
theorem checkOwnEmbed_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    {noCbYet : Bool} {own_inner own_outer : EffectSpec} {Priv owned₁ : Nat → Prop}
    {entryPub : Nat → Bool}
    {maybeOwn : EffectRegion → Change → Bool}
    {isKeptPub : EffectRegion → Bool}
    {outerBnd : Nat → Change}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hlen01 : h₀.length ≤ h₁.length)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedWith conf width node ρ h₀.length h₁ Priv)
    (hpriv_sub : ∀ l, Priv l → owned₁ l)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h₁)
    (hnoCb : noCbYet = true → own_outer.dflt = .keep → own_outer.hasModState = false →
      ∀ l, h₀.length ≤ l → l < h₁.length → owned₁ l)
    (hsame_out : own_outer.Same (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ h₁)
    (hchk : checkOwnEmbed (width node) (conf.at node) noCbYet own_inner own_outer entryPub maybeOwn isKeptPub = true)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h)
    (houterLe : ∀ l, l < h₀.length → (own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l).le (outerBnd l) = true)
    (hmaybeLe : ∀ R c, maybeOwn R c = true → ∀ l, l < h₀.length →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = true → c.le (outerBnd l) = true := by intro _ _ h; cases h)
    (hmaybeGe : ∀ R c, maybeOwn R c = true → ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = false := by intro _ _ h; cases h)
    (hkeptPub : ∀ R l', isKeptPub R = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
      intro _ _ h; cases h) :
    (∀ l, l < h₀.length →
      (own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true) ∧
    (∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      (own_outer.hasModState = false ∨ isConfined W l = false) →
      own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = .keep) ∧
    (own_outer.dflt = .keep → own_outer.hasModState = false →
      own_inner.dflt = .keep ∧ own_inner.hasModState = false) := by
  simp only [checkOwnEmbed, Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨⟨hcov, hms_chk⟩, hkeep_chk⟩ := hchk
  obtain ⟨hbd, hcl, hof, hoa, hsp, hhl⟩ := hconf
  have hconf' : LocalConfinement.ConfinedAt conf width node ρ h₀.length h₁ :=
    ⟨Priv, hbd, hcl, hof, hoa, hsp, hhl⟩
  let filtered : EffectSpec :=
    { entries := own_inner.entries.filter fun (R, c) =>
        c != .keep && !isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R && !maybeOwn R c
      dflt := own_inner.dflt }
  constructor
  · intro l hlt0
    have hlt1 : l < h₁.length := Nat.lt_of_lt_of_le hlt0 hlen01
    have hle_filt := checkWithinBound_sound hok hρ hroles hconf' hold hcov l hlt1 hkeptPub
    have hout_eq : own_outer.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l := by
      rw [← hsame_out.2 l hlt0]
      have hcov_eq : own_outer.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = own_outer.cov (CallEffects.WorldPreds.ofWorld W₀) ρ h₁ l := by
        simp only [EffectSpec.cov]
        congr 1
        apply List.filter_congr
        intro ⟨R, c⟩ _
        cases R with
        | modState => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isConfined, hroles l hlt0]
        | fields => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isFieldLoc, hroles l hlt0]
        | base _ => rfl
        | reach _ _ => rfl
      simp [EffectSpec.bnd, hcov_eq]
    have hfilt_le_outer : (filtered.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true :=
      change_le_trans' hle_filt (hout_eq ▸ houterLe l hlt0)
    unfold EffectSpec.bnd
    cases hc_in : own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
    | nil =>
      have hc_f : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = [] := by
        cases hf : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
        | nil => rfl
        | cons d ds =>
          have hd : d ∈ filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l := by rw [hf]; simp
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter, filtered] at hd
          obtain ⟨⟨R, c⟩, ⟨⟨hmem, _⟩, hRm⟩, rfl⟩ := hd
          have hin : c ∈ own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l :=
            List.mem_map.mpr ⟨(R, c), List.mem_filter.mpr ⟨hmem, hRm⟩, rfl⟩
          rw [hc_in] at hin; cases hin
      simpa [EffectSpec.bnd, hc_f] using hfilt_le_outer
    | cons c cs =>
      apply CallEffects.maxChanges_le_of_all
      intro d hd
      rw [← hc_in] at hd
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hd
      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hd
      by_cases hck : c' = .keep
      · subst hck; cases outerBnd l <;> rfl
      · by_cases hmb : maybeOwn R c' = true
        · exact hmaybeLe R c' hmb l hlt0 hRm
        · have hnot_priv : isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R = false := by
            cases hp : isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R with
            | false => rfl
            | true =>
              have hpl := privOwnedRegion_mem_priv hof hoa hp hRm
              have := (hbd l hpl).1; omega
          have hnot_mb : maybeOwn R c' = false := by
            cases hm' : maybeOwn R c' <;> simp_all
          have hmem_f : (R, c') ∈ filtered.entries := by
            simp only [filtered, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
            exact ⟨hmem, ⟨hck, hnot_priv⟩, hnot_mb⟩
          have hc_f : c' ∈ filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l :=
            List.mem_map.mpr ⟨(R, c'), List.mem_filter.mpr ⟨hmem_f, hRm⟩, rfl⟩
          have hc_le_f : c'.le (filtered.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l) = true := by
            unfold EffectSpec.bnd
            cases hf : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
            | nil => rw [hf] at hc_f; cases hc_f
            | cons x xs => rw [hf] at hc_f; exact le_maxChanges_of_mem' hc_f
          exact change_le_trans' hc_le_f hfilt_le_outer
  refine ⟨?_, ?_⟩
  · intro l hge hlt1 hno hmod_or
    rcases hkeep_chk with hnc | hkp
    · simp only [beq_iff_eq, Bool.not_eq_true'] at hnc
      exact False.elim (hno (hnoCb hnc.1.1 hnc.1.2 hnc.2 l hge hlt1))
    · simp only [beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hkp
      obtain ⟨hdflt, hall⟩ := hkp
      have hall_k : ∀ c ∈ own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l, c = .keep := by
        intro c hc
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
        obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
        rcases hall (R, c') hmem with (((rfl | ⟨rfl, hms⟩) | hp) | hmb) | hpub
        · rfl
        · rcases hmod_or with hno_m | hnc
          · rw [hno_m] at hms; cases hms
          · simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hRm; cases hRm
        · exact False.elim (hno (hpriv_sub l (privOwnedRegion_mem_priv hof hoa hp hRm)))
        · rw [hmaybeGe R c' hmb l hge hlt1 hno] at hRm; cases hRm
        · cases hrt : effectRegionRoot R with
          | none => rw [hrt] at hpub; cases hpub
          | some x =>
            rw [hrt] at hpub
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hpub
            rcases hpub with hpub_slot | ⟨hRnh, hep⟩
            · have hx_mem : x ∈ (conf.at node).publicSlots := List.contains_iff_mem.mp hpub_slot
              have hne : (conf.at node).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
              obtain ⟨hocl, hox⟩ := hold.1 hne
              have hop : ModuleOwnership.OldPublic W₀ h₀ l := by
                cases R with
                | base r => exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm
                | reach y acc =>
                  simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
                  exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm
                | modState | fields => cases hrt
              have := hop.1; omega
            · have hop := directOldPublic_noHeap_mem hRnh hrt (hentryPub x hep) hRm
              have := hop.1; omega
      unfold EffectSpec.bnd
      cases hcs : own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
      | nil => exact hdflt
      | cons c cs =>
        dsimp only
        have h1 : ∀ x ∈ c :: cs, x = .keep := fun x hx => hall_k x (by rw [hcs]; exact hx)
        clear hcs hall_k
        induction cs generalizing c with
        | nil =>
          change Change.max c .keep = .keep; rw [h1 c (by simp)]; rfl
        | cons d rs ih =>
          change Change.max c (CallEffects.maxChanges (d :: rs)) = .keep
          rw [h1 c (by simp), ih d (fun x hx => h1 x (by simp [hx]))]; rfl
  · intro hd_out hms_out
    have hms_in : own_inner.hasModState = false := by
      rcases hms_chk with (hd | hm) | hni
      · simp [hd_out] at hd
      · rw [hms_out] at hm; cases hm
      · simpa using hni
    have hd_in : own_inner.dflt = .keep := by
      simp only [checkWithinBound, coversWith, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hcov
      rcases hcov with hfeq | ⟨⟨_, hd_le⟩, _⟩
      · have : filtered.dflt = own_outer.dflt := congrArg EffectSpec.dflt hfeq
        simpa [filtered, hd_out] using this
      · rw [hd_out] at hd_le
        cases hd : own_inner.dflt <;> simp [hd, Change.le, Change.rank] at hd_le ⊢
    exact ⟨hd_in, hms_in⟩

/-- Map any entry-linked slot `s` to its canonical slot in `ln` (matching
`selfNodeSlot`), leaving all other slots unchanged. -/
def canonEntrySlot (ln : EntryLinkNode) (s : Nat) : Nat :=
  match ln.links.find? (·.1 == s) with
  | some (_, origPos) => (ln.slotOf origPos).getD s
  | none => s

/-- Total slot renaming on a concrete `Footprints.Region`. -/
def canonBaseRegion (f : Nat → Nat) : Footprints.Region → Footprints.Region
  | .field x k => .field (f x) k
  | .fields x => .fields (f x)
  | .cells x => .cells (f x)
  | .viewBuffer x p => .viewBuffer (f x) p
  | .path x p k => .path (f x) p k
  | .pathFields x p => .pathFields (f x) p
  | .pathCells x p => .pathCells (f x) p
  | .spine x p => .spine (f x) p
  | .elemSpines x p => .elemSpines (f x) p
  | .cls c => .cls c
  | .all => .all
  | .allFields => .allFields

/-- Total slot renaming on an `EffectRegion`. -/
def canonEffectRegion (f : Nat → Nat) : EffectRegion → EffectRegion
  | .base r => .base (canonBaseRegion f r)
  | .reach x acc => .reach (f x) acc
  | .modState => .modState
  | .fields => .fields

/-- Canonicalize entry-linked slot roots in `sp` to the slots picked by `selfNodeSlot`. -/
def canonEffectSpec (ln : EntryLinkNode) (sp : EffectSpec) : EffectSpec :=
  { entries := sp.entries.map fun (R, c) => (canonEffectRegion (canonEntrySlot ln) R, c)
    dflt := sp.dflt }

theorem canonEntrySlot_env {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned : Nat → Prop}
    (hlk : LinksAt W₀ h₀ entry tbl l ρ owned) (s : Nat) :
    ρ (canonEntrySlot (tbl.at l) s) = ρ s := by
  unfold canonEntrySlot
  cases hf : (tbl.at l).links.find? (·.1 == s) with
  | none => rfl
  | some p =>
    obtain ⟨s', origPos⟩ := p
    have hmem := List.mem_of_find?_eq_some hf
    have hs' : s' = s := by simpa using List.find?_some hf
    subst hs'
    cases hso : (tbl.at l).slotOf origPos with
    | none => simp [hso]
    | some c =>
      simp only [hso, Option.getD_some]
      have hc_mem : (c, origPos) ∈ (tbl.at l).links := by
        unfold EntryLinkNode.slotOf at hso
        obtain ⟨⟨s₂, e₂⟩, hmem₂, hfeq⟩ := List.exists_of_findSome?_eq_some hso
        by_cases he : e₂ == origPos
        · simp only [he, ↓reduceIte, Option.some.injEq] at hfeq
          have he2 : e₂ = origPos := beq_iff_eq.mp he
          rw [← hfeq, ← he2]; exact hmem₂
        · simp [he] at hfeq
      rw [hlk.1 c origPos hc_mem, hlk.1 s' origPos hmem]

private theorem canonEffectRegion_mem_eq {f : Nat → Nat} {ρ : Env}
    (hf : ∀ s, ρ (f s) = ρ s) (R : EffectRegion) (wp : CallEffects.WorldPreds) (h : Heap) (loc : Nat) :
    (canonEffectRegion f R).mem wp ρ h loc = R.mem wp ρ h loc := by
  cases R with
  | modState | fields => rfl
  | reach x acc => simp [canonEffectRegion, EffectRegion.mem, CallEffects.reachMem, hf]
  | base r =>
    cases r <;> simp [canonEffectRegion, canonBaseRegion, EffectRegion.mem, Footprints.Region.mem, hf]

theorem canonEffectSpec_bnd_eq {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned : Nat → Prop}
    (hlk : LinksAt W₀ h₀ entry tbl l ρ owned) (sp : EffectSpec) (wp : CallEffects.WorldPreds) (loc : Nat) :
    (canonEffectSpec (tbl.at l) sp).bnd wp ρ h loc = sp.bnd wp ρ h loc := by
  have hcov : (canonEffectSpec (tbl.at l) sp).cov wp ρ h loc = sp.cov wp ρ h loc := by
    unfold EffectSpec.cov canonEffectSpec
    dsimp only
    induction sp.entries with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨R, c⟩ := e
      simp only [List.map_cons, List.filter_cons,
        canonEffectRegion_mem_eq (canonEntrySlot_env hlk) R wp h loc]
      split <;> simp [ih]
  unfold EffectSpec.bnd
  rw [hcov]
  rfl

theorem canonEffectSpec_hasModState (ln : EntryLinkNode) (sp : EffectSpec) :
    (canonEffectSpec ln sp).hasModState = sp.hasModState := by
  unfold EffectSpec.hasModState canonEffectSpec
  dsimp only
  induction sp.entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨R, c⟩ := e
    simp only [List.map_cons, List.any_cons, ih]
    cases R <;> rfl

/-- Soundness of `checkOwnEmbed` allowing entry-linked canonicalization of
`own_inner` (`checkOwnEmbed ... own_inner ... || checkOwnEmbed ... (canonEffectSpec ln own_inner) ...`). -/
theorem checkOwnEmbed_canon_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {entry ρ : Env} {tbl : EntryLinkTable} {conf : LocalConfinement.Table}
    {width : Nat → Nat} {node : Nat}
    {noCbYet : Bool} {own_inner own_outer : EffectSpec} {Priv owned₁ : Nat → Prop}
    {entryPub : Nat → Bool}
    {maybeOwn : EffectRegion → Change → Bool}
    {isKeptPub : EffectRegion → Bool}
    {outerBnd : Nat → Change}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hlen01 : h₀.length ≤ h₁.length)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedWith conf width node ρ h₀.length h₁ Priv)
    (hpriv_sub : ∀ l, Priv l → owned₁ l)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h₁)
    (hlk : LinksAt W₀ h₀ entry tbl node ρ owned₁)
    (hnoCb : noCbYet = true → own_outer.dflt = .keep → own_outer.hasModState = false →
      ∀ l, h₀.length ≤ l → l < h₁.length → owned₁ l)
    (hsame_out : own_outer.Same (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ h₁)
    (hchk : (checkOwnEmbed (width node) (conf.at node) noCbYet own_inner own_outer entryPub maybeOwn isKeptPub ||
             checkOwnEmbed (width node) (conf.at node) noCbYet (canonEffectSpec (tbl.at node) own_inner) own_outer entryPub maybeOwn isKeptPub) = true)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h)
    (houterLe : ∀ l, l < h₀.length → (own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l).le (outerBnd l) = true)
    (hmaybeLe : ∀ R c, maybeOwn R c = true → ∀ l, l < h₀.length →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = true → c.le (outerBnd l) = true := by intro _ _ h; cases h)
    (hmaybeGe : ∀ R c, maybeOwn R c = true → ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = false := by intro _ _ h; cases h)
    (hkeptPub : ∀ R l', isKeptPub R = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
      intro _ _ h; cases h) :
    (∀ l, l < h₀.length →
      (own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true) ∧
    (∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      (own_outer.hasModState = false ∨ isConfined W l = false) →
      own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = .keep) ∧
    (own_outer.dflt = .keep → own_outer.hasModState = false →
      own_inner.dflt = .keep ∧ own_inner.hasModState = false) := by
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · exact checkOwnEmbed_sound hok hρ hlen01 hroles hconf hpriv_sub hold hnoCb hsame_out h1 hentryPub houterLe hmaybeLe hmaybeGe hkeptPub
  · obtain ⟨ha, hb, hc⟩ := checkOwnEmbed_sound hok hρ hlen01 hroles hconf hpriv_sub hold hnoCb hsame_out h2 hentryPub houterLe hmaybeLe hmaybeGe hkeptPub
    refine ⟨fun l hlt => ?_, fun l hge hlt hno hmo => ?_, fun hd hm => ?_⟩
    · rw [← canonEffectSpec_bnd_eq hlk own_inner]; exact ha l hlt
    · rw [← canonEffectSpec_bnd_eq hlk own_inner]; exact hb l hge hlt hno hmo
    · have h3 := hc hd hm
      rw [canonEffectSpec_hasModState] at h3
      exact h3


end Verification.PolyCalls
