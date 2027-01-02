module

public import Verification.Verifier.Programs.TolerantFramesConfined
public import Verification.Verifier.Programs.ScopedCallbacks

@[expose] public section

/-! # Tolerant frames: unconditional soundness of effect-polymorphic runs

When `SinglePass.run` accepts with `poly = some g` and `confinement = some conf`,
`SinglePass.run` has checked:
1. `framed == SinglePass.combinedFramed conf (some g)` and
   `SinglePass.checkWalkConfinement` with `extraSpec := g.extraCallSpecAt`,
2. `SinglePass.checkWalkEffectSpec` when `effectSpec = some es`, and
3. `SinglePass.checkWalkPoly` (`checkGoalStart` and `checkGoalNode` at every
   visited node).

This module composes those checks with the single pass's walk infrastructure to
prove `Target.RunSoundPoly ι` with zero axioms and zero client trust:
- when `g.selfPoly = none`, an ordinary `Target.GraphGuarantee` for callers of
  effect-polymorphic functions (including `ensures` and `effectSpec`),
- when `g.selfPoly = some sp`, `Target.PolyGraphGuarantee` for effect-polymorphic
  HOFs and `Join<E, P>` wrappers (Rule **Bound**, **Anch**, **Meet**, **Inst**). -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 1: Helpers and framing decomposition -/

section Helpers
variable {ι : Type} [DecidableEq ι]

theorem mem_normalExits_of_exit_poly {node : Node} {t : Target} {pushed : Bool}
    {observed : Option BranchRefinement.Observation} {promote : Option Bool}
    (h : SinglePass.Exit.normal t pushed observed promote ∈ SinglePass.Exit.ofNode node) :
    (t, pushed) ∈ LocalConfinement.normalExits node := by
  cases node with
  | mk expr cont hand =>
    cases hand <;> cases cont <;> simp [SinglePass.Exit.ofNode, LocalConfinement.normalExits] at h ⊢
    all_goals (try simp_all)
    all_goals (rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp)

theorem mem_program_expr_poly {E : List Tm} {K : List (Continuation × Option Target)} {node : Node}
    (h : node ∈ GraphCode.program E K) : node.expression ∈ E := by
  obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hz).1

theorem roles_transfer_poly {k₀ : Nat} {W₀ : WorldT k₀} {m₀ : Nat} {s s' : IndexedHeap}
    (ha : Admissible s s') (hm₀ : m₀ ≤ s.h.length)
    (hr : ∀ loc, loc < m₀ → roleAt s.W loc = roleAt W₀ loc) :
    ∀ loc, loc < m₀ → roleAt s'.W loc = roleAt W₀ loc := by
  intro loc hlt
  have hlen : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hltW : loc < (roles s.W).length := by rw [roles_length, hlen]; omega
  obtain ⟨r, hrl⟩ : ∃ r, roleAt s.W loc = some r := ⟨(roles s.W)[loc], List.getElem?_eq_getElem hltW⟩
  have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hrl]
  have hW' : roleAt s'.W loc = some r := WExt_roleAt ha.2 htr
  rw [hW', ← hrl, hr loc hlt]

private theorem isConfined_trunc {n m : Nat} (hle : m ≤ n) (W : WorldT n) :
    isConfined (trunc m hle W) = isConfined W := by
  funext loc
  simp [isConfined, roleAt_trunc]

private theorem worldPreds_trunc {n m : Nat} (hle : m ≤ n) (W : WorldT n) :
    CallEffects.WorldPreds.ofWorld (trunc m hle W) = CallEffects.WorldPreds.ofWorld W := by
  simp only [CallEffects.WorldPreds.ofWorld]
  congr 1
  · exact isConfined_trunc hle W
  · funext loc; exact isFieldLoc_trunc hle W loc

theorem isConfined_of_roles_eq {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {m₀ : Nat}
    (hroles : ∀ loc, loc < m₀ → roleAt W loc = roleAt W₀ loc) {loc : Nat} (hlt : loc < m₀) :
    isConfined W loc = isConfined W₀ loc := by
  simp [isConfined, hroles loc hlt]

theorem isFieldLoc_of_roles_eq {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {m₀ : Nat}
    (hroles : ∀ loc, loc < m₀ → roleAt W loc = roleAt W₀ loc) {loc : Nat} (hlt : loc < m₀) :
    isFieldLoc W loc = isFieldLoc W₀ loc := by
  simp [isFieldLoc, hroles loc hlt]

theorem worldPreds_fieldOk_of_roles_eq {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ : Heap}
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hroles : ∀ loc, loc < h₀.length → roleAt W loc = roleAt W₀ loc) :
    (CallEffects.WorldPreds.ofWorld W₀).FieldOk W := by
  intro loc hl
  obtain ⟨r, hr, _⟩ := isFieldLoc_role hl
  have hlt : loc < h₀.length := by
    have hlen : (roles W₀).length = h₀.length := by
      have := hok₀.1.1; simp [roles, toList] at this ⊢; omega
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1
  rw [isFieldLoc_of_roles_eq hroles hlt]; exact hl

theorem wext_compose {k₀ n₁ n₂ : Nat} {W₀ : WorldT k₀} {W₁ : WorldT n₁} {W₂ : WorldT n₂}
    (h1 : n₁ ≤ k₀) (h2 : n₂ ≤ n₁)
    (he1 : WExt (trunc n₁ h1 W₀) W₁) (he2 : WExt (trunc n₂ h2 W₁) W₂) :
    WExt (trunc n₂ (Nat.le_trans h2 h1) W₀) W₂ := by
  have ht : trunc n₂ (Nat.le_trans h2 h1) W₀ = trunc n₂ h2 (trunc n₁ h1 W₀) := by
    rw [trunc_trunc]
  rw [ht]
  exact WExt_trans (WExt_trunc h2 he1) he2

private theorem roles_of_wext {n m : Nat} {W : WorldT n} {V : WorldT m} {h : Heap}
    (hle : m ≤ n) (hw : WExt (trunc m hle W) V) (hok : HeapOk n W h)
    {loc : Nat} (hlt : loc < h.length) :
    roleAt V loc = roleAt W loc := by
  have hlen : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hltW : loc < (roles W).length := by rw [roles_length, hlen]; omega
  obtain ⟨r, hrl⟩ : ∃ r, roleAt W loc = some r := ⟨(roles W)[loc], List.getElem?_eq_getElem hltW⟩
  have htr : roleAt (trunc m hle W) loc = some r := by simp [roleAt_trunc, hrl]
  rw [WExt_roleAt hw htr, hrl]

theorem steps_length_le_poly : ∀ {k h₁ h₂ t₁ t₂}, Steps k h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length
  | _, _, _, _, _, .refl => Nat.le_refl _
  | _, _, _, _, _, .next hs hrest => Nat.le_trans (Footprints.step_length_le hs) (steps_length_le_poly hrest)

/-- Every location directly referenced inside `tmVals v` of a value with `RefsOk W v`
is `< h.length` when `HeapOk n W h`. -/
theorem refsOk_noPrivRef_ge {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    {P : Nat → Prop}
    (hok : HeapOk n W h) (hrf : RefsOk W v) (hge : ∀ l, P l → h.length ≤ l) :
    CallEffects.NoPrivRef P v := by
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_role : ∀ {l r}, roleAt W l = some r → l < h.length := fun {l _} hr => by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1
  intro x hx l hdl hpl
  have hmem_vals : x ∈ TolerantFrames.Reach.vals TolerantFrames.Reach.allC TolerantFrames.Reach.Realm.all true true v := by
    rw [← PolyCalls.tmVals_eq_vals]; exact hx
  have hrfx : TolerantFrames.Reach.RefsOkN W x :=
    TolerantFrames.Reach.vals_refsOkN (TolerantFrames.Reach.RefsOk.refsOkN hrf) hmem_vals
  have hlt : l < h.length := by
    rcases hdl with ⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, len, i, rfl⟩ | ⟨ls, rfl, hmem⟩ | ⟨f, buf, cs, rfl, hmem⟩
    · have hsr := hrfx (.slot k l) (TolerantFrames.Reach.slot_mem_refs (c := c) (i := i) (lookup_mem_pair hlk)) (by simp)
      simp only [RefOk] at hsr
      cases hr : roleAt W l with | none => rw [hr] at hsr; exact hsr.elim | some r => exact lt_of_role hr
    · have hsr := hrfx (.view l f len (fs.lookup arraySpineKey).isNone) (by simp [refs]) (by simp)
      obtain ⟨_, _, _, hrl⟩ := hsr; exact lt_of_role hrl
    · have hsr := hrfx (.elem l) (by simp [refs, spineRefs, hmem]) (by simp)
      obtain ⟨_, hrl⟩ := hsr; exact lt_of_role hrl
    · have hsr := hrfx (.elem l) (by simp [refs, hmem]) (by simp)
      obtain ⟨_, hrl⟩ := hsr; exact lt_of_role hrl
  exact Nat.not_lt.mpr (hge l hpl) hlt

theorem noPrivRef_union {P Q : Nat → Prop} {t : Tm}
    (hp : CallEffects.NoPrivRef P t) (hq : CallEffects.NoPrivRef Q t) :
    CallEffects.NoPrivRef (fun l => P l ∨ Q l) t :=
  fun x hx l hdl h => h.elim (hp x hx l hdl) (hq x hx l hdl)

theorem noPrivRef_mono {P Q : Nat → Prop} {t : Tm}
    (hsub : ∀ l, P l → Q l) (hq : CallEffects.NoPrivRef Q t) :
    CallEffects.NoPrivRef P t :=
  fun x hx l hdl hp => hq x hx l hdl (hsub l hp)

/-- Decompose `SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l`
into local-confinement specs plus `g.framedAt (some conf) l` specs. -/
theorem framedAt_combined {conf : LocalConfinement.Table} {g : PolyCalls.Goal}
    {l : Nat} {Ss : List Confinement.FrameSpec}
    (h : SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l = some Ss) :
    ∀ S ∈ Ss,
      (l ∈ conf.framedNodes ∧ S = .footprint (Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr)) ∨
      (∃ w, (l, w) ∈ conf.outsideNodes ∧ S = .outside w (conf.at l).holders) ∨
      (∃ sp, (l, sp) ∈ conf.modOutsideNodes ∧ ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ []) ∧
        S = .modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l)) ∨
      (∃ ci, g.callInsts.find? (·.node == l) = some ci ∧
        (S = .modSpec ci.resultSpec ci.pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields [] ∨
         (PolyCalls.specOnlyPrivOwned (conf.at l).owned (conf.at l).ownedArr ci.resultSpec = true ∧
          S = .outside ci.width (conf.at l).holders))) ∨
      (∃ sp cb, g.callInsts.find? (·.node == l) = none ∧ g.selfPoly = some sp ∧
        sp.cbNodes.find? (·.node == l) = some cb ∧
        S = .modSpec cb.boundAtNode cb.pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields []) ∨
      (∃ sp spMod, g.callInsts.find? (·.node == l) = none ∧ g.selfPoly = some sp ∧
        sp.cbNodes.find? (·.node == l) = none ∧
        (l, spMod) ∈ conf.modOutsideNodes ∧
        S = .modSpec spMod (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l) [] [] (sp.keptPublicReachesAt conf l)) := by
  simp only [SinglePass.framedAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', Ss'⟩, hfind, hSs⟩ := h
  simp only at hSs
  subst hSs
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : l' = l := by
    have := List.find?_some hfind
    simpa only [beq_iff_eq] using this
  subst heq
  simp only [SinglePass.combinedFramed, List.mem_filterMap] at hmem
  obtain ⟨l₀, _, hpair⟩ := hmem
  split at hpair
  · cases hpair
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    intro S hS
    simp only [List.mem_append] at hS
    rcases hS with hbase | hpoly
    · cases hfb : conf.framedPolyBase.find? (·.1 == l₀) with
      | none => rw [hfb] at hbase; cases hbase
      | some p =>
        rw [hfb] at hbase
        simp only [Option.map_some, Option.getD_some] at hbase
        have hm := List.mem_of_find?_eq_some hfb
        have hpeq : p.1 = l₀ := by simpa only [beq_iff_eq] using List.find?_some hfb
        simp only [LocalConfinement.Table.framedPolyBase, List.mem_filterMap] at hm
        obtain ⟨l₁, _, hp1⟩ := hm
        split at hp1
        · cases hp1
        · simp only [Option.some.injEq] at hp1
          have hl1 : l₁ = l₀ := by
            have := congrArg Prod.fst hp1
            simpa [hpeq] using this
          subst hl1
          have hp2 : p.2 = conf.specsAtPolyBase l₁ := (congrArg Prod.snd hp1).symm
          rw [hp2] at hbase
          simp only [LocalConfinement.Table.specsAtPolyBase, List.mem_append, List.mem_filterMap, List.mem_filter] at hbase
          rcases hbase with (hs1 | hs2) | hs3
          · split at hs1
            · rename_i hc
              simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
              simp only [List.mem_singleton] at hs1
              exact .inl ⟨hc.1, hs1⟩
            · cases hs1
          · obtain ⟨⟨l₂, w⟩, ⟨hm_out, hbeq⟩, hopt⟩ := hs2
            have hl2 : l₂ = l₁ := by simpa using hbeq
            subst hl2
            split at hopt
            · cases hopt
            · simp only [Option.some.injEq] at hopt
              exact .inr (.inl ⟨w, hm_out, hopt.symm⟩)
          · obtain ⟨⟨l₂, sp⟩, ⟨hm_mod, hbeq⟩, hopt⟩ := hs3
            have hl2 : l₂ = l₁ := by simpa using hbeq
            subst hl2
            split at hopt
            · cases hopt
            · rename_i hne_emp
              simp only [Option.some.injEq] at hopt
              have hne : (conf.at l₂).publicSlots ≠ [] ∨ conf.directPathsAt l₂ ≠ [] := by
                by_cases h1 : (conf.at l₂).publicSlots = []
                · right; intro h2; exact hne_emp (by simp [h1, h2])
                · exact .inl h1
              exact .inr (.inr (.inl ⟨sp, hm_mod, hne, hopt.symm⟩))
    · cases hfp : (g.framed (some conf)).find? (·.1 == l₀) with
      | none => rw [hfp] at hpoly; cases hpoly
      | some p =>
        rw [hfp] at hpoly
        simp only [Option.map_some, Option.getD_some] at hpoly
        have hm := List.mem_of_find?_eq_some hfp
        have hpeq : p.1 = l₀ := by simpa only [beq_iff_eq] using List.find?_some hfp
        simp only [PolyCalls.Goal.framed, List.mem_filterMap] at hm
        obtain ⟨l₁, _, hp1⟩ := hm
        split at hp1
        · cases hp1
        · simp only [Option.some.injEq] at hp1
          have hl1 : l₁ = l₀ := by
            have := congrArg Prod.fst hp1
            simpa [hpeq] using this
          subst hl1
          have hp2 : p.2 = g.framedAt (some conf) l₁ := (congrArg Prod.snd hp1).symm
          rw [hp2] at hpoly
          unfold PolyCalls.Goal.framedAt at hpoly
          dsimp only at hpoly
          cases hci : g.callInsts.find? (·.node == l₁) with
          | some ci =>
            simp only [hci] at hpoly
            split at hpoly
            · rename_i hpo
              simp only [List.mem_append, List.mem_singleton] at hpoly
              rcases hpoly with rfl | rfl
              · exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inl rfl⟩)))
              · exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inr ⟨hpo, rfl⟩⟩)))
            · simp only [List.mem_singleton] at hpoly
              exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inl hpoly⟩)))
          | none =>
            simp only [hci] at hpoly
            cases hsp : g.selfPoly with
            | none => simp only [hsp] at hpoly; cases hpoly
            | some sp =>
              simp only [hsp] at hpoly
              cases hcb : sp.cbNodes.find? (·.node == l₁) with
              | none =>
                simp only [hcb] at hpoly
                split at hpoly
                · cases hpoly
                · split at hpoly
                  · cases hpoly
                  · simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hpoly
                    obtain ⟨⟨l₂, spMod⟩, ⟨hm_mod, rfl⟩, rfl⟩ := hpoly
                    exact .inr (.inr (.inr (.inr (.inr ⟨sp, spMod, rfl, rfl, hcb, hm_mod, rfl⟩))))
              | some cb =>
                simp only [hcb, List.mem_singleton] at hpoly
                exact .inr (.inr (.inr (.inr (.inl ⟨sp, cb, rfl, rfl, hcb, hpoly⟩))))

/-- Unpack `checkWalkConfinement` with `extraSpec` at a visited node. -/
theorem checkNode_of_walkConfinement_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec} {extraConf : Bool}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w extraSpec extraConf = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    SinglePass.checkStartConfinement inputsLen start conf = true ∧
    ∃ cl, claims[l]? = some cl ∧
      LocalConfinement.checkNode G I codes sums claims conf l node cl st.stepK st.stepDeriv (extraSpec l) extraConf st.stepEffect = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have hall := List.all_eq_true.mp h.2 l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at hall
  cases hcl : claims[l]? with
  | none => rw [hcl] at hall; cases hall
  | some cl =>
    rw [hcl] at hall
    dsimp only at hall
    exact ⟨h.1.1, cl, rfl, (LocalConfinement.checkNodeFast_eq G I codes sums claims conf l node cl st.stepK st.stepDeriv (extraSpec l) extraConf st.stepEffect).symm.trans hall⟩

/-- Unpack `checkWalkPoly` at a visited node. -/
theorem checkNode_of_walkPoly {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {entryIndices : List HeapKnowledge.IndexAtom} {ens : List HeapKnowledge.IndexFact}
    {goalSlot : Option Nat}
    (h : SinglePass.checkWalkPoly G I codes sums P claims start inputs polyCodes g conf w entryIndices ens goalSlot = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    PolyCalls.checkGoalStart g start = true ∧
    ScopedCallbacks.checkScopedStart G g start ((claims[start]?).map (·.context) |>.getD []) entryIndices ens goalSlot = true ∧
    ∃ cl, claims[l]? = some cl ∧
      PolyCalls.checkGoalNode G I codes sums inputs polyCodes g conf l node cl st.stepK st.stepDeriv = true ∧
      ScopedCallbacks.checkGoalScopedNode G I codes sums claims polyCodes g conf l node cl st.stepK st.stepDeriv st.stepEffect = true := by
  simp only [SinglePass.checkWalkPoly, Bool.and_eq_true] at h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have hall := List.all_eq_true.mp h.2 l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at hall
  cases hcl : claims[l]? with
  | none => rw [hcl] at hall; cases hall
  | some cl =>
    rw [hcl] at hall
    simp only [Bool.and_eq_true] at hall
    exact ⟨h.1.1.1, h.1.1.2, cl, rfl, hall.1, hall.2⟩

theorem start_ok_of_walkConfinement_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec} {extraConf : Bool}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w extraSpec extraConf = true) :
    SinglePass.checkStartConfinement inputsLen start conf = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  exact h.1.1

theorem start_ok_of_walkPoly {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {entryIndices : List HeapKnowledge.IndexAtom} {ens : List HeapKnowledge.IndexFact}
    {goalSlot : Option Nat}
    (h : SinglePass.checkWalkPoly G I codes sums P claims start inputs polyCodes g conf w entryIndices ens goalSlot = true) :
    PolyCalls.checkGoalStart g start = true ∧
    ScopedCallbacks.checkScopedStart G g start ((claims[start]?).map (·.context) |>.getD []) entryIndices ens goalSlot = true ∧
    ∀ l, (conf.at l).modClosure = [] := by
  simp only [SinglePass.checkWalkPoly, Bool.and_eq_true] at h
  refine ⟨h.1.1.1, h.1.1.2, fun l => ?_⟩
  by_cases hlt : l < conf.nodes.size
  · simp only [LocalConfinement.Table.at, Array.getD, hlt, ↓reduceDIte]
    exact List.isEmpty_iff.mp (Array.all_eq_true.mp h.1.2 l hlt)
  · simp [LocalConfinement.Table.at, Array.getD, hlt]

theorem confinedWith_of_start {inputsLen start : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true) :
    LocalConfinement.ConfinedWith conf widthFn start ρ m₀ h (fun _ => False) := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true, List.isEmpty_iff] at hst
  obtain ⟨⟨⟨⟨⟨⟨ho, ha⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hst
  refine ⟨fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => LocalConfinement.allHeapNoPriv_empty h⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

theorem oldPublicAt_of_start_poly {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    LocalConfinement.OldPublicAt conf start ρ W₀ h₀ h₀ := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true] at hst
  have hff : (conf.at start).freshFields = [] := List.isEmpty_iff.mp hst.1.1.2
  have h2 := hst.2
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at h2
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
    exact LocalConfinement.oldPublicAt_empty h2.1 hff
  | some mh =>
    rw [hm] at h2 hpub
    obtain ⟨hcl, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok hpub
    refine ⟨fun _ => ⟨hcl, fun x hx => ?_⟩, fun x hx => by rw [hff] at hx; cases hx⟩
    have h1 := List.all_eq_true.mp h2 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

theorem directPublicAt_of_start_poly {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartDirectPublic inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    LocalConfinement.DirectPublicAt conf start ρ W₀ h₀ := by
  simp only [SinglePass.checkStartDirectPublic] at hst
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at hst
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hst
    exact LocalConfinement.directPublicAt_empty hst.1.1
  | some mh =>
    rw [hm] at hst hpub
    simp only [Bool.and_eq_true] at hst
    obtain ⟨hcl, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok hpub
    intro _
    refine ⟨hcl, fun x hx => ?_⟩
    have h1 := List.all_eq_true.mp hst.1 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- Turn `specOnlyPrivOwned` + `EffectSpec.Holds` at node `l` into
`(FrameSpec.outside (widthFn l) (conf.at l).holders).SupportedIn`. -/
theorem outside_supportedIn_of_privOwned {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {l : Nat} {sp : CallEffects.EffectSpec}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀_len : Nat} {h h' : Heap} {Priv : Nat → Prop}
    (hpo : PolyCalls.specOnlyPrivOwned (conf.at l).owned (conf.at l).ownedArr sp = true)
    (hsp : sp.Holds modLoc ρ h h')
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀_len h Priv) :
    ∀ k, (Confinement.FrameSpec.outside (widthFn l) (conf.at l).holders).SupportedIn k ρ h h' := by
  intro _ T hT e he loc v hmem hv
  have hnot_priv : ¬ Priv loc :=
    Confinement.outsideRegion_not_priv hcf.2.1 hcf.2.2.2.2.2.1 (List.all_eq_true.mp hT e he) hmem
  simp only [PolyCalls.specOnlyPrivOwned, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at hpo
  obtain ⟨hdflt, hall⟩ := hpo
  have hcov_k : ∀ c ∈ sp.cov modLoc ρ h loc, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmR, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmR with rfl | hpr
    · rfl
    · have hpr' : PolyCalls.isPrivOwnedRegion (conf.at l).owned (conf.at l).ownedArr R = true := by
        simp only [PolyCalls.isPrivOwnedRegion, beq_iff_eq]; exact hpr
      exact False.elim (hnot_priv (PolyCalls.privOwnedRegion_mem_priv hcf.2.2.1 hcf.2.2.2.1 hpr' hRm))
  have hbnd : sp.bnd modLoc ρ h loc = .keep := by
    unfold EffectSpec.bnd
    cases hcs : sp.cov modLoc ρ h loc with
    | nil => exact hdflt
    | cons d ds =>
      have hall_k : ∀ x ∈ d :: ds, x = .keep := fun x hx => hcov_k x (by rw [hcs]; exact hx)
      have hmax_k : ∀ (xs : List Change), (∀ x ∈ xs, x = .keep) → maxChanges xs = .keep := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have hy : y = .keep := hxs y (List.mem_cons_self ..)
          have hys : maxChanges ys = .keep := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          subst hy; unfold maxChanges at hys ⊢; simp [hys, Change.max]
      exact hmax_k (d :: ds) hall_k
  obtain ⟨v', hv', hch⟩ := hsp.2 loc v hv
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  exact ⟨v', hv', hch ▸ Change.Holds.refl _ _ _⟩

/-- Turn a checked `EffectSpec.Holds modLoc` at node `l` (for any `modLoc` agreeing
with `isConfined W₀` below `h₀.length`) into `FrameSpec.modSpec.SupportedIn`. -/
theorem modSpec_supportedIn_of_holds {k₀ : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {l : Nat} {sp : CallEffects.EffectSpec} {pubSlots : List Nat}
    {modLoc : CallEffects.WorldPreds} {ε : HeapKnowledge.EntryState} {k : HeapKnowledge.Knowledge} {ρ : Env}
    {W₀ : WorldT k₀} {h₀ : Heap} {s : IndexedHeap} {h' : Heap} {Priv : Nat → Prop}
    (hwf : sp.wf = true)
    (hsp : sp.Holds modLoc ρ s.h h')
    (hmod : ∀ loc, loc < h₀.length → modLoc.modLoc loc = isConfined W₀ loc)
    (hwp : modLoc.FieldOk s.W)
    (hpub_sub : pubSlots.all (conf.at l).publicSlots.contains = true)
    (hk : HeapKnowledge.Holds k ε ρ s.h)
    (hρ : RootsOk s.W ρ)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h) :
    (Confinement.FrameSpec.modSpec sp pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields []).SupportedIn
      k ρ s.h h' := by
  intro q hq T hT
  obtain ⟨hbd, _, hof, hoa, _, _⟩ := hcf
  obtain ⟨hold_pub, hff⟩ := hold
  have hpub_of : ∀ x, pubSlots.contains x = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ s.h ∧ ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by
    intro x hpx
    have hmem : x ∈ (conf.at l).publicSlots :=
      List.contains_iff_mem.mp (List.all_eq_true.mp hpub_sub x (List.contains_iff_mem.mp hpx))
    have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hmem; cases hmem
    obtain ⟨hcl, hdir⟩ := hold_pub hne
    exact ⟨hcl, hdir x hmem⟩
  exact Confinement.specKeepsFootprint_supported_gen hwf hT hsp hk s.ok hρ hwp
    (fun x r loc hpx hr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hop := ModuleOwnership.oldPublic_region_mem hcl hdir r hr hm
      rw [hmod loc hop.1]
      exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
    (fun x acc loc hpx _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hop := ModuleOwnership.oldPublic_reachMem hcl hdir hm
      rw [hmod loc hop.1]
      exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
    (fun x r r' loc hpx hr hlr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl hdir r hr hm).1
      cases hrm' : r'.mem ρ s.h loc with
      | false => rfl
      | true =>
        have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
        exact absurd hlt0 (Nat.not_lt.mpr hge))
    (fun x acc r' loc hpx hlr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl hdir hm).1
      cases hrm' : r'.mem ρ s.h loc with
      | false => rfl
      | true =>
        have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
        exact absurd hlt0 (Nat.not_lt.mpr hge))
    hq

/-- `callArgSlotOf` agrees with `CallEffects.callEnv` at every mapped position. -/
theorem callArgSlotOf_env {fn recv : Tm} {argTms : List Tm} {ρ : Env} {pos s : Nat}
    (h : PolyCalls.callArgSlotOf (.invoke fn recv argTms) pos = some s) :
    ρ s = CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos := by
  cases pos with
  | zero =>
    simp only [PolyCalls.callArgSlotOf] at h
    cases recv with
    | var j => simp only [Option.some.injEq] at h; subst h; simp [CallEffects.callEnv, instantiate]
    | _ => cases h
  | succ i =>
    simp only [PolyCalls.callArgSlotOf] at h
    cases hget : argTms[i]? with
    | none => rw [hget] at h; cases h
    | some a =>
      rw [hget] at h
      cases a with
      | var j =>
        simp only [Option.some.injEq] at h; subst h
        simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget, instantiate]
      | _ => cases h

/-- `selfNodeSlot` agrees with `Target.selfCallEnv` under `LinksAt`. -/
theorem selfNodeSlot_env {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {l : Nat} {ρ : Env} {owned : Nat → Prop}
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    {pos s : Nat} (h : PolyCalls.selfNodeSlot sp l pos = some s) :
    ρ s = Target.selfCallEnv sp.receiverless L d pos := by
  simp only [PolyCalls.selfNodeSlot, Option.bind_eq_some_iff] at h
  obtain ⟨origPos, hpos, hslot⟩ := h
  simp only [PolyCalls.EntryLinkNode.slotOf, List.findSome?_eq_some_iff] at hslot
  obtain ⟨l1, ⟨s', op'⟩, l2, hsplit, hs', _⟩ := hslot
  have hmem : (s', op') ∈ (sp.links.at l).links := by rw [hsplit]; simp
  split at hs'
  · rename_i hopeq
    simp only [Option.some.injEq] at hs'; subst hs'
    have hop : op' = origPos := beq_iff_eq.mp hopeq
    subst hop
    have hreq : ρ s' = envOf L d op' := hln.1 s' op' hmem
    rw [hreq]
    unfold PolyCalls.selfEntryPos at hpos
    unfold Target.selfCallEnv
    cases hr : sp.receiverless with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpos ⊢
      subst hpos; rfl
    | true =>
      simp only [hr, ↓reduceIte] at hpos ⊢
      cases pos with
      | zero => cases hpos
      | succ i =>
        simp only [Option.some.injEq] at hpos; subst hpos; rfl
  · cases hs'

/-- `EffectSpec.bnd` agrees under two `WorldPreds` that match at `loc`. -/
theorem effectSpec_bnd_modLoc_congr {sp : EffectSpec} {m₁ : CallEffects.WorldPreds} {nw : Nat} {W : WorldT nw}
    {ρ : Env} {h : Heap} {loc : Nat} (heq : m₁.modLoc loc = isConfined W loc ∧ m₁.fieldLoc loc = isFieldLoc W loc) :
    sp.bnd m₁ ρ h loc = sp.bnd (CallEffects.WorldPreds.ofWorld W) ρ h loc := by
  have hcov : sp.cov m₁ ρ h loc = sp.cov (CallEffects.WorldPreds.ofWorld W) ρ h loc := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro ⟨R, c⟩ _
    cases R with
    | modState => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, heq.1]
    | fields => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, heq.2]
    | base _ => rfl
    | reach _ _ => rfl
  simp [EffectSpec.bnd, hcov]

/-- `PolyCodesSound` specialized to a fixed graph `G` (typically `reassign G₀ η`). -/
def PolyCodesSoundAt (G : NormalGraph ι) (pcs : List (PolyCodeEntry ι)) : Prop :=
  ∀ pce ∈ pcs,
    let e := pce.entry
    e.spine = none ∧
    match pce.kind with
    | .closed codeSpec =>
        ∀ (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning G e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning G)) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length), meaning G (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          SafePostExcV (excOf G) (meaning G e.row.result)
            (fun _ _ h' _ => codeSpec.Holds (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h')
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)
    | .wrapper extra capCbIdx codeBound capNonEscaping =>
        ∀ (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag)
          (cbSig_cap : Fam × ArgFam × Fam)
          (I_cb : Val → List Val → Heap → Heap → Prop),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning G e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning G)) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length),
            if capNonEscaping && i == capCbIdx then
              CallEffects.ScopedArg (meaning G (e.captures.getD i [])) m V caps[i]
            else meaning G (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          cbSigOf G (meaning G) (e.captures.getD capCbIdx []) cbSig_cap.1 cbSig_cap.2.1 cbSig_cap.2.2 →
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
                   SafePostExcV (excOf G) cbSig_cap.2.2
                     (fun _ _ h₂ _ => I_cb r_c args_c h₁ h₂)
                     (fun _ _ _ _ => True) m' V' h₁ res_c) →
          SafePostExcV (excOf G) (meaning G e.row.result)
            (fun _ _ h' _ => CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h'
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]))
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)

omit [DecidableEq ι] in
theorem polyCodesSound_at {G : NormalGraph ι} {pcs : List (PolyCodeEntry ι)}
    (h : PolyCodesSound G pcs) (η : MixedAssignment ι) :
    PolyCodesSoundAt (reassign G η) pcs := by
  intro pce hpce
  obtain ⟨hsp, hbody⟩ := h pce hpce
  refine ⟨hsp, ?_⟩
  cases hk : pce.kind with
  | closed codeSpec =>
    rw [hk] at hbody
    exact hbody η
  | wrapper extra capCbIdx codeBound capNonEscaping =>
    rw [hk] at hbody
    exact hbody η

theorem change_le_trans_poly {a b c : Change}
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [Change.le, Change.rank] at h1 h2 ⊢

theorem le_maxChanges_of_mem_poly {c : Change} {cs : List Change} (hm : c ∈ cs) :
    c.le (maxChanges cs) = true := by
  induction cs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · change c.le (Change.max c (maxChanges rest)) = true
      cases c <;> cases maxChanges rest <;> rfl
    · change c.le (Change.max a (maxChanges rest)) = true
      have h1 := ih hr
      generalize maxChanges rest = m at h1 ⊢
      cases c <;> cases a <;> cases m <;> simp [Change.max, Change.le, Change.rank] at h1 ⊢

theorem maxChanges_eq_keep_of_all {cs : List Change} (h : ∀ x ∈ cs, x = .keep) :
    maxChanges cs = .keep := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    change Change.max a (maxChanges rest) = .keep
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl

/-- A region with `regionReadsNoHeap R = true` and `R ≠ .modState` only selects
locations `< h₀.length` whenever `HeapOk n W h₀` and `RootsOk W ρ`. -/
theorem regionReadsNoHeap_lt {n : Nat} {W : WorldT n} {h₀ h₁ : Heap} {ρ : Env}
    {modLoc : CallEffects.WorldPreds} {R : EffectRegion}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ)
    (hnh : regionReadsNoHeap R = true) (hne : R ≠ .modState)
    {loc : Nat} (hm : R.mem modLoc ρ h₁ loc = true) : loc < h₀.length := by
  have hlen : (roles W).length = h₀.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_field : ∀ (x : Nat) (fk : PropKey), (fk, loc) ∈ Footprints.fieldsOf (ρ x) → loc < h₀.length := by
    intro x fk hfl
    have hrf := hρ x
    have hmem : Ref.slot fk loc ∈ refs (ρ x) := by
      cases hv : ρ x with
      | objAt fs c oid =>
        rw [hv] at hfl
        exact TolerantFrames.Reach.slot_mem_refs (c := c) (i := oid) hfl
      | _ => simp [hv, Footprints.fieldsOf] at hfl
    have hro := hrf (.slot fk loc) hmem
    simp only [RefOk] at hro
    cases hrole : roleAt W loc with
    | none => rw [hrole] at hro; exact hro.elim
    | some _ => rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrole).1
  cases R with
  | modState => exact absurd rfl hne
  | fields => simp [regionReadsNoHeap] at hnh
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field x fk =>
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      cases hlk : (Footprints.fieldsOf (ρ x)).lookup fk with
      | none => rw [hlk] at hm; cases hm
      | some l' =>
        rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
        exact lt_of_field x fk (lookup_mem_pair hlk)
    | fields x =>
      simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hm
      simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
      exact lt_of_field x fk hfl
    | spine x p =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hρx : ρ x with
        | objAt fs c oid =>
          rw [hρx] at hm; simp only [HeapKnowledge.elementsOf] at hm
          cases hlk : fs.lookup arraySpineKey with
          | none =>
            rw [hlk] at hm
            cases c with
            | view s fmt len =>
              simp only [Option.some.injEq] at hm; subst hm
              have hrf := hρ x; rw [hρx] at hrf
              have hmem : Ref.view s fmt len true ∈ refs (.objAt fs (.view s fmt len) oid) := by
                simp [refs, hlk]
              have hro := hrf (.view s fmt len true) hmem
              simp only [RefOk] at hro
              cases hrole : roleAt W s with
              | none => rw [hrole] at hro; obtain ⟨_, _, _, hbad⟩ := hro; cases hbad
              | some _ => rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrole).1
            | _ => simp at hm
          | some l' =>
            rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
            exact lt_of_field x arraySpineKey (by simp only [Footprints.fieldsOf, hρx]; exact lookup_mem_pair hlk)
        | _ => rw [hρx] at hm; simp [HeapKnowledge.elementsOf] at hm
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | cells _ => simp [regionReadsNoHeap] at hnh
    | viewBuffer _ _ => simp [regionReadsNoHeap] at hnh
    | all => simp [regionReadsNoHeap] at hnh
    | cls _ => simp [regionReadsNoHeap] at hnh
    | allFields => simp [regionReadsNoHeap] at hnh
    | path x p fk =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hlk : (Footprints.fieldsOf (ρ x)).lookup fk with
        | none => rw [hlk] at hm; cases hm
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact lt_of_field x fk (lookup_mem_pair hlk)
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff] at hm
        simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
        exact lt_of_field x fk hfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathCells _ _ => simp [regionReadsNoHeap] at hnh
    | elemSpines _ => simp [regionReadsNoHeap] at hnh

/-- Under `modStateBoundGuard totalSpec nc B`, every location `m ≥ s.h.length` has
`B.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ m = .any` at any heap `h₁` where `totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₁`
holds. -/
theorem bnd_any_ge_of_guard {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {conf : LocalConfinement.Table} {widthFn : Nat → Nat} {l : Nat}
    {s : IndexedHeap} {h₁ : Heap} {ρ : Env} {totalSpec B : EffectSpec}
    {links : HeapLinks.Links}
    (htot_wf : totalSpec.wf = true)
    (htot : totalSpec.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h h₁)
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedAt conf widthFn l ρ h₀.length s.h)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hlinks : HeapLinks.Holds links ρ s.h)
    (hgd : PolyCalls.modStateBoundGuard totalSpec (conf.at l) B links = true)
    {m : Nat} (hge : s.h.length ≤ m) :
    B.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ m = .any := by
  simp only [PolyCalls.modStateBoundGuard, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, Bool.or_eq_true] at hgd
  obtain ⟨⟨hdflt, hBwf⟩, hent⟩ := hgd
  unfold EffectSpec.bnd
  cases hcov : B.cov (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ m with
  | nil => exact hdflt
  | cons c cs =>
    have hc_mem : c ∈ B.cov (CallEffects.WorldPreds.ofWorld s.W) ρ h₁ m := by rw [hcov]; simp
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, hc_eq⟩ := hc_mem
    subst hc_eq
    have h1 := hent (R, c') hmem
    rcases h1.2 with (hnh | rfl) | hreach
    · exact absurd (regionReadsNoHeap_lt s.ok hρ hnh h1.1 hrm) (Nat.not_lt.mpr hge)
    · have hle : Change.any.le (maxChanges (.any :: cs)) = true :=
        le_maxChanges_of_mem_poly (by simp)
      cases hm : maxChanges (.any :: cs) <;> simp [hm, Change.le, Change.rank] at hle ⊢
    · cases R with
      | base _ | modState | fields => simp at hreach
      | reach x acc =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hreach
        rcases hreach with hkept_any | ⟨hdflt_tot, hdisj_tot⟩
        · obtain ⟨⟨y, accY⟩, hmem_kept, hcond⟩ := List.any_eq_true.mp hkept_any
          have hpcY : AccPath.prefixClosed accY = true := by
            simp only [Confinement.specKeptReaches, List.mem_filterMap] at hmem_kept
            obtain ⟨⟨R0, ch0⟩, hmem0, hres0⟩ := hmem_kept
            cases R0 with
            | base _ | modState | fields => simp at hres0
            | reach y0 acc0 =>
              simp only at hres0
              split at hres0
              · cases hres0
                have := List.all_eq_true.mp htot_wf (.reach y accY, ch0) hmem0
                simpa [EffectRegion.wf] using this
              · cases hres0
          have hkeepY : ∀ loc, CallEffects.reachMem accY ρ s.h y loc = true → h₁[loc]? = s.h[loc]? := by
            intro loc hloc
            have hlt : loc < s.h.length := CallEffects.reachMem_lt_length s.ok hρ hpcY hloc
            have hbnd : totalSpec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = .keep := by
              obtain ⟨Priv, hbd_p, _, hof_p, hoa_p, _, _⟩ := hcf
              exact Confinement.specKeptReaches_bnd_gen htot_wf hmem_kept s.ok hρ
                (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
                (fun y' acc' loc' hpy _ hrm' => by
                  have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hpy; cases hpy
                  obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                  have hy := hpub_old y' (List.contains_iff_mem.mp hpy)
                  have hop := ModuleOwnership.oldPublic_reachMem hcl_old hy hrm'
                  change isConfined s.W loc' = false
                  rw [isConfined_of_roles_eq hroles hop.1]
                  exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
                (fun y' acc' r' loc' hpy hloc' _ hrm' => by
                  have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hpy; cases hpy
                  obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                  have hy := hpub_old y' (List.contains_iff_mem.mp hpy)
                  have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl_old hy hrm').1
                  cases hrm'' : r'.mem ρ s.h loc' with
                  | false => rfl
                  | true =>
                    have hge0 := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd_p l' hp).1) hof_p hoa_p hold.2 hloc' hrm''
                    exact absurd hlt0 (Nat.not_lt.mpr hge0))
                hlt hloc
            obtain ⟨v, hv⟩ : ∃ v, s.h[loc]? = some v := ⟨s.h[loc], List.getElem?_eq_getElem hlt⟩
            obtain ⟨v', hv', hch⟩ := htot.2 loc v hv
            rw [hbnd] at hch; simp only [Change.Holds] at hch
            rw [hv', hv, hch]
          have hrmY1 : CallEffects.reachMem accY ρ h₁ y m = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨rfl, rfl⟩ | hsub
            · exact hrm
            · exact PolyCalls.subReachFrom_sound hlinks hkeepY 4 y []
                (by simp [CallEffects.reachVals]) (by simp [CallEffects.reachVals]) hsub m hrm
          have hrm0 : CallEffects.reachMem accY ρ s.h y m = true := by
            rw [← CallEffects.reachMem_stable hpcY hkeepY m]; exact hrmY1
          exact absurd (CallEffects.reachMem_lt_length s.ok hρ hpcY hrm0) (Nat.not_lt.mpr hge)
        · have hwfR : (EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hBwf (.reach x acc, c') hmem
          have hpc : AccPath.prefixClosed acc = true := by simpa [EffectRegion.wf] using hwfR
          have hkeep : ∀ loc, CallEffects.reachMem acc ρ s.h x loc = true → h₁[loc]? = s.h[loc]? := by
            intro loc hloc
            have hlt : loc < s.h.length := CallEffects.reachMem_lt_length s.ok hρ hpc hloc
            have hbnd : totalSpec.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc = .keep := by
              obtain ⟨Priv, hbd_p, _, hof_p, hoa_p, _, _⟩ := hcf
              have hallK : ∀ ch ∈ totalSpec.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc, ch = .keep := by
                intro ch hch
                simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hch
                obtain ⟨⟨R', c''⟩, ⟨hmem', hrm'⟩, rfl⟩ := hch
                rcases hdisj_tot (R', c'') hmem' with ((hk | hd) | ⟨rfl, hpx⟩) | hloc'
                · exact hk
                · exact False.elim (EffectRegion.disjoint_sound s.ok hρ hρ (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
                    (List.all_eq_true.mp htot_wf (R', c'') hmem') hwfR hd hlt hrm' hloc)
                · have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hpx; cases hpx
                  obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                  have hx := hpub_old x (List.contains_iff_mem.mp hpx)
                  have hop := ModuleOwnership.oldPublic_reachMem hcl_old hx hloc
                  have hnc : isConfined s.W loc = false := by
                    rw [isConfined_of_roles_eq hroles hop.1]
                    exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop
                  simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hrm'; cases hrm'
                · cases R' with
                  | base r' =>
                    simp only [Bool.and_eq_true] at hloc'
                    have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hloc'; cases hloc'.2
                    obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                    have hx := hpub_old x (List.contains_iff_mem.mp hloc'.2)
                    have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl_old hx hloc).1
                    have hge0 := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd_p l' hp).1) hof_p hoa_p hold.2 hloc'.1 hrm'
                    exact absurd hlt0 (Nat.not_lt.mpr hge0)
                  | reach _ _ | modState | fields => simp at hloc'
              unfold EffectSpec.bnd
              cases hcv : totalSpec.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h loc with
              | nil => exact hdflt_tot
              | cons c1 cs1 => exact maxChanges_eq_keep_of_all fun ch hch => hallK ch (by rw [hcv]; exact hch)
            obtain ⟨v, hv⟩ : ∃ v, s.h[loc]? = some v := ⟨s.h[loc], List.getElem?_eq_getElem hlt⟩
            obtain ⟨v', hv', hch⟩ := htot.2 loc v hv
            rw [hbnd] at hch; simp only [Change.Holds] at hch
            rw [hv', hv, hch]
          have hrm0 : CallEffects.reachMem acc ρ s.h x m = true := by
            rw [← CallEffects.reachMem_stable hpc hkeep m]; exact hrm
          exact absurd (CallEffects.reachMem_lt_length s.ok hρ hpc hrm0) (Nat.not_lt.mpr hge)

/-- If `specReadsNoHeap spec = true`, `spec.dflt = .keep`, and `¬ spec.hasModState`,
then for every `m ≥ h₀.length`, `spec.bnd modLoc ρ h₁ m = .keep`. -/
theorem spec_keep_ge_of_noMod {n : Nat} {W : WorldT n} {h₀ h₁ : Heap} {ρ : Env}
    {modLoc : CallEffects.WorldPreds} {sp : EffectSpec}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ)
    (hnh : specReadsNoHeap sp = true) (hdflt : sp.dflt = .keep) (hnomod : sp.hasModState = false)
    {m : Nat} (hge : h₀.length ≤ m) :
    sp.bnd modLoc ρ h₁ m = .keep := by
  have hall_k : ∀ c ∈ sp.cov modLoc ρ h₁ m, c = .keep := by
    intro c hc_mem
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc_mem
    have hRnh : regionReadsNoHeap R = true := List.all_eq_true.mp hnh (R, c') hmem
    by_cases hR : R = .modState
    · subst hR
      by_cases hne : c' = .keep
      · exact hne
      · have : sp.hasModState = true := by
          simp only [EffectSpec.hasModState, List.any_eq_true]
          exact ⟨(.modState, c'), hmem, by simp [hne]⟩
        rw [this] at hnomod; cases hnomod
    · exact absurd (regionReadsNoHeap_lt hok hρ hRnh hR hrm) (Nat.not_lt.mpr hge)
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h₁ m with
  | nil => exact hdflt
  | cons c cs => exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcov]; exact hx))

end Helpers

/-! ## Section 2: `polyTree_sound` and `cbDerivSig_sound` -/

section PolyDerivSound
variable {ι : Type} [DecidableEq ι]

theorem scopedArg_of_maskVal {A : Fam} {n : Nat} {W : WorldT n} {v : Val}
    (h : A n W (ScopedCallbacks.maskVal v)) (hsc : Scoped 0 v) : CallEffects.ScopedArg A n W v := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact .inl h
    | bound _ _ _ | graph _ _ _ _ _ _ _ _ | view _ _ _ =>
      exact .inr ⟨⟨ScopedCallbacks.loopFnAt oid, h⟩, hsc, fs, _, oid, rfl, by simp⟩
  | _ => exact .inl h

theorem instantiate_maskScoped_of_not_mentions {S : List Nat} {ρ : Env} {t : Tm}
    (hm : ScopedCallbacks.tmMentionsAny S 0 t = false) :
    instantiate 0 (ScopedCallbacks.maskScoped S ρ) t = instantiate 0 ρ t :=
  ScopedCallbacks.instantiate_eq_of_not_mentions (fun _ hx => ScopedCallbacks.maskScoped_not_mem hx) t hm

theorem specMentionsNone_holds_maskScoped {S : List Nat} {ρ : Env}
    {sp : CallEffects.EffectSpec} (hsp : ScopedCallbacks.specMentionsNone S sp = true)
    (modLoc : CallEffects.WorldPreds) (h h' : Heap) :
    sp.Holds modLoc (ScopedCallbacks.maskScoped S ρ) h h' ↔ sp.Holds modLoc ρ h h' :=
  ScopedCallbacks.specMentionsNone_holds_iff (fun _ hx => ScopedCallbacks.maskScoped_not_mem hx) hsp modLoc h h'

private theorem indexFact_holdsAt_congr_env {F : HeapKnowledge.IndexFact} {ρ₁ ρ₂ : Env} {h : Heap}
    (hagree : ∀ s ∈ F.slots ++ F.entrySlots, ρ₁ s = ρ₂ s)
    (h1 : F.HoldsAt ⟨ρ₁, h⟩ ρ₁ h) : F.HoldsAt ⟨ρ₂, h⟩ ρ₂ h :=
  (HeapKnowledge.IndexFact.holdsAt_congr (fun s hs => hagree s (List.mem_append_left _ hs))).mp
    ((HeapKnowledge.IndexFact.holdsAt_congr_entry (ε := ⟨ρ₁, h⟩) (ε' := ⟨ρ₂, h⟩) rfl
      (fun s hs => hagree s (List.mem_append_right _ hs))).mp h1)

/-- Soundness of a local polymorphic `.app` rule (`allowPoly := true`), allowing
`nonEscaping` callback arguments to live in `S` (masked in `he`). -/
private theorem polyApp_local_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {ps : List (Sequent ι)} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {eff : CallEffects.Effect} {pe : CallEffects.PolyEffect}
    (hpe : eff.poly = some pe)
    (hl : ProgramCertificates.LocalUsing G images j (.app eff) ps codes (sums := sums)
      (allowRequires := true) (allowPoly := true))
    (ht : ∀ p ∈ ps, HasTyUsing G images p.context p.term p.type)
    (hv : ∀ p ∈ ps, ExpressionEffects.valueTerm p.term = true ∧ checkScope p.context.length p.term = true)
    {S : List Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context (ScopedCallbacks.maskScoped S ρ) n W)
    (hS : ∀ x ∈ S, isVal (ρ x) = true ∧ Scoped 0 (ρ x))
    (hfn_ns : ScopedCallbacks.tmMentionsAny S 0 (match j.term with | .invoke fn _ _ => fn | _ => .undef) = false)
    (hrecv_ns : ScopedCallbacks.tmMentionsAny S 0 (ExpressionEffects.receiverOf j.term) = false)
    (hargs_sc : ∀ i a, (ExpressionEffects.actualsOf j.term)[i]? = some a →
      ScopedCallbacks.tmMentionsAny S 0 a = false ∨
      ∃ s, a = .var s ∧ pe.callbacks.any (fun cb => cb.param == i && cb.nonEscaping) = true)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (hq : eff.Requires (ExpressionEffects.receiverOf (instantiate 0 ρ j.term))
      (ExpressionEffects.actualsOf (instantiate 0 ρ j.term)) h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    ∃ (fn r : Val) (args : List Val) (paramTys : List (Ty ι)),
      instantiate 0 ρ j.term = .invoke fn r args ∧
      isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
      RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
      (∀ (jas : List (Sequent ι)) (jf jr : Sequent ι), ps = jf :: jr :: jas →
        paramTys = jas.map Sequent.type) ∧
      (∀ (m : Nat) (hm : m < n) (U : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) U →
        WorldAdm U → HeapOk m U h →
        ∀ (cbSigs : Nat → Fam × ArgFam × Fam),
          (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param [])
            (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2) →
          ∀ (I : Nat → Val → List Val → Heap → Heap → Prop),
            (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
            (∀ idx B, pe.bounds[idx]? = some B →
              ∀ r_cb args_cb h₁ h₂,
                CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h h₁
                  (pe.noLeakOf fn) →
                B.Same (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h h₁ →
                I idx r_cb args_cb h₁ h₂ → B.Holds (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h₁ h₂) →
            (∀ c ∈ pe.callbacks,
              let cb := args.getD c.param .undef
              cb ≠ .undef → cb ≠ .nul →
              ∀ (m' : Nat) (hm' : m' < m) (V : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') U) V →
                WorldAdm V → ∀ (h₁ : Heap), HeapOk m' V h₁ → RefsOk V cb →
                  CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h h₁
                    (pe.noLeakOf fn) →
                  (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h h₁) →
                  ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m' V r_cb → RefsOk V r_cb →
                  ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                    (cbSigs c.param).2.1 m' V args_cb →
                    c.PreHolds args r_cb args_cb h₁ →
                    ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                      SafePostExcV (excOf G) (cbSigs c.param).2.2
                        (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                        (fun _ _ _ _ => True) m' V h₁ res_cb) →
            ∃ result, CallArguments.Invoke ⟨fn, r, args⟩ result ∧
              SafePostExcV (excOf G) (meaning G j.type)
                (fun k' V' h' u => eff.exitPostW .normal r args U h k' V' h' u ∧
                  CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (callEnv r args) h h'
                    (pe.noLeakOf fn))
                (eff.exitPostW .exceptional r args U h) m U h result) := by
  rcases j with ⟨Γ, t, A⟩
  cases t <;> try exact (hl : False).elim
  rename_i f rtm argTms
  rcases ps with _ | ⟨jf, _ | ⟨jr, jas⟩⟩
  · exact (hl : False).elim
  · exact (hl : False).elim
  let ρm := ScopedCallbacks.maskScoped S ρ
  obtain ⟨hΓf, htf, hΓr, htr, hargs, hundef, hcontexts, hL⟩ := hl
  have hctx : ∀ p ∈ jf :: jr :: jas, p.context = Γ := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hΓf
    · exact hΓr
    · exact hcontexts p hp
  have htyped : ∀ p ∈ jf :: jr :: jas, HasTyUsing G images Γ p.term p.type := fun p hp => by
    simpa only [hctx p hp] using ht p hp
  have hvals_m : ∀ p ∈ jf :: jr :: jas, isVal (instantiate 0 ρm p.term) = true := fun p hp =>
    ExpressionEffects.valueTerm_instantiate (hv p hp).1 (hv p hp).2 (by simpa [hctx p hp] using he)
  have hfn_eq_m : instantiate 0 ρ f = instantiate 0 ρm f :=
    (instantiate_maskScoped_of_not_mentions hfn_ns).symm
  have hrtm_eq_m : instantiate 0 ρ rtm = instantiate 0 ρm rtm :=
    (instantiate_maskScoped_of_not_mentions hrecv_ns).symm
  have hrefsOf := ExpressionEffects.invoke_refs htf htr hargs hundef href
  have hactual : (jas.take argTms.length).map (fun p => instantiate 0 ρ p.term) = argTms.map (instantiate 0 ρ) := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρ)) hargs
  have hactual_m : (jas.take argTms.length).map (fun p => instantiate 0 ρm p.term) = argTms.map (instantiate 0 ρm) := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρm)) hargs
  have hlen_args_le : argTms.length ≤ jas.length := by
    have := congrArg List.length hargs
    simp only [List.length_map, List.length_take] at this
    omega
  have harg_val_sc : ∀ i (hi : i < argTms.length),
      isVal (instantiate 0 ρ argTms[i]) = true ∧
      (instantiate 0 ρ argTms[i] = instantiate 0 ρm argTms[i] ∨
       (∃ s, argTms[i] = .var s ∧ s ∈ S ∧
        Scoped 0 (ρ s) ∧
        pe.callbacks.any (fun cb => cb.param == i && cb.nonEscaping) = true)) := by
    intro i hi
    have hgi : argTms[i]? = some argTms[i] := List.getElem?_eq_getElem hi
    have hpi : (jas[i]'(by omega)).term = argTms[i] := by
      have h1 := congrArg (fun l => l[i]?) hargs
      simp only [List.getElem?_map, List.getElem?_take, hi, ↓reduceIte,
        List.getElem?_eq_getElem (show i < jas.length by omega), Option.map_some, hgi, Option.some.injEq] at h1
      exact h1
    rcases hargs_sc i argTms[i] hgi with hnm | ⟨s, hvar, hne⟩
    · have heq : instantiate 0 ρ argTms[i] = instantiate 0 ρm argTms[i] :=
        (instantiate_maskScoped_of_not_mentions hnm).symm
      rw [heq]
      exact ⟨hpi ▸ hvals_m (jas[i]'(by omega)) (by simp), .inl rfl⟩
    · by_cases hs : s ∈ S
      · rw [hvar]
        have ⟨hv_s, hsc_s⟩ := hS s hs
        exact ⟨by simpa [instantiate] using hv_s, .inr ⟨s, rfl, hs, hsc_s, hne⟩⟩
      · have hns : S.contains s = false := by
          cases hcs : S.contains s with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hcs) hs
        have heq : instantiate 0 ρ argTms[i] = instantiate 0 ρm argTms[i] := by
          rw [hvar]; simp [instantiate, ρm, ScopedCallbacks.maskScoped_not_mem hns]
        rw [heq]
        exact ⟨hpi ▸ hvals_m (jas[i]'(by omega)) (by simp), .inl rfl⟩
  have hargVals : CallArguments.Values (argTms.map (instantiate 0 ρ)) := by
    intro v hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (harg_val_sc i hi).1
  have hargRefs : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a := by
    rw [← hactual]
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hrefsOf p (by simp [List.mem_of_mem_take hp])
  have hfnVal : isVal (instantiate 0 ρ f) = true := hfn_eq_m ▸ htf ▸ hvals_m jf (by simp)
  have hrVal : isVal (instantiate 0 ρ rtm) = true := hrtm_eq_m ▸ htr ▸ hvals_m jr (by simp)
  have hfnRef : RefsOk W (instantiate 0 ρ f) := htf ▸ hrefsOf jf (by simp)
  have hrRef : RefsOk W (instantiate 0 ρ rtm) := htr ▸ hrefsOf jr (by simp)
  have hrefsOf_m : ∀ p ∈ jf :: jr :: jas, RefsOk W (instantiate 0 ρm p.term) := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · rw [htf, ← hfn_eq_m]; exact hfnRef
    · rw [htr, ← hrtm_eq_m]; exact hrRef
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      by_cases hlt : i < argTms.length
      · have hpi : jas[i].term = argTms[i] := by
          have h1 := congrArg (fun l => l[i]?) hargs
          simp only [List.getElem?_map, List.getElem?_take, hlt, ↓reduceIte,
            List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_eq_getElem hlt, Option.some.injEq] at h1
          exact h1
        rw [hpi]
        have hrf_i : RefsOk W (instantiate 0 ρ argTms[i]) := hargRefs _ (List.mem_map.mpr ⟨argTms[i], List.getElem_mem hlt, rfl⟩)
        rcases (harg_val_sc i hlt).2 with heq | ⟨s, hvar, hs, _, _⟩
        · rw [← heq]; exact hrf_i
        · rw [hvar] at hrf_i ⊢
          simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, ρm, ScopedCallbacks.maskScoped,
            List.contains_iff_mem.mpr hs, ↓reduceIte] at hrf_i ⊢
          exact ScopedCallbacks.maskVal_refsOk hrf_i
      · have hm_drop : jas[i] ∈ jas.drop argTms.length := by
          rw [List.mem_iff_getElem]
          refine ⟨i - argTms.length, by simp only [List.length_drop]; omega, ?_⟩
          simp [Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
        rw [hundef _ hm_drop]; intro r hr; simp [instantiate, refs] at hr
  refine ⟨instantiate 0 ρ f, instantiate 0 ρ rtm, argTms.map (instantiate 0 ρ),
    jas.map Sequent.type, by simp [instantiate, instantiateArgs_eq_map],
    hfnVal, hrVal, hargVals, hfnRef, hrRef, hargRefs,
    fun jas' jf' jr' heq => by cases heq; rfl, ?_⟩
  intro m hm U hU huAdm huOk cbSigs hcbSigs I hanch hbound hcbOk
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmem_m : ∀ p ∈ jf :: jr :: jas, meaning G p.type (n' + 1) W (instantiate 0 ρm p.term) := fun p hp =>
    safe_value_mem (hvals_m p hp) ((htyped p hp).sound (n' + 1) W h ρm he hw hh (hrefsOf_m p hp))
  split at hL
  · rename_i L S_var hF
    have hf := ((represents_raw hF (n' + 1) W _) (hmem_m jf (by simp))).1
    have hp := hf.2 _ hL.1
    simp only [List.map_map, Function.comp_def] at hp
    have hres : eff.promise = none := hL.2.1
    simp only [CallEffects.PromiseWith, hpe] at hp
    have hArgs_m := ExpressionEffects.argument_values (ps := jas)
      (fun p hp => htyped p (by simp [hp])) (fun p hp => hvals_m p (by simp [hp])) he hw hh
      (fun p hp => hrefsOf_m p (by simp [hp]))
    have ha_n_m : ArgsShort (jas.map (fun p => meaning G p.type)) (n' + 1) W (argTms.map (instantiate 0 ρm)) := by
      rw [← hactual_m]
      apply ArgsShort_of_pad (pad := (jas.drop argTms.length).map (fun p => instantiate 0 ρm p.term))
      · intro v hv'
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
        simp [hundef p hp', instantiate]
      · simpa [← List.map_append, List.take_append_drop] using hArgs_m
    have ha_m_m : ArgsShort (jas.map (fun p => meaning G p.type)) m U (argTms.map (instantiate 0 ρm)) :=
      ArgsShort_transfer (fun T hTm => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hTm; exact meaning_adm G p.type)
        ha_n_m m (Nat.le_of_lt hm) U hU
    have hpoly_args : CallEffects.PolyArgsShort eff (jas.map (fun p => meaning G p.type)) m U (argTms.map (instantiate 0 ρ)) := by
      unfold CallEffects.PolyArgsShort
      rw [hpe]
      dsimp only
      split
      · refine ⟨by simp [hlen_args_le], fun i hi => ?_, fun A hA => ?_⟩
        · simp only [List.length_map] at hi
          have hi' : i < jas.length := Nat.lt_of_lt_of_le hi hlen_args_le
          rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, List.getElem_map]
          dsimp only
          have hpi : jas[i].term = argTms[i] := by
            have h1 := congrArg (fun l => l[i]?) hargs
            simp only [List.getElem?_map, List.getElem?_take, hi, ↓reduceIte,
              List.getElem?_eq_getElem hi', Option.map_some, List.getElem?_eq_getElem hi, Option.some.injEq] at h1
            exact h1
          have hmi_n : meaning G jas[i].type (n' + 1) W (instantiate 0 ρm argTms[i]) :=
            hpi ▸ hmem_m jas[i] (by simp)
          have hmi_m : meaning G jas[i].type m U (instantiate 0 ρm argTms[i]) :=
            (meaning_adm G jas[i].type).mono m _ U hU _
              ((meaning_adm G jas[i].type).down_le (n' + 1) m (Nat.le_of_lt hm) W _ hmi_n)
          rcases (harg_val_sc i hi).2 with heq | ⟨s, hvar, hs, hsc_s, hne⟩
          · rw [heq]
            split
            · exact .inl hmi_m
            · exact hmi_m
          · simp only [hne, ↓reduceIte]
            rw [hvar] at hmi_m ⊢
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, ρm,
              ScopedCallbacks.maskScoped, List.contains_iff_mem.mpr hs, ↓reduceIte] at hmi_m ⊢
            exact scopedArg_of_maskVal hmi_m hsc_s
        · simp only [List.length_map] at hA
          have hdrop := List.mem_map.mp (by simpa [List.map_drop] using hA : A ∈ (jas.drop argTms.length).map (fun p => meaning G p.type))
          obtain ⟨p, hp_drop, rfl⟩ := hdrop
          have hp_mem : p ∈ jas := List.mem_of_mem_drop hp_drop
          have hpu : instantiate 0 ρm p.term = .undef := by rw [hundef p hp_drop]; rfl
          have hmu_n : meaning G p.type (n' + 1) W .undef := hpu ▸ hmem_m p (by simp [hp_mem])
          exact (meaning_adm G p.type).mono m _ U hU _
            ((meaning_adm G p.type).down_le (n' + 1) m (Nat.le_of_lt hm) W _ hmu_n)
      · rename_i hno_ne
        have heq_list : argTms.map (instantiate 0 ρ) = argTms.map (instantiate 0 ρm) := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_map]
          rcases (harg_val_sc i (by simpa using hi)).2 with heq | ⟨_, _, _, _, hne⟩
          · exact heq
          · obtain ⟨cb, hcbm, hcbp⟩ := List.any_eq_true.mp hne
            simp only [Bool.and_eq_true] at hcbp
            have : pe.callbacks.any (·.nonEscaping) = true := List.any_eq_true.mpr ⟨cb, hcbm, hcbp.2⟩
            exact absurd this hno_ne
        rw [heq_list]; exact ha_m_m
    have hr_m : meaning G jr.type m U (instantiate 0 ρ rtm) := by
      rw [hrtm_eq_m]
      exact (meaning_adm G jr.type).mono m _ U hU _
        ((meaning_adm G jr.type).down_le (n' + 1) m (Nat.le_of_lt hm) W _ (htr ▸ hmem_m jr (by simp)))
    have hq' : eff.Requires (instantiate 0 ρ rtm) (argTms.map (instantiate 0 ρ)) h := by
      simpa [ExpressionEffects.receiverOf, ExpressionEffects.actualsOf, instantiate, instantiateArgs_eq_map] using hq
    have hfnRefU : RefsOk U (instantiate 0 ρm jf.term) := by
      rw [htf, ← hfn_eq_m]; exact RefsOk_mono hU (RefsOk_trunc _ hfnRef)
    have hrRefU : RefsOk U (instantiate 0 ρ rtm) := RefsOk_mono hU (RefsOk_trunc _ hrRef)
    have hargRefsU : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk U a :=
      fun a ha => RefsOk_mono hU (RefsOk_trunc _ (hargRefs a ha))
    have hfn_jf : instantiate 0 ρm jf.term = instantiate 0 ρ f := by rw [htf, hfn_eq_m]
    have hpp := hp cbSigs (fun c hc => by
      have hcs := hcbSigs c hc
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hcs
      cases hget : jas[c.param]? with
      | none =>
        simp [hget] at hcs
        obtain ⟨_, hmem0, _⟩ := hcs.2.2
        simp at hmem0
      | some a_1 =>
        simp only [hget, Option.map_some, Option.getD_some] at hcs
        simp only [List.getElem?_map, hget]
        exact ⟨a_1.type, rfl, hcs⟩)
      m hm U hU huAdm h huOk hfnRefU (instantiate 0 ρ rtm) hrVal hr_m hrRefU
      (argTms.map (instantiate 0 ρ)) hargVals hargRefsU hpoly_args hq'
      I hanch (hfn_jf.symm ▸ hbound) (hfn_jf.symm ▸ hcbOk)
    rw [CallEffects.Effect.result_none hres] at hpp
    simpa [hfn_jf, instantiate, instantiateArgs_eq_map] using hpp
  · exact (hL : False).elim

/-- Soundness of `PolyCalls.polyTree` (with optional outer `.sub`), allowing
`nonEscaping` callback arguments in `S` (masked in `he` and `hk`). -/
theorem polyTree_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {ε : HeapKnowledge.EntryState} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {pe : CallEffects.PolyEffect} {paramTys : List (Ty ι)}
    (hpt : PolyCalls.polyTree G images k codes sums d = true)
    (hsel : ExpressionEffects.selectedEffect d = some eff)
    (hpe : eff.poly = some pe)
    (hptys : PolyCalls.polyDerivParamTys d = some paramTys)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {S : List Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G (ProgramCertificates.claim d).context (ScopedCallbacks.maskScoped S ρ) n W)
    (hk : HeapKnowledge.Holds k ε (ScopedCallbacks.maskScoped S ρ) h)
    (hS : ∀ x ∈ S, isVal (ρ x) = true ∧ Scoped 0 (ρ x))
    (hfn_ns : ScopedCallbacks.tmMentionsAny S 0 (match (ProgramCertificates.claim d).term with | .invoke fn _ _ => fn | _ => .undef) = false)
    (hrecv_ns : ScopedCallbacks.tmMentionsAny S 0 (ExpressionEffects.receiverOf (ProgramCertificates.claim d).term) = false)
    (hargs_sc : ∀ i a, (ExpressionEffects.actualsOf (ProgramCertificates.claim d).term)[i]? = some a →
      ScopedCallbacks.tmMentionsAny S 0 a = false ∨
      ∃ s, a = .var s ∧ pe.callbacks.any (fun cb => cb.param == i && cb.nonEscaping) = true)
    (hpre_sc : eff.pre.all (fun F =>
      (F.slots ++ F.entrySlots).all fun pos =>
        pos == 0 || match (ExpressionEffects.actualsOf (ProgramCertificates.claim d).term)[pos - 1]? with
          | some t => !ScopedCallbacks.tmMentionsAny S 0 t
          | none => true) = true)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ (ProgramCertificates.claim d).term)) :
    ∃ (fn r : Val) (args : List Val),
      instantiate 0 ρ (ProgramCertificates.claim d).term = .invoke fn r args ∧
      isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
      RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
      (∀ (I : Nat → Val → List Val → Heap → Heap → Prop)
        (cbSigs : Nat → Fam × ArgFam × Fam),
        (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param [])
          (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2) →
        (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
        (∀ idx B, pe.bounds[idx]? = some B →
          ∀ r_cb args_cb h₁ h₂,
            CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁
              (pe.noLeakOf fn) →
            B.Same (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁ →
            I idx r_cb args_cb h₁ h₂ → B.Holds (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h₁ h₂) →
        (∀ c ∈ pe.callbacks,
          let cb := args.getD c.param .undef
          cb ≠ .undef → cb ≠ .nul →
          ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
            WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
              CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁
                (pe.noLeakOf fn) →
              (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁) →
              ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
              ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                (cbSigs c.param).2.1 m V args_cb →
                c.PreHolds args r_cb args_cb h₁ →
                ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                  SafePostExcV (excOf G) (cbSigs c.param).2.2
                    (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                    (fun _ _ _ _ => True) m V h₁ res_cb) →
        SafePostExcV (excOf G) (meaning G (ProgramCertificates.claim d).type)
          (fun k' V' h' u =>
            (0 < n - 1 → 0 < k' → WorldAdm V' → HeapOk k' V' h' →
              eff.callPost (CallEffects.WorldPreds.ofWorld W) r args h h' u) ∧
            CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h'
              (pe.noLeakOf fn))
          (fun _ _ _ _ => True) n W h (instantiate 0 ρ (ProgramCertificates.claim d).term)) := by
  have hApp : ∀ (p : ProgramCertificates.Evidence ι),
      PolyCalls.polyApp G images k codes sums p = true →
      ExpressionEffects.selectedEffect p = some eff →
      PolyCalls.polyDerivParamTys p = some paramTys →
      EnvOk G (ProgramCertificates.claim p).context (ScopedCallbacks.maskScoped S ρ) n W →
      ScopedCallbacks.tmMentionsAny S 0 (match (ProgramCertificates.claim p).term with | .invoke fn _ _ => fn | _ => .undef) = false →
      ScopedCallbacks.tmMentionsAny S 0 (ExpressionEffects.receiverOf (ProgramCertificates.claim p).term) = false →
      (∀ i a, (ExpressionEffects.actualsOf (ProgramCertificates.claim p).term)[i]? = some a →
        ScopedCallbacks.tmMentionsAny S 0 a = false ∨
        ∃ s, a = .var s ∧ pe.callbacks.any (fun cb => cb.param == i && cb.nonEscaping) = true) →
      eff.pre.all (fun F =>
        (F.slots ++ F.entrySlots).all fun pos =>
          pos == 0 || match (ExpressionEffects.actualsOf (ProgramCertificates.claim p).term)[pos - 1]? with
            | some t => !ScopedCallbacks.tmMentionsAny S 0 t
            | none => true) = true →
      RefsOk W (instantiate 0 ρ (ProgramCertificates.claim p).term) →
      ∃ (fn r : Val) (args : List Val),
        instantiate 0 ρ (ProgramCertificates.claim p).term = .invoke fn r args ∧
        isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
        RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
        (∀ (I : Nat → Val → List Val → Heap → Heap → Prop)
          (cbSigs : Nat → Fam × ArgFam × Fam),
          (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param [])
            (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2) →
          (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
          (∀ idx B, pe.bounds[idx]? = some B →
            ∀ r_cb args_cb h₁ h₂,
              CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁
                (pe.noLeakOf fn) →
              B.Same (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁ →
              I idx r_cb args_cb h₁ h₂ → B.Holds (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h₁ h₂) →
          (∀ c ∈ pe.callbacks,
            let cb := args.getD c.param .undef
            cb ≠ .undef → cb ≠ .nul →
            ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
              WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
                CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁
                  (pe.noLeakOf fn) →
                (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h₁) →
                ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
                ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                  (cbSigs c.param).2.1 m V args_cb →
                  c.PreHolds args r_cb args_cb h₁ →
                  ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                    SafePostExcV (excOf G) (cbSigs c.param).2.2
                      (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                      (fun _ _ _ _ => True) m V h₁ res_cb) →
          SafePostExcV (excOf G) (meaning G (ProgramCertificates.claim p).type)
            (fun k' V' h' u =>
              (0 < n - 1 → 0 < k' → WorldAdm V' → HeapOk k' V' h' →
                eff.callPost (CallEffects.WorldPreds.ofWorld W) r args h h' u) ∧
              CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (callEnv r args) h h'
                (pe.noLeakOf fn))
            (fun _ _ _ _ => True) n W h (instantiate 0 ρ (ProgramCertificates.claim p).term)) := by
    intro p hpa hselp hptp hep hfn_p hrecv_p hargs_p hpre_p hrefp
    obtain ⟨jp, rp, psp⟩ := p
    cases rp with
    | app eff' =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hselp
      subst hselp
      simp only [PolyCalls.polyApp, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hpa
      obtain ⟨⟨⟨⟨_, hvals_b⟩, hl⟩, ht_b⟩, hreq_b⟩ := hpa
      have hht : ∀ q ∈ psp.map ProgramCertificates.claim, HasTyUsing G images q.context q.term q.type := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have hx' := List.all_eq_true.mp ht_b ⟨x, hx⟩ (List.mem_attach _ _)
        exact ProgramCertificates.checkTreeUsing_sound x hx' hcodes hsums
      have hhv : ∀ q ∈ psp.map ProgramCertificates.claim,
          ExpressionEffects.valueTerm q.term = true ∧ checkScope q.context.length q.term = true := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have hx' := List.all_eq_true.mp hvals_b x hx
        exact Bool.and_eq_true _ _ |>.mp hx'
      have hq : eff'.Requires (ExpressionEffects.receiverOf (instantiate 0 ρ jp.term))
          (ExpressionEffects.actualsOf (instantiate 0 ρ jp.term)) h := by
        rcases hreq_b with ⟨⟨hreq_n, hpre_e⟩, hpc_e⟩ | hph
        · exact CallEffects.Effect.requires_none (Option.isNone_iff_eq_none.mp hreq_n)
            (List.isEmpty_iff.mp hpre_e) (List.isEmpty_iff.mp hpc_e) _ _ h
        · have hqm := PromiseCalls.preconditionHolds_sound hph (HeapKnowledge.unguardedByTypes_holds hep hk)
            (ρ := ScopedCallbacks.maskScoped S ρ)
          rcases jp with ⟨Γp, tmp, Ap⟩
          cases hjt : tmp with
          | invoke fn' recv' args' =>
            simp only [hjt, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf] at hrecv_p hpre_p
            have hrec_eq : instantiate 0 (ScopedCallbacks.maskScoped S ρ) recv' = instantiate 0 ρ recv' :=
              instantiate_maskScoped_of_not_mentions hrecv_p
            simp only [hjt, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf, instantiate,
              instantiateArgs_eq_map, CallEffects.Effect.Requires] at hqm ⊢
            refine ⟨fun R hR => hrec_eq ▸ hqm.1 R hR, fun F hF => ?_, fun pos hpos => ?_⟩
            · have hFp := List.all_eq_true.mp hpre_p F hF
              refine indexFact_holdsAt_congr_env (fun pos hpos => ?_) (hqm.2.1 F hF)
              have h1 := List.all_eq_true.mp hFp pos hpos
              cases pos with
              | zero => simp [CallEffects.callEnv, hrec_eq]
              | succ idx =>
                have h1' : (match args'[idx]? with | some t => !ScopedCallbacks.tmMentionsAny S 0 t | none => true) = true := by
                  simpa [ProgramCertificates.claim, show (idx + 1 == 0) = false from rfl] using h1
                simp only [CallEffects.callEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                  List.getD_eq_getElem?_getD, List.getElem?_map]
                cases hget : args'[idx]? with
                | none => rfl
                | some a =>
                  rw [hget] at h1'
                  simp only [Bool.not_eq_true'] at h1'
                  simp only [Option.map_some, Option.getD_some]
                  exact instantiate_maskScoped_of_not_mentions h1'
            · simp only [PromiseCalls.preconditionHolds, Bool.and_eq_true, Bool.or_eq_true] at hph
              rcases hph.2 with hpc | hpc
              · simp [List.isEmpty_iff.mp hpc] at hpos
              · cases hcs : PromiseCalls.callSlots tmp with
                | none => rw [hcs] at hpc; simp at hpc
                | some cs =>
                  rw [hcs] at hpc
                  have h0 := (List.all_eq_true.mp hpc) pos hpos
                  cases h0s : cs.2[pos]? <;> simp [h0s] at h0
          | _ =>
            rw [hjt] at hl; exact (hl : False).elim
      obtain ⟨fn, r, args, paramTys0, hinv, hfnV, hrV, haV, hfnR, hrR, haR, hpt_eq, hbuild⟩ :=
        polyApp_local_sound hpe hl hht hhv hep hS hfn_p hrecv_p hargs_p hw hh hq hrefp
      cases psp with
      | nil => simp [PolyCalls.polyDerivParamTys] at hptp
      | cons jf rest =>
        cases rest with
        | nil => simp [PolyCalls.polyDerivParamTys] at hptp
        | cons jr jas =>
          simp only [PolyCalls.polyDerivParamTys, Option.some.injEq] at hptp
          have hpeq := hpt_eq (jas.map claim) (claim jf) (claim jr) rfl
          have hsame : paramTys0 = paramTys := by
            rw [hpeq, ← hptp, List.map_map]; rfl
          subst hsame
          refine ⟨fn, r, args, hinv, hfnV, hrV, haV, hfnR, hrR, haR,
            fun I cbSigs hcbSigs hanch hbound hcbOk => ?_⟩
          cases n with
          | zero => exact hrefp
          | succ n' =>
            simp only [claim]
            rw [hinv]
            refine ⟨hinv ▸ hrefp, .inr ?_⟩
            let U := trunc n' (Nat.le_succ n') W
            have hUadm : WorldAdm U := WorldAdm_trunc _ hw
            have hUok : HeapOk n' U h := HeapOk_trunc n' W h hh
            have hUconf : CallEffects.WorldPreds.ofWorld U = CallEffects.WorldPreds.ofWorld W := worldPreds_trunc _ W
            obtain ⟨res, hinv_res, hsafe⟩ :=
              hbuild n' (Nat.lt_succ_self n') U (WExt_refl _) hUadm hUok cbSigs hcbSigs I hanch
                (fun idx B hB r_cb args_cb h₁ h₂ hint hsm hI => by
                  rw [hUconf] at hint hsm ⊢; exact hbound idx B hB r_cb args_cb h₁ h₂ hint hsm hI)
                (fun c hc hne1 hne2 m' hm' V hV hVadm h₁ h₁ok hcbR hint hsm r_cb hrv hrS hrR args_cb haV' haR' haS hpre_c => by
                  rw [hUconf] at hint hsm
                  exact hcbOk c hc hne1 hne2 m' (Nat.lt_trans hm' (Nat.lt_succ_self n')) V
                    (wext_compose (Nat.le_succ n') (Nat.le_of_lt hm') (WExt_refl _) hV)
                    hVadm h₁ h₁ok hcbR hint hsm r_cb hrv hrS hrR args_cb haV' haR' haS hpre_c)
            refine ⟨U, h, res, WExt_refl _, hUadm, hinv_res.step h, hUok, ?_⟩
            exact SafePostExcV.weaken
              (fun k' V' h' u hq => ⟨fun hn' hk' hV' hh' =>
                ⟨[], by simp, .inl rfl,
                  ⟨n', U, h, by simpa using hn', hUadm, hUok⟩, ⟨k', V', h', hk', hV', hh'⟩,
                  rfl, rfl, (fun _ _ => ⟨by simp [U, CallEffects.WorldPreds.ofWorld, isConfined, roleAt_trunc], by simp [U, CallEffects.WorldPreds.ofWorld, isFieldLoc, roleAt_trunc]⟩),
                  by simpa using hq.1 (by simpa using hn') hUadm hUok hk' hV' hh'⟩,
                by rw [← hUconf]; exact hq.2⟩)
              (fun _ _ _ _ _ => trivial) hsafe
    | _ => simp [PolyCalls.polyApp] at hpa
  cases d with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons p rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.polyTree, Bool.and_eq_true, decide_eq_true_eq] at hpt
          simp only [ExpressionEffects.selectedEffect] at hsel
          simp only [PolyCalls.polyDerivParamTys] at hptys
          obtain ⟨hsub_loc, hpa⟩ := hpt
          obtain ⟨hΓeq, hteq, hsub_ty⟩ := hsub_loc
          obtain ⟨fn, r, args, hinv, hfnV, hrV, haV, hfnR, hrR, haR, hrun⟩ :=
            hApp p hpa hsel hptys (hΓeq ▸ he) (hteq ▸ hfn_ns) (hteq ▸ hrecv_ns) (hteq ▸ hargs_sc) (hteq ▸ hpre_sc) (hteq ▸ href)
          refine ⟨fn, r, args, hteq ▸ hinv, hfnV, hrV, haV, hfnR, hrR, haR,
            fun I cbSigs hcbSigs hanch hbound hcbOk => ?_⟩
          simp only [claim]
          exact hteq.symm ▸ SafePostExcV.mono_result
            (fun k' V' v hv => PositiveCertificates.acceptedUsing hsub_ty k' V' v hv)
            (hrun I cbSigs hcbSigs hanch hbound hcbOk)
        | cons _ _ => exact hApp _ hpt hsel hptys he hfn_ns hrecv_ns hargs_sc hpre_sc href
      | nil => exact hApp _ hpt hsel hptys he hfn_ns hrecv_ns hargs_sc hpre_sc href
    | _ => exact hApp _ hpt hsel hptys he hfn_ns hrecv_ns hargs_sc hpre_sc href

/-- Every accepted `polyTree` has `selectedEffect = some eff` with `eff.poly.isSome = true`. -/
private theorem polyTree_selectedEffect_isPoly {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {p : ProgramCertificates.Evidence ι}
    (hpt : PolyCalls.polyTree G images k codes sums p = true) :
    ∃ eff, ExpressionEffects.selectedEffect p = some eff ∧ eff.poly.isSome = true := by
  have hApp : ∀ q, PolyCalls.polyApp G images k codes sums q = true →
      ∃ eff, ExpressionEffects.selectedEffect q = some eff ∧ eff.poly.isSome = true := by
    intro q hpa
    obtain ⟨jq, rq, psq⟩ := q
    cases rq with
    | app eff =>
      simp only [PolyCalls.polyApp, Bool.and_eq_true] at hpa
      exact ⟨eff, rfl, hpa.1.1.1.1⟩
    | _ => simp [PolyCalls.polyApp] at hpa
  cases p with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons q rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.polyTree, Bool.and_eq_true] at hpt
          simpa [ExpressionEffects.selectedEffect] using hApp q hpt.2
        | cons _ _ => exact hApp _ hpt
      | nil => exact hApp _ hpt
    | _ => exact hApp _ hpt

/-- From a checked `checkTreeUsing || requiresTree` derivation `d` of `.invoke (.var fnSlot) recv argTms`
matching `cbDerivSig d = some (rcTy, argTys)` (with value/scope checks on `recv` and `argTms`),
extract non-nullishness of `ρ fnSlot`, receiver typing, and argument typing. -/
theorem cbDerivSig_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {d : ProgramCertificates.Evidence ι}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm} {rcTy resTy : Ty ι} {argTys : List (Ty ι)}
    (hterm : (ProgramCertificates.claim d).term = .invoke (.var fnSlot) recv argTms)
    (hscope : ProgramCertificates.checkScope (ProgramCertificates.claim d).context.length
      (.invoke (.var fnSlot) recv argTms) = true)
    (hrecvV : ExpressionEffects.valueTerm recv = true)
    (hargsV : argTms.all ExpressionEffects.valueTerm = true)
    (htree : ProgramCertificates.checkTreeUsing G images d codes sums = true ∨
      PromiseCalls.requiresTree G images k codes sums d = true)
    (hsig : PolyCalls.cbDerivSig d = some (rcTy, argTys, resTy))
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G (ProgramCertificates.claim d).context ρ (n + 1) W)
    (hw : WorldAdm W) (hh : HeapOk (n + 1) W h)
    (href : RefsOk W (instantiate 0 ρ (ProgramCertificates.claim d).term)) :
    ρ fnSlot ≠ .undef ∧ ρ fnSlot ≠ .nul ∧
    isVal (ρ fnSlot) = true ∧ RefsOk W (ρ fnSlot) ∧
    isVal (instantiate 0 ρ recv) = true ∧
    meaning G rcTy (n + 1) W (instantiate 0 ρ recv) ∧
    RefsOk W (instantiate 0 ρ recv) ∧
    CallArguments.Values (argTms.map (instantiate 0 ρ)) ∧
    (∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a) ∧
    ArgsShort (argTys.map (meaning G)) (n + 1) W (argTms.map (instantiate 0 ρ)) ∧
    (∀ k' V' u, meaning G resTy k' V' u → meaning G (ProgramCertificates.claim d).type k' V' u) := by
  match d with
  | .node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons p rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.cbDerivSig] at hsig
          have ⟨hsub_loc, htree_p⟩ :
              ProgramCertificates.LocalUsing G images j (.sub c) [claim p] codes (sums := sums) ∧
              (ProgramCertificates.checkTreeUsing G images p codes sums = true ∨
               PromiseCalls.requiresTree G images k codes sums p = true) := by
            rcases htree with ht | hr
            · simp only [ProgramCertificates.checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true] at ht
              exact ⟨ht.1, .inl (ht.2 ⟨p, by simp⟩ (List.mem_attach _ _))⟩
            · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at hr
              refine ⟨hr.1, .inr ?_⟩
              cases p with
              | node jp rp psp =>
                cases rp with
                | sub _ => simp [PromiseCalls.requiresApp] at hr
                | _ => exact hr.2
          obtain ⟨hΓeq, hteq, hsub_c⟩ := hsub_loc
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hres_p⟩ :=
            cbDerivSig_sound (d := p) (hteq.trans hterm) (by rw [hΓeq]; exact hscope) hrecvV hargsV htree_p hsig
              hcodes hsums (by rw [hΓeq]; exact he) hw hh (by rw [hteq]; exact href)
          refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun k' V' u hu => ?_⟩
          exact PositiveCertificates.checkUsing_sound hsub_c G.env k' V' (.inl u) (hres_p k' V' u hu)
        | cons _ _ => simp [PolyCalls.cbDerivSig] at hsig
      | nil => simp [PolyCalls.cbDerivSig] at hsig
    | app eff =>
      cases ps with
      | nil => simp [PolyCalls.cbDerivSig] at hsig
      | cons jf rest =>
        cases rest with
        | nil => simp [PolyCalls.cbDerivSig] at hsig
        | cons jr jas =>
          simp only [PolyCalls.cbDerivSig, Option.some.injEq, Prod.mk.injEq] at hsig
          obtain ⟨rfl, rfl, rfl⟩ := hsig
          have ⟨hl, hch⟩ :
              ProgramCertificates.LocalUsing G images j (.app eff) ((jf :: jr :: jas).map claim) codes
                (sums := sums) (allowRequires := true) ∧
              (∀ x ∈ jf :: jr :: jas, checkTreeUsing G images x codes sums = true) := by
            rcases htree with ht | hr
            · simp only [ProgramCertificates.checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at ht
              obtain ⟨hl0, hch0⟩ := ht
              have hl1 : LocalUsing G images j (.app eff) ((jf :: jr :: jas).map claim) codes
                  (sums := sums) (allowRequires := true) := by
                rcases j with ⟨Γ, tm, A⟩
                cases tm <;> try exact (hl0 : False).elim
                obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hl0
                refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
                split at a8
                · exact ⟨a8.1, a8.2.1, a8.2.2.1, .inl rfl⟩
                · exact (a8 : False).elim
              exact ⟨hl1, fun x hx => List.all_eq_true.mp hch0 ⟨x, hx⟩ (List.mem_attach _ _)⟩
            · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true,
                decide_eq_true_eq] at hr
              exact ⟨hr.1.1.2, fun x hx => List.all_eq_true.mp hr.1.2 ⟨x, hx⟩ (List.mem_attach _ _)⟩
          rcases j with ⟨Γ, tm, A⟩
          simp only [claim] at hterm hscope he href
          subst hterm
          obtain ⟨hΓf, htf, hΓr, htr, hargs, hundef, hcontexts, hL⟩ := hl
          simp only [checkScope, Bool.and_eq_true] at hscope
          obtain ⟨⟨hfn_sc, hrecv_sc⟩, hargs_sc⟩ := hscope
          have hctx : ∀ p ∈ (jf :: jr :: jas).map claim, p.context = Γ := by
            intro p hp
            simp only [List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact hΓf
            · exact hΓr
            · exact hcontexts p hp
          have htyped : ∀ p ∈ (jf :: jr :: jas).map claim, HasTyUsing G images Γ p.term p.type := by
            intro p hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            have htx := checkTreeUsing_sound x (hch x hx) hcodes hsums
            simpa only [hctx _ hp] using htx
          have hvals : ∀ p ∈ (jf :: jr :: jas).map claim, isVal (instantiate 0 ρ p.term) = true := by
            intro p hp
            simp only [List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · rw [htf]
              exact ExpressionEffects.valueTerm_instantiate (by simp [ExpressionEffects.valueTerm]) hfn_sc he
            · rw [htr]
              exact ExpressionEffects.valueTerm_instantiate hrecvV hrecv_sc he
            · obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hp
              by_cases hlt : idx < argTms.length
              · have hm_take : p ∈ (jas.map claim).take argTms.length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨idx, by simp only [List.length_take]; omega, ?_⟩
                  simpa using hget
                have hm_arg : p.term ∈ argTms := by
                  rw [← hargs]; exact List.mem_map_of_mem hm_take
                have hsc_arg : checkScope Γ.length p.term = true := by
                  have := List.all_eq_true.mp (by simpa [checkScope] using hargs_sc) p.term hm_arg
                  exact this
                exact ExpressionEffects.valueTerm_instantiate (List.all_eq_true.mp hargsV p.term hm_arg) hsc_arg he
              · have hm_drop : p ∈ (jas.map claim).drop argTms.length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨idx - argTms.length, by simp only [List.length_drop]; omega, ?_⟩
                  simp only [List.getElem_drop, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
                  exact hget
                rw [hundef p hm_drop]; rfl
          have hrefsOf := ExpressionEffects.invoke_refs htf htr hargs hundef href
          have hmem : ∀ p ∈ (jf :: jr :: jas).map claim, meaning G p.type (n + 1) W (instantiate 0 ρ p.term) :=
            fun p hp => safe_value_mem (hvals p hp) ((htyped p hp).sound (n + 1) W h ρ he hw hh (hrefsOf p hp))
          have hfn_ne : ρ fnSlot ≠ .undef ∧ ρ fnSlot ≠ .nul := by
            split at hL
            · rename_i L S hF
              have hmf := hmem (claim jf) (by simp)
              rw [htf] at hmf
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hmf
              have hcallable := ((represents_raw hF (n + 1) W _) hmf).1.1
              obtain ⟨_, _, _, hobj, _⟩ := hcallable
              constructor <;> intro heq <;> rw [heq] at hobj <;> cases hobj
            · exact (hL : False).elim
          have hfn_val : isVal (ρ fnSlot) = true := by
            have := hvals (claim jf) (by simp); rw [htf] at this
            simpa [instantiate] using this
          have hfn_ref : RefsOk W (ρ fnSlot) := by
            have := hrefsOf (claim jf) (by simp); rw [htf] at this
            simpa [instantiate] using this
          have hactual : ((jas.map claim).take argTms.length).map (fun p => instantiate 0 ρ p.term) =
              argTms.map (instantiate 0 ρ) := by
            simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρ)) hargs
          have hArgs := ExpressionEffects.argument_values (ps := jas.map claim)
            (fun p hp => htyped p (by simp [hp])) (fun p hp => hvals p (by simp [hp])) he hw hh
            (fun p hp => hrefsOf p (by simp [hp]))
          have ha_n : ArgsShort ((jas.map claim).map (fun p => meaning G p.type)) (n + 1) W (argTms.map (instantiate 0 ρ)) := by
            rw [← hactual]
            apply ArgsShort_of_pad (pad := ((jas.map claim).drop argTms.length).map (fun p => instantiate 0 ρ p.term))
            · intro v hv'
              obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
              simp [hundef p hp', instantiate]
            · simpa [← List.map_append, List.take_append_drop] using hArgs
          have hargVals : CallArguments.Values (argTms.map (instantiate 0 ρ)) := by
            rw [← hactual]
            intro v hv'
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
            exact hvals p (by simp [List.mem_of_mem_take hp'])
          have hargRefs : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a := by
            rw [← hactual]
            intro a ha
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ha
            exact hrefsOf p (by simp [List.mem_of_mem_take hp'])
          refine ⟨hfn_ne.1, hfn_ne.2, hfn_val, hfn_ref, htr ▸ hvals (claim jr) (by simp),
            htr ▸ hmem (claim jr) (by simp), htr ▸ hrefsOf (claim jr) (by simp),
            hargVals, hargRefs, ?_, fun _ _ _ hu => hu⟩
          simpa [List.map_map, Function.comp_def] using ha_n
    | _ => simp [PolyCalls.cbDerivSig] at hsig
termination_by sizeOf d

end PolyDerivSound

/-! ## Section 3: Splitting `StepChecked ... true` into ordinary vs poly steps -/

section StepPolySplit
variable {ι : Type} [DecidableEq ι] [Hashable ι]

/-- Split `StepChecked ... allowPoly := true` into:
- `.inl`: an ordinary `StepChecked ... false` step (`stepChecked_parts` applies directly),
- `.inr (.inl ...)`: a polymorphic call step (`st.stepDeriv = some p`, `polyTree = true`), or
- `.inr (.inr ...)`: a scoped closure allocation step (`isScopedMake = true`).
Notice `hS`, `he` are on `ρ_m` (the masked environment), while the polymorphic
builder runs on ANY real environment `ρ_real` agreeing on var/read result names
(or directly on `ρ_m` when `node.expression` is an `.invoke`). -/
theorem stepChecked_poly_split {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {pc : PassChecker G images} {node : Node} {c : PointClaim ι}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {answers : Answered G}
    {st : Stepped ι} {ans : Answered G} {ε : HeapKnowledge.EntryState} {ownedArr : List Nat}
    (h : StepChecked G images pc codes c node entry ms fresh answers ans st true ownedArr)
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ρm : Env} {m : Nat} {s : IndexedHeap}
    (hS : StateHolds G entry I start ε ρm m s) (w : StoreWF entry.store) (hnb : NamesBelow entry I start fresh)
    (_hwidth : entry.names.length ≤ c.context.length)
    (he : EnvOk G c.context ρm s.n s.W)
    (hsum : SummariesSound G images answers.summaries.toList) :
    StepChecked G images pc codes c node entry ms fresh answers ans st false ownedArr ∨
    (SummariesSound G images ans.summaries.toList ∧
      HeapKnowledge.Holds st.stepK ε ρm s.h ∧
      (∃ p eff, st.stepDeriv = some p ∧ ExpressionEffects.selectedEffect p = some eff ∧ eff.poly.isSome = true ∧
        st.stepOut = PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p ∧
        (∀ (s' : IndexedHeap) (v : Val),
          Admissible s s' → isVal v = true →
          (∀ i, node.expression = .var i → False) →
          (∀ f j, node.expression = .readAt f (.var j) → False) →
          HeapKnowledge.Holds (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) ε (push v ρm) s'.h →
          StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s' ∧
          StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') ∧
        (∀ (s' : IndexedHeap), Admissible s s' →
          StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') ∧
        (∀ (v : Val) (h' : Heap),
          HeapKnowledge.IndexHolds ε (PromiseCalls.ensuresAtoms eff node.expression) (push v ρm) h' →
          HeapKnowledge.Holds (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) ε (push v ρm) h'))) ∨
    (SummariesSound G images ans.summaries.toList ∧
      HeapKnowledge.Holds st.stepK ε ρm s.h ∧
      PolyCalls.isScopedMake G c node = true ∧
      st.store = entry.store ∧ st.stepOut = {} ∧ st.stepDeriv = none ∧ st.stepEffect = none ∧
      st.result = fresh ∧
      (∀ (s' : IndexedHeap) (v : Val),
        Admissible s s' → s.h.IsPrefix s'.h →
        StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s') ∧
      (∀ (s' : IndexedHeap), Admissible s s' →
        StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s')) := by
  have hS' := hS
  obtain ⟨η, hn, hst, hI, hF, hstart⟩ := hS'
  have hk := stateHolds_stepKnowledge hS he c.context.length ms (wholeOf G c.context entry.store node.expression)
  have hpolyCase : ∀ {img' : InstanceImageCheck G} (p : ProgramCertificates.Evidence ι) (hs1 : SummariesSound G images ans.summaries.toList)
      (hpt : PolyCalls.polyTree G img' (kOf G c entry ms true) codes ans.summaries.toList p = true)
      (hres : st.result = (resultOf node.expression entry.names entry.store fresh).1)
      (hder : st.stepDeriv = some p)
      (hstore : st.store = applyDelta (entry.store.dropHeap (handedSet (materialize entry c.context.length ms true).2.1).contains)
          (materialize entry c.context.length ms true).2.1 (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) true
          (passBack (materialize entry c.context.length ms true).2.2 entry.names st.result))
      (hK : st.stepK = (if ctxOfStep G c entry ms node.expression == c.context then kOf G c entry ms true
          else PromiseCalls.withInts (kOf G c entry ms true) (kOf G c entry ms (wholeOf G c.context entry.store node.expression))))
      (hO : st.stepOut = PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p),
      SummariesSound G images ans.summaries.toList ∧
        HeapKnowledge.Holds st.stepK ε ρm s.h ∧
        (∃ p eff, st.stepDeriv = some p ∧ ExpressionEffects.selectedEffect p = some eff ∧ eff.poly.isSome = true ∧
          st.stepOut = PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p ∧
          (∀ (s' : IndexedHeap) (v : Val),
            Admissible s s' → isVal v = true →
            (∀ i, node.expression = .var i → False) →
            (∀ f j, node.expression = .readAt f (.var j) → False) →
            HeapKnowledge.Holds (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) ε (push v ρm) s'.h →
            StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s' ∧
            StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') ∧
          (∀ (s' : IndexedHeap), Admissible s s' →
            StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') ∧
          (∀ (v : Val) (h' : Heap),
            HeapKnowledge.IndexHolds ε (PromiseCalls.ensuresAtoms eff node.expression) (push v ρm) h' →
            HeapKnowledge.Holds (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) ε (push v ρm) h')) := by
    intro img' p hs1 hpt hres hder hstore hK hO
    obtain ⟨eff, hsel, hpoly⟩ := polyTree_selectedEffect_isPoly hpt
    have hkStep : HeapKnowledge.Holds st.stepK ε ρm s.h := by
      rw [hK]; split; exact hk.2; exact PromiseCalls.holds_withInts hk.2 hk.1
    refine ⟨hs1, hkStep, p, eff, hder, hsel, hpoly, hO, fun s' v ha _ hnotVar hnotRead hout => ?_,
      fun s' ha => stateHolds_throw hS w ha, fun v h' hens => ?_⟩
    · have hkv : NamesBelow entry I start st.result ∨ η st.result = v := by
        rcases resultOf_cases node.expression entry.names entry.store fresh with
          ⟨i, hi, _, -⟩ | ⟨f, j, _, hi, _, _, -⟩ | ⟨hr1, -⟩
        · exact False.elim (hnotVar i hi)
        · exact False.elim (hnotRead f j hi)
        · left; rw [hres, hr1]; exact hnb
      rw [hstore]
      exact ⟨stateHolds_pushed hn hI hF hstart ha hkv (writing_spine w hn hkv hst hout), stateHolds_throw hS w ha⟩
    · have hord := HeapExpressionRules.ordinaryOutput_holds hk.2 v h'
      unfold PolyCalls.polyStepOutput
      simp only [hsel]
      split
      · exact hord
      · apply HeapKnowledge.dischargeGuards_holds
        refine ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, fun a ha hc => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact hord.2.2.2.2.2 a ha hc
        · exact hens a ha hc
  have hmkCase : ∀ (hs1 : SummariesSound G images ans.summaries.toList)
      (hmk : PolyCalls.isScopedMake G c node = true)
      (hres : st.result = (resultOf node.expression entry.names entry.store fresh).1)
      (hstore : st.store = entry.store)
      (hK : st.stepK = kOf G c entry ms (wholeOf G c.context entry.store node.expression))
      (hO : st.stepOut = {}) (hder : st.stepDeriv = none) (heff : st.stepEffect = none),
      SummariesSound G images ans.summaries.toList ∧
        HeapKnowledge.Holds st.stepK ε ρm s.h ∧
        PolyCalls.isScopedMake G c node = true ∧
        st.store = entry.store ∧ st.stepOut = {} ∧ st.stepDeriv = none ∧ st.stepEffect = none ∧
        st.result = fresh ∧
        (∀ (s' : IndexedHeap) (v : Val),
          Admissible s s' → s.h.IsPrefix s'.h →
          StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s') ∧
        (∀ (s' : IndexedHeap), Admissible s s' →
          StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') := by
    intro hs1 hmk hres hstore hK hO hder heff
    have hrf : st.result = fresh := by
      rw [hres]
      unfold PolyCalls.isScopedMake at hmk
      cases hex : node.expression with
      | makeAt _ _ _ => simp [resultOf, SinglePass.resultName]
      | _ => rw [hex] at hmk; cases hmk
    refine ⟨hs1, hK ▸ hk.1, hmk, hstore, hO, hder, heff, hrf, fun s' v ha hpref => ?_,
      fun s' ha => stateHolds_throw hS w ha⟩
    rw [hstore, hrf]
    have hkv : NamesBelow entry I start fresh ∨ η fresh = v := .inl hnb
    obtain ⟨vs, hpre⟩ := hpref
    obtain ⟨_, g2, _⟩ := set_agree hkv
    exact stateHolds_pushed hn hI hF hstart ha hkv (fun a ha' =>
      (atomHolds_congr fun x hx => (g2 a ha' x hx).symm).mp (hpre ▸ atomHolds_extend vs (hst a ha')))
  rcases h with hcopy | ⟨hc, effect, a0, hacc, hss⟩
  · exact .inl (.inl hcopy)
  · rcases hacc with hacc1 | ⟨images', cbPosts, hext, hacc2⟩
    · rcases hacc1 with hord | ⟨_, ⟨p, _, _, hpt, hres, _, _, _, hder, hstore, hK, hO⟩ |
          ⟨hmk, hres, _, _, hstore, hK, hO, hder, heff⟩⟩ | hclean
      · exact .inl (.inr ⟨hc, effect, a0, .inl (.inl hord), hss⟩)
      · exact .inr (.inl (hpolyCase p (hss hsum).2 hpt hres hder hstore hK hO))
      · exact .inr (.inr (hmkCase (hss hsum).2 hmk hres hstore hK hO hder heff))
      · exact .inl (.inr ⟨hc, effect, a0, .inl (.inr (.inr hclean)), hss⟩)
    · rcases hacc2 with hord | ⟨_, ⟨p, _, _, hpt, hres, _, _, _, hder, hstore, hK, hO⟩ |
          ⟨hmk, hres, _, _, hstore, hK, hO, hder, heff⟩⟩ | hclean
      · exact .inl (.inr ⟨hc, effect, a0, .inr ⟨images', cbPosts, hext, .inl hord⟩, hss⟩)
      · exact .inr (.inl (hpolyCase p (hss hsum).2 hpt hres hder hstore hK hO))
      · exact .inr (.inr (hmkCase (hss hsum).2 hmk hres hstore hK hO hder heff))
      · exact .inl (.inr ⟨hc, effect, a0, .inr ⟨images', cbPosts, hext, .inr (.inr hclean)⟩, hss⟩)

omit [Hashable ι] in
private theorem requiresApp_selectedEffect_hasReq {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k0 : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums0 : List (ReadSummary ι)}
    {ownedArr : List Nat}
    (e0 : ProgramCertificates.Evidence ι)
    (hrt0 : PromiseCalls.requiresApp G images k0 codes sums0 e0 ownedArr = true)
    (eff0 : CallEffects.Effect) (hse0 : ExpressionEffects.selectedEffect e0 = some eff0) :
    (eff0.requires.isSome || !eff0.pre.isEmpty || !eff0.preClean.isEmpty) = true := by
  rw [PromiseCalls.requiresApp_eq_fast] at hrt0
  cases e0 with
  | node jj rr pps =>
    cases rr with
    | app eff1 =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hse0; subst hse0
      simp only [PromiseCalls.requiresAppFast, Bool.and_eq_true] at hrt0
      exact hrt0.1.1.1.1
    | construct eff1 =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hse0; subst hse0
      simp only [PromiseCalls.requiresAppFast, Bool.and_eq_true] at hrt0
      exact hrt0.1.1.1.1
    | _ => simp [PromiseCalls.requiresAppFast] at hrt0

omit [Hashable ι] in
private theorem requiresTree_selectedEffect_hasReq {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k0 : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums0 : List (ReadSummary ι)}
    {ownedArr : List Nat}
    (e0 : ProgramCertificates.Evidence ι)
    (hrt0 : PromiseCalls.requiresTree G images k0 codes sums0 e0 ownedArr = true)
    (eff0 : CallEffects.Effect) (hse0 : ExpressionEffects.selectedEffect e0 = some eff0) :
    (eff0.requires.isSome || !eff0.pre.isEmpty || !eff0.preClean.isEmpty) = true := by
  cases e0 with
  | node jj r pps =>
    cases r with
    | sub _ =>
      cases pps with
      | cons pp rest =>
        cases rest with
        | nil =>
          simp only [ExpressionEffects.selectedEffect] at hse0
          simp only [PromiseCalls.requiresTree, Bool.and_eq_true] at hrt0
          exact requiresApp_selectedEffect_hasReq pp hrt0.2 eff0 hse0
        | cons _ _ => simp [ExpressionEffects.selectedEffect] at hse0
      | nil => simp [ExpressionEffects.selectedEffect] at hse0
    | app _ | construct _ =>
      simp only [PromiseCalls.requiresTree] at hrt0
      exact requiresApp_selectedEffect_hasReq _ hrt0 eff0 hse0
    | _ =>
      simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp] at hrt0

/-- For a direct callback invocation checked via `StepChecked ... false` under an ordinary
or qualified pass checker, with `st.stepEffect = some (.ordinary d1)` whose selected effect
is `CallEffects.Effect.ordinary`: the checker's normal effect is `top` (so the writing/dropHeap
branch ran), `st.stepOut` is `withStable` over either `ordinaryOutput` or
`withEnsures ... Effect.ordinary ... (ordinaryOutput ...)`, and `StateHolds` is preserved for
any normal/throw outcome on `ρm` whose heap satisfies `st.stepOut`. -/
theorem stepChecked_cbCall_ordinary {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {pc : PassChecker G images} {node : Node} {c : PointClaim ι}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {answers : Answered G}
    {st : Stepped ι} {ans : Answered G} {ε : HeapKnowledge.EntryState} {ownedArr : List Nat}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm} {d1 : ProgramCertificates.Evidence ι}
    (hord : StepChecked G images pc codes c node entry ms fresh answers ans st false ownedArr)
    (hpc_ok : (∃ cbPosts, pc = .ordinary cbPosts) ∨ ∃ body ord, pc = .qualified body ord)
    (hexpr : node.expression = .invoke (.var fnSlot) recv argTms)
    (heff : st.stepEffect = some (.ordinary d1))
    (hsel : ExpressionEffects.selectedEffect d1 = some CallEffects.Effect.ordinary)
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ρm : Env} {m : Nat} {s : IndexedHeap}
    (hS : StateHolds G entry I start ε ρm m s) (w : StoreWF entry.store) (hnb : NamesBelow entry I start fresh)
    (he : EnvOk G c.context ρm s.n s.W)
    (hsum : SummariesSound G images answers.summaries.toList) :
    SummariesSound G images ans.summaries.toList ∧
    HeapKnowledge.Holds st.stepK ε ρm s.h ∧
    EnvOk G (jOf G c node entry ms).context ρm s.n s.W ∧
    HeapKnowledge.Holds (kOf G c entry ms true) ε ρm s.h ∧
    (st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
        (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)) ∨
     st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
        (kOf G c entry ms true)
        (PromiseCalls.withEnsures (HeapExpressionRules.stableFirst G (jOf G c node entry ms).context)
          G (jOf G c node entry ms).context CallEffects.Effect.ordinary (jOf G c node entry ms).term
          (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)))) ∧
    (∀ (s' : IndexedHeap) (v : Val),
      Admissible s s' → isVal v = true →
      HeapKnowledge.Holds st.stepOut ε (push v ρm) s'.h →
      StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s' ∧
      StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') ∧
    (∀ (s' : IndexedHeap), Admissible s s' →
      StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') := by
  have hS' := hS
  obtain ⟨η, hn, hst, hI, hF, hstart⟩ := hS'
  have hk := stateHolds_stepKnowledge hS he c.context.length ms (wholeOf G c.context entry.store node.expression)
  have he_j : EnvOk G (jOf G c node entry ms).context ρm s.n s.W :=
    PromiseCalls.envOk_intRefine he hk.1.2.2.2.2.2
  have hle_ord : (CallEffects.Effect.ordinary.schema.normal.frame.close).le .empty = false := by decide
  have hown_ord : PromiseCalls.ownOnly CallEffects.Effect.ordinary.schema.normal.frame = false := by decide
  have hkh_ord : PromiseCalls.keepsHeap CallEffects.Effect.ordinary = false := by decide
  have hext_ord : PromiseCalls.statesExtension CallEffects.Effect.ordinary = false := by decide
  have hnot_keeps : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {sums0 : List (ReadSummary ι)},
      PromiseCalls.keepsCall G img' j0 (.ordinary d1) codes sums0 = false := by
    intro img' j0 sums0
    simp [PromiseCalls.keepsCall, ExpressionEffects.selectedCallWithin, hsel, hle_ord]
  have hnot_own : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {sums0 : List (ReadSummary ι)},
      PromiseCalls.ownCall G img' j0 (.ordinary d1) codes sums0 = none := by
    intro img' j0 sums0
    simp [PromiseCalls.ownCall, PromiseCalls.ownCallChecked, hsel, hown_ord]
  have hnot_fresh : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {sums0 : List (ReadSummary ι)},
      PromiseCalls.freshCall G img' j0 (.ordinary d1) codes sums0 = false := by
    intro img' j0 sums0
    simp [PromiseCalls.freshCall, hsel, hkh_ord]
  have hnot_req : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {k0 : HeapKnowledge.Knowledge}
      {sums0 : List (ReadSummary ι)},
      PromiseCalls.requiresCall G img' j0 k0 (.ordinary d1) codes sums0 = false := by
    intro img' j0 k0 sums0
    unfold PromiseCalls.requiresCall
    cases hrt : PromiseCalls.requiresTree G img' k0 codes sums0 d1 with
    | false => simp [hrt]
    | true =>
      exfalso
      have hcontra := requiresTree_selectedEffect_hasReq (ownedArr := []) d1 hrt CallEffects.Effect.ordinary hsel
      simp [CallEffects.Effect.ordinary, CallEffects.Effect.ofFootprint] at hcontra
  have hnot_elem : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {sums0 : List (ReadSummary ι)},
      PromiseCalls.elementsCall G img' j0 (.ordinary d1) codes sums0 = none := by
    intro img' j0 sums0
    unfold PromiseCalls.elementsCall
    simp only [PromiseCalls.stepProof, hsel]
    split
    · cases PromiseCalls.receiverSlot j0.term <;> simp [hkh_ord]
    · rfl
  have hnot_cb : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {k0 : HeapKnowledge.Knowledge}
      {sums0 : List (ReadSummary ι)},
      PromiseCalls.callbackResultCall G img' j0 k0 (.ordinary d1) codes sums0 = none := by
    intro img' j0 k0 sums0
    unfold PromiseCalls.callbackResultCall
    dsimp only
    split
    · cases hse : ExpressionEffects.selectedAppEffect d1 with
      | none => rfl
      | some eff =>
        have hsub : ∀ (d : ProgramCertificates.Evidence ι) {e0 : CallEffects.Effect},
            ExpressionEffects.selectedAppEffect d = some e0 →
            ExpressionEffects.selectedEffect d = some e0 := by
          intro d
          refine ProgramCertificates.Evidence.rec (motive_1 := fun d => ∀ {e0},
              ExpressionEffects.selectedAppEffect d = some e0 → ExpressionEffects.selectedEffect d = some e0)
            (motive_2 := fun ps => ∀ p ∈ ps, ∀ {e0},
              ExpressionEffects.selectedAppEffect p = some e0 → ExpressionEffects.selectedEffect p = some e0)
            (fun j r ps ih e0 h0 => by
              cases r with
              | app e => exact h0
              | sub _ =>
                cases ps with
                | nil => cases h0
                | cons q qs =>
                  cases qs with
                  | nil => exact ih q (List.mem_cons_self ..) h0
                  | cons _ _ => cases h0
              | _ => cases h0)
            (fun _ h => by cases h)
            (fun hd tl ihh iht p hp => by
              rcases List.mem_cons.mp hp with rfl | hp
              · exact ihh
              · exact iht p hp)
            d
        have heffEq : eff = CallEffects.Effect.ordinary := Option.some.inj ((hsub d1 hse).symm.trans hsel)
        subst heffEq
        simp [CallEffects.Effect.ordinary, CallEffects.Effect.ofFootprint]
    · rfl
  have hens_only_ord : ∀ {img' : InstanceImageCheck G} {j0 : Sequent ι} {k0 : HeapKnowledge.Knowledge}
      {sums0 : List (ReadSummary ι)} {eff0 : CallEffects.Effect},
      PromiseCalls.ensuresCall G img' j0 k0 (.ordinary d1) codes sums0 = some eff0 →
      eff0 = CallEffects.Effect.ordinary := by
    intro img' j0 k0 sums0 eff0 h0
    unfold PromiseCalls.ensuresCall at h0
    dsimp only at h0
    split at h0
    · rw [hsel] at h0; dsimp only at h0
      split at h0
      · cases h0
      · exact Option.some.inj h0.symm
    · cases h0
  have hcore : ∀ {img' : InstanceImageCheck G} {pc' : PassChecker G img'} {sums0 : List (ReadSummary ι)},
      ((∃ cbPosts, pc' = .ordinary cbPosts) ∨ ∃ body ord, pc' = .qualified body ord) →
      StepAccepted G img' pc' codes c node entry ms fresh (.ordinary d1) sums0 st false ownedArr →
      HeapKnowledge.Holds st.stepK ε ρm s.h ∧
      (st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
          (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)) ∨
       st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
          (kOf G c entry ms true)
          (PromiseCalls.withEnsures (HeapExpressionRules.stableFirst G (jOf G c node entry ms).context)
            G (jOf G c node entry ms).context CallEffects.Effect.ordinary (jOf G c node entry ms).term
            (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)))) ∧
      (∀ (s' : IndexedHeap) (v : Val),
        Admissible s s' → isVal v = true →
        HeapKnowledge.Holds st.stepOut ε (push v ρm) s'.h →
        StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε (push v ρm) m s' ∧
        StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε ρm m s') := by
    intro img' pc' sums0 hpc' hacc
    rcases hacc with ⟨out, pre, _, _, hres, _, _, _, _, hwrit⟩ | ⟨hf, _⟩ | ⟨-, p, -, hpt, -, hrt, -⟩
    case inr.inl => cases hf
    case inr.inr =>
      simp only [passTree, HeapExpressionRules.StepEvidence.proof?, Option.some.injEq] at hpt
      subst hpt
      have hcontra := requiresTree_selectedEffect_hasReq d1 hrt CallEffects.Effect.ordinary hsel
      simp [CallEffects.Effect.ordinary, CallEffects.Effect.ofFootprint] at hcontra
    have hnorm_top : pc'.checker.normal (jOf G c node entry ms)
        (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (.ordinary d1) codes sums0 =
        Footprints.Closed.top := by
      rcases hpc' with ⟨cbPosts, rfl⟩ | ⟨body, ord, rfl⟩
      · simp [PassChecker.checker, HeapExpressionRules.Checker.ordinary,
          HeapExpressionRules.Checker.keepingStable, HeapExpressionRules.Checker.boundedWrites,
          HeapExpressionRules.Checker.indexing, HeapExpressionRules.Checker.emptyArrays,
          HeapExpressionRules.Checker.negatingSlots, HeapExpressionRules.Checker.callbackResultCalls,
          HeapExpressionRules.Checker.ensuringCalls, HeapExpressionRules.Checker.elementCalls,
          HeapExpressionRules.Checker.requiringCalls, HeapExpressionRules.Checker.allocatingCalls,
          HeapExpressionRules.Checker.keepingOwnCalls, HeapExpressionRules.Checker.keepingCalls,
          HeapExpressionRules.Checker.steps, HeapExpressionRules.stepsNormal,
          hnot_keeps, hnot_own, hnot_fresh, hnot_req, hnot_elem]
      · simp [PassChecker.checker, HeapExpressionRules.Checker.withSubtyping,
          HeapExpressionRules.Checker.keepingStable, HeapExpressionRules.Checker.elementCalls,
          HeapExpressionRules.Checker.requiringCalls, HeapExpressionRules.Checker.allocatingCalls,
          HeapExpressionRules.Checker.keepingOwnCalls, HeapExpressionRules.Checker.keepingCalls,
          HeapExpressionRules.Checker.subtypingSteps, HeapExpressionRules.stepsNormal,
          hnot_keeps, hnot_own, hnot_fresh, hnot_req, hnot_elem]
    have hnorm_false : (pc'.checker.normal (jOf G c node entry ms)
        (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (.ordinary d1) codes sums0 ==
        Footprints.Closed.empty) = false := by
      rw [hnorm_top]; decide
    obtain ⟨out', _, hsel', hstore, hK, hO⟩ := hwrit hnorm_false
    have hout'_eq : out' = HeapExpressionRules.withStable G (jOf G c node entry ms).context
          (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)) ∨
        out' = HeapExpressionRules.withStable G (jOf G c node entry ms).context
          (kOf G c entry ms true)
          (PromiseCalls.withEnsures (HeapExpressionRules.stableFirst G (jOf G c node entry ms).context)
            G (jOf G c node entry ms).context CallEffects.Effect.ordinary (jOf G c node entry ms).term
            (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true))) := by
      have hterm_j : (jOf G c node entry ms).term = .invoke (.var fnSlot) recv argTms := by
        simp [jOf, hexpr]
      have hneg_j : PromiseCalls.negationOf (jOf G c node entry ms) = none := by
        simp [PromiseCalls.negationOf, hterm_j]
      rcases hpc' with ⟨cbPosts, rfl⟩ | ⟨body, ord, rfl⟩
      · dsimp only [PassChecker.checker, HeapExpressionRules.Checker.ordinary] at hsel'
        simp only [HeapExpressionRules.Checker.keepingStable, HeapExpressionRules.Checker.boundedWrites,
          HeapExpressionRules.Checker.indexing, HeapExpressionRules.Checker.emptyArrays,
          CheckResult.map, Option.map_eq_some_iff] at hsel'
        obtain ⟨o1, ⟨o2, ⟨o3, ⟨o4, h1, h34⟩, h23⟩, h12⟩, rfl⟩ := hsel'
        have ho34 : o3 = o4 := by
          subst h34
          rcases o4 with ⟨_, _, _, _, _, _⟩
          simp [IndexWrites.literalArrayAtoms, IndexWrites.regionAtoms, hterm_j]
        have ho23 : o2 = o3 := by
          subst h23
          rcases o3 with ⟨_, _, _, _, _, _⟩
          simp [IndexWrites.stepAtoms, IndexWrites.linearAtoms, IndexWrites.lengthAtoms,
            IndexWrites.bitMaskAtoms, IndexWrites.divAtoms, IndexWrites.closureAtoms, hterm_j]
        have ho12 : o1 = o2 := by
          subst h12
          rcases o2 with ⟨_, _, _, _, _, _⟩
          simp [IndexWrites.growOutput, ExpressionEffects.elemWriteStep,
            ExpressionEffects.elemVarWriteSlots, ExpressionEffects.elemWriteSlots, hterm_j]
        rw [ho12, ho23, ho34]
        dsimp only [HeapExpressionRules.Checker.negatingSlots] at h1
        rw [hneg_j] at h1
        dsimp only [HeapExpressionRules.Checker.callbackResultCalls] at h1
        rw [hnot_cb] at h1
        simp only [ite_self] at h1
        dsimp only [HeapExpressionRules.Checker.ensuringCalls] at h1
        have hbase_out : ∀ o0,
            ((HeapExpressionRules.Checker.steps G img').keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.select
              (jOf G c node entry ms) (kOf G c entry ms true) (.ordinary d1) codes sums0).value = some o0 →
            o0 = HeapExpressionRules.ordinaryOutput (kOf G c entry ms true) := by
          intro o0 hb0
          simp only [HeapExpressionRules.Checker.elementCalls, HeapExpressionRules.Checker.requiringCalls,
            HeapExpressionRules.Checker.allocatingCalls, HeapExpressionRules.Checker.keepingOwnCalls,
            HeapExpressionRules.Checker.keepingCalls, HeapExpressionRules.Checker.steps,
            HeapExpressionRules.checkStepResult, HeapExpressionRules.checkedOutput,
            HeapExpressionRules.treeChecked, hnot_keeps, hnot_own, hnot_fresh, hnot_req, hnot_elem,
            Bool.false_eq_true, ↓reduceIte, CheckResult.value_bind_const, CheckResult.accepted_ofBool,
            CheckResult.value_map_const] at hb0
          split at hb0
          · cases hb0; rfl
          · cases hb0
        cases hens : PromiseCalls.ensuresCall G img' (jOf G c node entry ms) (kOf G c entry ms true) (.ordinary d1) codes sums0 with
        | none =>
          rw [hens] at h1
          left; rw [hbase_out o4 h1]
        | some eff0 =>
          have heq_eff := hens_only_ord hens; subst heq_eff
          rw [hens] at h1
          simp only [CheckResult.map, Option.map_eq_some_iff] at h1
          obtain ⟨o0, ho0, rfl⟩ := h1
          rw [hbase_out o0 ho0]
          right
          simp [PromiseCalls.withGrown, hext_ord]
      · dsimp only [PassChecker.checker, HeapExpressionRules.Checker.withSubtyping] at hsel'
        simp only [HeapExpressionRules.Checker.keepingStable, CheckResult.map, Option.map_eq_some_iff] at hsel'
        obtain ⟨o1, ho1, rfl⟩ := hsel'
        left
        simp only [HeapExpressionRules.Checker.elementCalls, HeapExpressionRules.Checker.requiringCalls,
          HeapExpressionRules.Checker.allocatingCalls, HeapExpressionRules.Checker.keepingOwnCalls,
          HeapExpressionRules.Checker.keepingCalls, HeapExpressionRules.Checker.subtypingSteps,
          hnot_keeps, hnot_own, hnot_fresh, hnot_req, hnot_elem,
          Bool.false_eq_true, ↓reduceIte, CheckResult.value_bind_const, CheckResult.accepted_ofBool] at ho1
        split at ho1
        · cases ho1; rfl
        · cases ho1
    have hkStep : HeapKnowledge.Holds st.stepK ε ρm s.h := by
      rw [hK]; split; exact hk.2; exact PromiseCalls.holds_withInts hk.2 hk.1
    refine ⟨hkStep, hout'_eq.imp (hO.trans ·) (hO.trans ·), fun s' v ha _ hout_h => ?_⟩
    have hkv : NamesBelow entry I start st.result ∨ η st.result = v := by
      rcases resultOf_cases node.expression entry.names entry.store fresh with
        ⟨_, hi, _, -⟩ | ⟨_, _, _, hi, _, _, -⟩ | ⟨hr1, -⟩
      · rw [hexpr] at hi; cases hi
      · rw [hexpr] at hi; cases hi
      · left; rw [hres, hr1]; exact hnb
    rw [hstore]
    exact ⟨stateHolds_pushed hn hI hF hstart ha hkv (writing_spine w hn hkv hst (hO ▸ hout_h)),
      stateHolds_throw hS w ha⟩
  rcases hord with ⟨x, hcp, _⟩ | ⟨_, effect, _, hacc, hss⟩
  · rw [hexpr] at hcp; simp [copiedOf] at hcp
  · have heff_eq : effect = .ordinary d1 := by
      rcases hacc with hacc1 | ⟨_, _, _, hacc2⟩
      · rcases hacc1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
        · rw [heff] at hef; exact Option.some.inj hef.symm
        · cases hf
        · rw [heff] at hef; exact Option.some.inj hef.symm
      · rcases hacc2 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
        · rw [heff] at hef; exact Option.some.inj hef.symm
        · cases hf
        · rw [heff] at hef; exact Option.some.inj hef.symm
    subst heff_eq
    rcases hacc with hacc1 | ⟨images', cbPosts, hext, hacc2⟩
    · obtain ⟨hkS, hO, hpush⟩ := hcore hpc_ok hacc1
      exact ⟨(hss hsum).2, hkS, he_j, hk.2, hO, hpush, fun s' ha => stateHolds_throw hS w ha⟩
    · obtain ⟨hkS, hO, hpush⟩ := hcore (.inl ⟨cbPosts, rfl⟩) hacc2
      exact ⟨(hss hsum).2, hkS, he_j, hk.2, hO, hpush, fun s' ha => stateHolds_throw hS w ha⟩

private theorem safePost_with_indexed {Ξ T : Fam} {Q : Post} :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm} (hpos : 0 < n) (hadm : WorldAdm W) (hok : HeapOk n W h),
      SafePost Ξ T Q n W h t →
      SafePost Ξ T (fun h' v => Q h' v ∧ ∃ s' : IndexedHeap, Admissible ⟨n, W, h, hpos, hadm, hok⟩ s' ∧ s'.h = h') n W h t
  | 0, _, _, _, hpos, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | n + 1, W, h, t, hpos, hadm, hok, ⟨href, hs⟩ => ⟨href, by
      rcases hs with (⟨hv, hT, hq⟩ | hth) | ⟨U, h', t', hW, hU, hstep, hok', hs'⟩
      · exact .inl (.inl ⟨hv, hT, hq, ⟨n + 1, W, h, hpos, hadm, hok⟩, Admissible.refl _, rfl⟩)
      · exact .inl (.inr hth)
      · refine .inr ⟨U, h', t', hW, hU, hstep, hok', ?_⟩
        cases n with
        | zero => exact hs'
        | succ n' =>
          have hstep_adm : Admissible ⟨n' + 2, W, h, hpos, hadm, hok⟩ ⟨n' + 1, U, h', Nat.zero_lt_succ _, hU, hok'⟩ :=
            ⟨Nat.le_succ _, hW⟩
          exact HeapObservations.weaken
            (fun h'' v ⟨hq, s', hadm', hs'h⟩ => ⟨hq, s', Admissible.trans hstep_adm hadm', hs'h⟩)
            (safePost_with_indexed (Nat.zero_lt_succ _) hU hok' hs')⟩

omit [Hashable ι] in
/-- Given a callback invocation safe at `meaning G c.type` on real `ρ`, build
`SafePost` for `st.stepOut` on masked `ρm` in either branch of `stepChecked_cbCall_ordinary`. -/
theorem cbCall_stepOut_safePost {G : NormalGraph ι} {c : PointClaim ι} {node : Node}
    {entry : SinglePass.State} {ms : List Nat} {st : Stepped ι} {ε : HeapKnowledge.EntryState}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm} {ρ ρm : Env} {s : IndexedHeap}
    (hexpr : node.expression = .invoke (.var fnSlot) recv argTms)
    (he_j : EnvOk G (jOf G c node entry ms).context ρm s.n s.W)
    (hk_whole : HeapKnowledge.Holds (kOf G c entry ms true) ε ρm s.h)
    (hρ_m : RootsOk s.W ρm)
    (href_m : RefsOk s.W (instantiate 0 ρm (jOf G c node entry ms).term))
    (hO_cb : st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
        (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)) ∨
      st.stepOut = HeapExpressionRules.withStable G (jOf G c node entry ms).context
        (kOf G c entry ms true)
        (PromiseCalls.withEnsures (HeapExpressionRules.stableFirst G (jOf G c node entry ms).context)
          G (jOf G c node entry ms).context CallEffects.Effect.ordinary (jOf G c node entry ms).term
          (kOf G c entry ms true) (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true))))
    (hsafe_cb : SafePost (excOf G) (meaning G c.type) (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ node.expression)) :
    SafePost (excOf G) (meaning G c.type) (fun h' v => HeapKnowledge.Holds st.stepOut ε (push v ρm) h')
      s.n s.W s.h (instantiate 0 ρ node.expression) := by
  have hsafe_ord : SafePost (excOf G) (meaning G c.type)
      (fun h' v => HeapKnowledge.Holds (HeapExpressionRules.ordinaryOutput (kOf G c entry ms true)) ε (push v ρm) h')
      s.n s.W s.h (instantiate 0 ρ node.expression) :=
    HeapObservations.weaken (fun h' v _ => HeapExpressionRules.ordinaryOutput_holds hk_whole v h') hsafe_cb
  rcases hO_cb with hO | hO
  · rw [hO]; exact HeapExpressionRules.withStable_sound he_j hk_whole s.adm s.ok hsafe_ord
  · rw [hO]
    apply HeapExpressionRules.withStable_sound he_j hk_whole s.adm s.ok
    rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
    dsimp only at he_j hk_whole hρ_m href_m hsafe_ord ⊢
    by_cases hn : sn ≤ 3
    · exact PromiseCalls.call_safePost_le_three hn (by simp [hexpr, instantiate, PromiseCalls.isCallTerm]) hsafe_ord
    · obtain ⟨nw, rfl⟩ : ∃ nw, sn = nw + 4 := ⟨sn - 4, by omega⟩
      have hidx := safePost_with_indexed (Nat.zero_lt_succ _) sadm sok hsafe_ord
      have hstab := HeapExpressionRules.stablePath_frame he_j sadm sok hidx
      refine HeapObservations.weaken (fun h' v ⟨⟨hout, s', hadm', hs'h⟩, hfk, hpath⟩ => ?_) hstab
      have hcp : CallEffects.Effect.ordinary.callPost (CallEffects.WorldPreds.ofWorld sW)
          (ExpressionEffects.receiverOf (instantiate 0 ρm (jOf G c node entry ms).term))
          (ExpressionEffects.actualsOf (instantiate 0 ρm (jOf G c node entry ms).term)) sh h' v := by
        refine ⟨[], (fun _ h => nomatch h), Or.inl rfl,
          ⟨nw + 4, sW, sh, Nat.zero_lt_succ _, sadm, sok⟩, s', rfl, hs'h, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
        simp only [List.append_nil, CallEffects.Effect.exitPost, CallEffects.Effect.ordinary,
          CallEffects.Effect.ofFootprint, CallEffects.Effect.schema, CallEffects.Exits.exitPost,
          CallEffects.Exits.get, CallEffects.Exits.atArity, CallEffects.Effect.specHolds,
          CallEffects.ExitSpec.Holds]
        exact ⟨⟨TolerantFrames.action_top hadm', fun _ h => nomatch h⟩,
          (fun _ _ h => nomatch h),
          (fun _ hp => by cases hp),
          (fun _ hp => by cases hp),
          (fun _ hp => by cases hp),
          ⟨(fun _ hp => absurd hp (by decide)), (fun _ _ hm => by cases hm)⟩⟩
      exact PromiseCalls.withEnsures_holds
        (fun i hi => (meaning_value (he_j.2 i _ (List.getElem?_eq_getElem hi))).1)
        hout he_j hk_whole sok hρ_m (CallEffects.WorldPreds.fieldOk_ofWorld sW)
        (Footprints.intrinsicClasses_ok sok (ExpressionEffects.callEnv_rootsOk_of_refs href_m))
        hcp hfk hpath

omit [Hashable ι] in
/-- A `checkTreeWith` derivation cannot select an effect with `poly.isSome = true`
at an `.invoke` term (because `LocalUsing ... (allowRequires := false)` demands `plain = true`). -/
private theorem selectedEffect_poly_not_checkTreeWith {G : NormalGraph ι} {images : InstanceImageCheck G}
    {sub : Ty ι → Ty ι → PositiveCertificates.SubtypeChoices ι → Bool}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} :
    ∀ (d : ProgramCertificates.Evidence ι) {eff : CallEffects.Effect},
      ExpressionEffects.selectedEffect d = some eff → eff.poly.isSome = true →
      (match (ProgramCertificates.claim d).term with | .invoke .. => true | _ => false) = true →
      ProgramCertificates.checkTreeWith G images sub d codes sums = false
  | .node j r ps, eff, hsel, hpoly, hinv => by
    cases r with
    | app e =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hsel
      subst hsel
      rcases j with ⟨Γ, tm, A⟩
      cases ht : ProgramCertificates.checkTreeWith G images sub (.node ⟨Γ, tm, A⟩ (.app e) ps) codes sums with
      | false => rfl
      | true =>
        simp only [ProgramCertificates.checkTreeWith, Bool.and_eq_true, decide_eq_true_eq] at ht
        have hl := ht.1; cases tm <;> try exact (hl : False).elim
        cases ps with
        | nil => exact (hl : False).elim
        | cons _ ps1 => cases ps1 with
          | nil => exact (hl : False).elim
          | cons _ _ =>
            obtain ⟨_, _, _, _, _, _, _, hL⟩ := hl
            split at hL
            · have hpl : e.poly = none := hL.2.2.1.resolve_left (by simp)
              simp [hpl] at hpoly
            · exact (hL : False).elim
    | sub c =>
      cases ps with
      | cons p rest =>
        cases rest with
        | nil =>
          simp only [ExpressionEffects.selectedEffect] at hsel
          cases ht : ProgramCertificates.checkTreeWith G images sub (.node j (.sub c) [p]) codes sums with
          | false => rfl
          | true =>
            simp only [ProgramCertificates.checkTreeWith, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true] at ht
            have hteq : (ProgramCertificates.claim p).term = j.term := ht.1.2.1
            have hih := selectedEffect_poly_not_checkTreeWith (G := G) (images := images) (sub := sub)
              (codes := codes) (sums := sums) p hsel hpoly (by rw [hteq]; exact hinv)
            have := ht.2 ⟨p, by simp⟩ (List.mem_attach _ _); rw [hih] at this; cases this
        | cons _ _ => simp [ExpressionEffects.selectedEffect] at hsel
      | nil => simp [ExpressionEffects.selectedEffect] at hsel
    | callRest e k0 u0 fl0 P0 =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hsel
      have hne_e : e.poly ≠ none := by
        subst hsel; intro h0; cases hf0 : fl0.any id <;> simp [hf0, CallEffects.Effect.withoutActuals, h0] at hpoly
      rcases j with ⟨Γ, tm, A⟩
      cases ht : ProgramCertificates.checkTreeWith G images sub (.node ⟨Γ, tm, A⟩ (.callRest e k0 u0 fl0 P0) ps) codes sums with
      | false => rfl
      | true =>
        simp only [ProgramCertificates.checkTreeWith, Bool.and_eq_true, decide_eq_true_eq] at ht
        have hl := ht.1; cases tm <;> try exact (hl : False).elim
        cases ps with
        | nil => exact (hl : False).elim
        | cons _ ps1 => cases ps1 with
          | nil => exact (hl : False).elim
          | cons _ _ =>
            obtain ⟨_, _, _, _, _, _, _, _, hL⟩ := hl
            have hpl : e.plain = true := hL.2.2.2
            simp only [CallEffects.Effect.plain, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpl
            exact absurd hpl.2 hne_e
    | construct e =>
      rcases j with ⟨Γ, tm, A⟩
      simp only [ProgramCertificates.claim] at hinv
      cases tm <;> simp at hinv
      cases ht : ProgramCertificates.checkTreeWith G images sub (.node ⟨Γ, _, A⟩ (.construct e) ps) codes sums with
      | false => rfl
      | true =>
        simp only [ProgramCertificates.checkTreeWith, Bool.and_eq_true, decide_eq_true_eq] at ht
        exact (ht.1 : False).elim
    | _ => simp [ExpressionEffects.selectedEffect] at hsel
termination_by d => sizeOf d

omit [Hashable ι] in
private theorem checker_callLayers_claim {G : NormalGraph ι} {img' : InstanceImageCheck G}
    {j : Sequent ι} {k : HeapKnowledge.Knowledge} {d1 : ProgramCertificates.Evidence ι}
    {codes : CodeEntry ι → Bool} {sums0 : List (ReadSummary ι)}
    {base : HeapExpressionRules.Checker G img'}
    (hbase : ∀ out, (base.select j k (.ordinary d1) codes sums0).value = some out →
      ProgramCertificates.claim d1 = j)
    {out : HeapKnowledge.Knowledge}
    (h : ((base.keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls).select
      j k (.ordinary d1) codes sums0).value = some out) :
    ProgramCertificates.claim d1 = j := by
  simp only [HeapExpressionRules.Checker.elementCalls] at h
  cases h2 : PromiseCalls.elementsCall G img' j (.ordinary d1) codes sums0 with
  | some _ =>
    simp only [PromiseCalls.elementsCall, PromiseCalls.stepProof, Bool.and_eq_true, decide_eq_true_eq] at h2
    split at h2
    · rename_i hc2; exact hc2.1.1.1
    · cases h2
  | none =>
    rw [h2] at h; simp only [HeapExpressionRules.Checker.requiringCalls] at h
    cases h3 : PromiseCalls.requiresCall G img' j k (.ordinary d1) codes sums0 with
    | true =>
      simp only [PromiseCalls.requiresCall, Bool.and_eq_true, decide_eq_true_eq] at h3
      exact h3.1
    | false =>
      rw [h3] at h; simp only [HeapExpressionRules.Checker.allocatingCalls] at h
      cases h4 : PromiseCalls.freshCall G img' j (.ordinary d1) codes sums0 with
      | true =>
        simp only [PromiseCalls.freshCall, Bool.and_eq_true, decide_eq_true_eq] at h4
        exact h4.1.1.1
      | false =>
        rw [h4] at h; simp only [HeapExpressionRules.Checker.keepingOwnCalls] at h
        cases h5 : PromiseCalls.ownCall G img' j (.ordinary d1) codes sums0 with
        | some _ =>
          unfold PromiseCalls.ownCall at h5
          split at h5
          · rename_i hc5
            simp only [PromiseCalls.ownCallChecked, Bool.and_eq_true, decide_eq_true_eq] at hc5
            exact hc5.1.1.1
          · cases h5
        | none =>
          rw [h5] at h; simp only [HeapExpressionRules.Checker.keepingCalls] at h
          cases h6 : PromiseCalls.keepsCall G img' j (.ordinary d1) codes sums0 with
          | true =>
            simp only [PromiseCalls.keepsCall, Bool.and_eq_true, decide_eq_true_eq] at h6
            exact h6.1.1.1
          | false =>
            rw [h6] at h; exact hbase out h

/-- `StepChecked ... false` cannot accept an `.invoke` whose step evidence is `.ordinary d1`
selecting a polymorphic effect (`eff1.poly.isSome = true`), under `.ordinary` or `.qualified`. -/
theorem stepChecked_poly_not_ordinary {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {pc : PassChecker G images} {node : Node} {c : PointClaim ι}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {answers : Answered G}
    {st : Stepped ι} {ans : Answered G} {ownedArr : List Nat}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm} {d1 : ProgramCertificates.Evidence ι}
    {eff1 : CallEffects.Effect}
    (hord : StepChecked G images pc codes c node entry ms fresh answers ans st false ownedArr)
    (hpc_ok : (∃ cbPosts, pc = .ordinary cbPosts) ∨ ∃ body ord, pc = .qualified body ord)
    (hexpr : node.expression = .invoke (.var fnSlot) recv argTms)
    (heff : st.stepEffect = some (.ordinary d1))
    (hsel : ExpressionEffects.selectedEffect d1 = some eff1)
    (hpoly : eff1.poly.isSome = true) : False := by
  have hterm_inv : ∀ (img' : InstanceImageCheck G) (pc' : PassChecker G img') (sums0 : List (ReadSummary ι)),
      ((∃ cbPosts, pc' = .ordinary cbPosts) ∨ ∃ body ord, pc' = .qualified body ord) →
      StepAccepted G img' pc' codes c node entry ms fresh (.ordinary d1) sums0 st false ownedArr → False := by
    intro img' pc' sums0 hpc' hacc
    rcases hacc with ⟨out, pre, hselect, htree, _, _, _, _, _, _⟩ | ⟨hf, _⟩ | ⟨-, p, -, hpt, hclm, hrt, -⟩
    case inr.inl => cases hf
    case inr.inr =>
      simp only [passTree, HeapExpressionRules.StepEvidence.proof?, Option.some.injEq] at hpt
      subst hpt
      have hinv_d1 : (match (ProgramCertificates.claim d1).term with | .invoke .. => true | _ => false) = true := by
        rw [hclm]; simp [jOf, hexpr]
      have hnt2 := (selectedEffect_poly_not_tree (G := G) (images := img') (codes := codes) (sums := sums0)
        (k := kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (ownedArr := ownedArr)
        d1 hsel hpoly hinv_d1).2
      rw [hnt2] at hrt; cases hrt
    have hclm_eq : ProgramCertificates.claim d1 = jOf G c node entry ms := by
      rcases hpc' with ⟨cbPosts, rfl⟩ | ⟨body, ord, rfl⟩
      · dsimp only [PassChecker.checker, HeapExpressionRules.Checker.ordinary] at hselect
        simp only [HeapExpressionRules.Checker.keepingStable, HeapExpressionRules.Checker.boundedWrites,
          HeapExpressionRules.Checker.indexing, HeapExpressionRules.Checker.emptyArrays,
          CheckResult.map, Option.map_eq_some_iff] at hselect
        obtain ⟨_, ⟨_, ⟨_, ⟨o4, h1, _⟩, _⟩, _⟩, _⟩ := hselect
        dsimp only [HeapExpressionRules.Checker.negatingSlots] at h1
        have hneg_none : PromiseCalls.negationOf (jOf G c node entry ms) = none := by
          simp [jOf, hexpr, PromiseCalls.negationOf]
        rw [hneg_none] at h1
        dsimp only [HeapExpressionRules.Checker.callbackResultCalls] at h1
        have h1_ens : ∃ o4', ((HeapExpressionRules.Checker.steps G img').keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.select
            (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression))
            (.ordinary d1) codes sums0).value = some o4' := by
          split at h1
          · exact ⟨_, h1⟩
          · split at h1
            · obtain ⟨o4', ho4', _⟩ := Option.map_eq_some_iff.mp h1; exact ⟨o4', ho4'⟩
            · exact ⟨_, h1⟩
        obtain ⟨o4', h1⟩ := h1_ens
        dsimp only [HeapExpressionRules.Checker.ensuringCalls] at h1
        cases h0 : PromiseCalls.ensuresCall G img' (jOf G c node entry ms)
            (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (.ordinary d1) codes sums0 with
        | some _ =>
          simp only [PromiseCalls.ensuresCall, Bool.and_eq_true, decide_eq_true_eq] at h0
          split at h0
          · rename_i hc0; exact hc0.1.2
          · cases h0
        | none =>
          rw [h0] at h1
          exact checker_callLayers_claim (base := HeapExpressionRules.Checker.steps G img') (fun o hb => by
            simp only [HeapExpressionRules.Checker.steps, HeapExpressionRules.checkStepResult,
              HeapExpressionRules.checkedOutput, HeapExpressionRules.treeChecked,
              CheckResult.value_bind_const, CheckResult.accepted_ofBool,
              CheckResult.value_map_const] at hb
            split at hb
            · rename_i hc1; simp only [decide_eq_true_eq] at hc1; exact hc1.1
            · cases hb) h1
      · dsimp only [PassChecker.checker, HeapExpressionRules.Checker.withSubtyping] at hselect
        simp only [HeapExpressionRules.Checker.keepingStable, CheckResult.map, Option.map_eq_some_iff] at hselect
        obtain ⟨o1, h1, _⟩ := hselect
        exact checker_callLayers_claim (base := HeapExpressionRules.Checker.subtypingSteps G img' body ord) (fun o hb => by
          simp only [HeapExpressionRules.Checker.subtypingSteps, CheckResult.value_bind_const,
            CheckResult.accepted_ofBool] at hb
          split at hb
          · rename_i hc1; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.1.1
          · cases hb) h1
    have hinv_d1 : (match (ProgramCertificates.claim d1).term with | .invoke .. => true | _ => false) = true := by
      rw [hclm_eq]; simp [jOf, hexpr]
    obtain ⟨hnt1, hnt2⟩ := selectedEffect_poly_not_tree (G := G) (images := img') (codes := codes) (sums := sums0)
      (k := kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (ownedArr := []) d1 hsel hpoly hinv_d1
    rcases hpc' with ⟨cbPosts, rfl⟩ | ⟨body, ord, rfl⟩
    · simp only [passTreeCheck, PassChecker.selectChecks, passTree, HeapExpressionRules.StepEvidence.proof?,
        Bool.false_eq_true, ↓reduceIte, hnt1, hnt2] at htree
      cases htree
    · have hnt3 := selectedEffect_poly_not_checkTreeWith (G := G) (images := img') (sub := body.check)
        (codes := codes) (sums := sums0) d1 hsel hpoly hinv_d1
      have hnot_k : PromiseCalls.keepsCall G img' (jOf G c node entry ms) (.ordinary d1) codes sums0 = false := by
        simp [PromiseCalls.keepsCall, hnt1]
      have hnot_o : PromiseCalls.ownCall G img' (jOf G c node entry ms) (.ordinary d1) codes sums0 = none := by
        simp [PromiseCalls.ownCall, PromiseCalls.ownCallChecked, hnt1]
      have hnot_f : PromiseCalls.freshCall G img' (jOf G c node entry ms) (.ordinary d1) codes sums0 = false := by
        simp [PromiseCalls.freshCall, hnt1]
      have hnot_r : PromiseCalls.requiresCall G img' (jOf G c node entry ms)
          (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) (.ordinary d1) codes sums0 = false := by
        simp [PromiseCalls.requiresCall, hnt2]
      have hnot_e : PromiseCalls.elementsCall G img' (jOf G c node entry ms) (.ordinary d1) codes sums0 = none := by
        simp [PromiseCalls.elementsCall, PromiseCalls.stepProof, hnt1]
      simp only [PassChecker.checker, HeapExpressionRules.Checker.withSubtyping,
        HeapExpressionRules.Checker.keepingStable, HeapExpressionRules.Checker.elementCalls,
        HeapExpressionRules.Checker.requiringCalls, HeapExpressionRules.Checker.allocatingCalls,
        HeapExpressionRules.Checker.keepingOwnCalls, HeapExpressionRules.Checker.keepingCalls,
        HeapExpressionRules.Checker.subtypingSteps,
        hnot_k, hnot_o, hnot_f, hnot_r, hnot_e, hnt3, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, CheckResult.map, Option.map_eq_some_iff,
        CheckResult.value_bind_const, CheckResult.accepted_ofBool] at hselect
      obtain ⟨_, h1, _⟩ := hselect; cases h1
  rcases hord with ⟨x, hcp, _⟩ | ⟨_, effect, _, hacc, _⟩
  · rw [hexpr] at hcp; simp [copiedOf] at hcp
  · have heff_eq : effect = .ordinary d1 := by
      rcases hacc with hacc1 | ⟨_, _, _, hacc2⟩
      · rcases hacc1 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
        · rw [heff] at hef; exact Option.some.inj hef.symm
        · cases hf
        · rw [heff] at hef; exact Option.some.inj hef.symm
      · rcases hacc2 with ⟨_, _, _, _, _, _, _, hef, _⟩ | ⟨hf, _⟩ | ⟨-, _, -, -, -, -, -, -, -, hef, -⟩
        · rw [heff] at hef; exact Option.some.inj hef.symm
        · cases hf
        · rw [heff] at hef; exact Option.some.inj hef.symm
    subst heff_eq
    rcases hacc with hacc1 | ⟨images', cbPosts, _, hacc2⟩
    · exact hterm_inv images pc ans.summaries.toList hpc_ok hacc1
    · exact hterm_inv images' (.ordinary cbPosts) ans.summaries.toList (.inl ⟨cbPosts, rfl⟩) hacc2

end StepPolySplit


end Verification.TolerantFrames
