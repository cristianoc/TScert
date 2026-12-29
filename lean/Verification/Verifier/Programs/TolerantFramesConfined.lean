module

public import Verification.Verifier.Programs.TolerantFramesComposeYields
public import Verification.Model.Denotational.Framing.AdmissibleCells

@[expose] public section

/-! # Tolerant frames: unconditional soundness of checked local-object confinement

When `SinglePass.run` accepts with `confinement = some conf`, `SinglePass.run`
has checked `framed == conf.framed` and `SinglePass.checkWalkConfinement` on
every visited node of the walk. This module composes `LocalConfinement.checkNode_sound_normal`
and `LocalConfinement.checkNode_sound_handler` with the single pass's walk
infrastructure (`TolerantFramesComposeYields`, `TolerantFramesGuaranteeWalk`)
to prove the exact ordinary `Target.GraphGuarantee` with zero client trust.

`run_sound_pass` then dispatches `Target.RunCall.Accepts` between the unframed
theorem (`run_sound_checked_unframed`) and the confined theorem
(`run_sound_checked_confined`), proving `Target.RunSound ι`. -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement Verification.HeapObservations

section Helpers
variable {ι : Type} [DecidableEq ι]

/-- Every normal exit of `SinglePass.Exit.ofNode` is listed by `LocalConfinement.normalExits`. -/
private theorem mem_normalExits_of_exit {node : Node} {t : Target} {pushed : Bool}
    {observed : Option BranchRefinement.Observation} {promote : Option Bool}
    (h : SinglePass.Exit.normal t pushed observed promote ∈ SinglePass.Exit.ofNode node) :
    (t, pushed) ∈ LocalConfinement.normalExits node := by
  cases node with
  | mk expr cont hand =>
    cases hand <;> cases cont <;> simp [SinglePass.Exit.ofNode, LocalConfinement.normalExits] at h ⊢
    all_goals (try simp_all)
    all_goals (rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp)

private theorem mem_program_expr {E : List Tm} {K : List (Continuation × Option Target)} {node : Node}
    (h : node ∈ GraphCode.program E K) : node.expression ∈ E := by
  obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hz).1

/-- If `SinglePass.framedAt conf.framedFull l = some Ss`, then every spec `S ∈ Ss`
comes from `conf.framedNodes`, `conf.outsideNodes`, or `conf.modOutsideNodes`
(with non-empty `publicSlots` or `directPathsAt l`). -/
private theorem framedAt_confined {conf : LocalConfinement.Table} {l : Nat} {Ss : List Confinement.FrameSpec}
    (h : SinglePass.framedAt conf.framedFull l = some Ss) :
    ∀ S ∈ Ss,
      (l ∈ conf.framedNodes ∧ S = .footprint (Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr)) ∨
      (∃ w, (l, w) ∈ conf.outsideNodes ∧ S = .outside w (conf.at l).holders) ∨
      (∃ sp, (l, sp) ∈ conf.modOutsideNodes ∧
        let ncList := if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l).noConfined else []
        ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ [] ∨ ncList ≠ [] ∨ (conf.at l).publicSpines ≠ []) ∧
        S = .modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l) ncList (conf.at l).publicSpines) ∨
      (∃ fr, (l, fr) ∈ conf.callFrameNodes ∧
        S = .modSpec (CallEffects.EffectSpec.ofFootprint fr) []) := by
  simp only [SinglePass.framedAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', Ss'⟩, hfind, hSs⟩ := h
  simp only at hSs
  subst hSs
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : l' = l := by
    have := List.find?_some hfind
    simpa only [beq_iff_eq] using this
  subst heq
  simp only [LocalConfinement.Table.framedFull, List.mem_filterMap] at hmem
  obtain ⟨l₀, _, hpair⟩ := hmem
  split at hpair
  · cases hpair
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    intro S hS
    simp only [LocalConfinement.Table.specsAtFull, List.mem_append, List.mem_filterMap, List.mem_filter, List.mem_map] at hS
    rcases hS with ((hs1 | hs2) | hs3) | hs4
    · split at hs1
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        simp only [List.mem_singleton] at hs1
        exact .inl ⟨hc.1, hs1⟩
      · cases hs1
    · obtain ⟨⟨l₁, w⟩, ⟨hm_out, hbeq⟩, hopt⟩ := hs2
      have hl1 : l₁ = l₀ := by simpa using hbeq
      subst hl1
      split at hopt
      · cases hopt
      · simp only [Option.some.injEq] at hopt
        exact .inr (.inl ⟨w, hm_out, hopt.symm⟩)
    · obtain ⟨⟨l₁, sp⟩, ⟨hm_mod, hbeq⟩, hopt⟩ := hs3
      have hl1 : l₁ = l₀ := by simpa using hbeq
      subst hl1
      dsimp only at hopt
      by_cases hne_emp : ((conf.at l₁).publicSlots.isEmpty && (conf.directPathsAt l₁).isEmpty &&
          (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l₁).noConfined else []).isEmpty &&
          (conf.at l₁).publicSpines.isEmpty) = true
      · simp only [hne_emp, ↓reduceIte] at hopt; cases hopt
      · simp only [Bool.eq_false_iff.mpr hne_emp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopt
        have hne : (conf.at l₁).publicSlots ≠ [] ∨ conf.directPathsAt l₁ ≠ [] ∨
            (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l₁).noConfined else []) ≠ [] ∨
            (conf.at l₁).publicSpines ≠ [] := by
          by_cases hp : (conf.at l₁).publicSlots = []
          · by_cases hd : conf.directPathsAt l₁ = []
            · by_cases hn : (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l₁).noConfined else []) = []
              · right; right; right; intro hps; exact hne_emp (by rw [hp, hd, hn, hps]; rfl)
              · exact .inr (.inr (.inl hn))
            · exact .inr (.inl hd)
          · exact .inl hp
        exact .inr (.inr (.inl ⟨sp, hm_mod, hne, hopt.symm⟩))
    · obtain ⟨⟨l₁, fr⟩, ⟨hm_cf, hbeq⟩, rfl⟩ := hs4
      have hl1 : l₁ = l₀ := by simpa using hbeq
      subst hl1
      exact .inr (.inr (.inr ⟨fr, hm_cf, rfl⟩))

/-- `checkWalkConfinement` guarantees `checkStartConfinement`. -/
private theorem start_ok_of_walkConfinement {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w = true) :
    SinglePass.checkStartConfinement inputsLen start conf = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  exact h.1.1

/-- `checkStartConfinement` discharges `ConfinedAt` at `start` (empty `Priv`). -/
private theorem confinedAt_of_start {inputsLen start : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true) :
    LocalConfinement.ConfinedAt conf widthFn start ρ m₀ h := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true, List.isEmpty_iff] at hst
  obtain ⟨⟨⟨⟨⟨⟨ho, ha⟩, hs⟩, _⟩, _⟩, _⟩, _⟩ := hst
  refine ⟨fun _ => False, fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => LocalConfinement.allHeapNoPriv_empty h⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

/-- `checkStartConfinement` discharges `OldPublicAt` at `start` from `PublicEntryHolds`. -/
private theorem oldPublicAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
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

/-- `checkStartDirectPublic` discharges `DirectPublicAt` at `start` from `PublicEntryHolds`. -/
private theorem directPublicAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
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
    refine fun _ => ⟨hcl, fun x hx => ?_⟩
    have h1 := List.all_eq_true.mp hst.1 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- `checkStartDirectPublic` discharges `PublicSpinesAt` at `start` from `PublicEntryHolds`. -/
private theorem publicSpinesAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartDirectPublic inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    LocalConfinement.PublicSpinesAt conf start ρ W₀ := by
  simp only [SinglePass.checkStartDirectPublic] at hst
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at hst
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hst
    exact LocalConfinement.publicSpinesAt_empty hst.2
  | some mh =>
    rw [hm] at hst hpub
    simp only [Bool.and_eq_true] at hst
    obtain ⟨_, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok hpub
    intro x hx sp hlk
    have h1 := List.all_eq_true.mp hst.2 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    have hdx := hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)
    have hsp_old : ModuleOwnership.OldPublic W₀ h₀ sp := hdx.1 arraySpineKey sp (lookup_mem_pair hlk)
    exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hsp_old

/-- `checkStartNoConfined` discharges `NoConfinedAt` at `start` from `PublicEntryHolds`
when `conf.modHolders.isSome = true`. -/
private theorem noConfinedAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    conf.modHolders.isSome = true →
    LocalConfinement.NoConfinedAt (fun _ => False) conf start ρ W₀ h₀ := by
  intro hms
  simp only [SinglePass.checkStartNoConfined, Bool.and_eq_true] at hst
  have hst2 := hst.2
  cases hm : conf.modHolders with
  | none => rw [hm] at hms; cases hms
  | some mh =>
    rw [hm] at hst2 hpub
    obtain ⟨Cl, hcl, hdir⟩ := ModuleOwnership.ClosedPublic.of_entryPublic hok hpub
    refine fun _ _ => ⟨Cl, fun _ hf => False.elim hf, hcl, fun x hx => ?_⟩
    cases hnp : conf.preservesPublicParams with
    | none =>
      rw [hnp] at hst2
      have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hst2).2 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)
    | some p =>
      rcases p with ⟨np, nr⟩
      cases np with
      | zero =>
        rw [hnp] at hst2
        have h1 := List.all_eq_true.mp hst2 x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
        exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)
      | succ np' =>
        rw [hnp] at hst2
        have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hst2).2 x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
        exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- `checkStartNoConfined` discharges `NoConfinedAt Cl₀` at `start` when
`conf.preservesPublicParams = some (np, needRes)`, `Cl₀` covers parameter slots `< np`,
and `PublicEntryHolds` holds when `conf.modHolders = some mh`. -/
private theorem noConfinedAt_of_start_pub {k₀ inputsLen start np : Nat} {needRes : Bool}
    {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {Cl₀ : Nat → Prop}
    (hnp : conf.preservesPublicParams = some (np, needRes))
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀)
    (hcl₀ : ModuleOwnership.ClosedPublic W₀ h₀ Cl₀)
    (hargs : ∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (ρ i)) :
    LocalConfinement.NoConfinedAt Cl₀ conf start ρ W₀ h₀ := by
  cases np with
  | zero =>
    simp only [SinglePass.checkStartNoConfined, hnp, Bool.and_eq_true] at hst
    cases hm : conf.modHolders with
    | none =>
      rw [hm] at hst
      refine fun _ _ => ⟨Cl₀, fun _ h => h, hcl₀, fun x hx => ?_⟩
      rw [List.isEmpty_iff.mp hst.2] at hx
      cases hx
    | some mh =>
      rw [hm] at hst hpub
      have hall := List.all_eq_true.mp hst.2
      obtain ⟨Clp, hclp, hdirp⟩ := ModuleOwnership.ClosedPublic.of_entryPublic hok hpub
      refine fun _ _ => ⟨fun l => Cl₀ l ∨ Clp l, fun _ h => Or.inl h,
        ModuleOwnership.ClosedPublic.union hcl₀ hclp, fun x hx => ?_⟩
      have h1 := hall x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact (hdirp x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)).mono (fun _ => Or.inr)
  | succ np' =>
    simp only [SinglePass.checkStartNoConfined, hnp, Bool.and_eq_true] at hst
    cases hm : conf.modHolders with
    | none =>
      rw [hm] at hst
      have hall := List.all_eq_true.mp hst.2.2
      refine fun _ _ => ⟨Cl₀, fun _ h => h, hcl₀, fun x hx => hargs x (decide_eq_true_eq.mp (hall x hx))⟩
    | some mh =>
      rw [hm] at hst hpub
      have hall := List.all_eq_true.mp hst.2.2
      obtain ⟨Clp, hclp, hdirp⟩ := ModuleOwnership.ClosedPublic.of_entryPublic hok hpub
      refine fun _ _ => ⟨fun l => Cl₀ l ∨ Clp l, fun _ h => Or.inl h,
        ModuleOwnership.ClosedPublic.union hcl₀ hclp, fun x hx => ?_⟩
      have h1 := hall x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact (hdirp x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)).mono (fun _ => Or.inr)

/-- `checkStartNoConfined` discharges `ModConfinedAt` at `start` from the entry
slot confinement assumption. -/
private theorem modConfinedAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hmc : ∀ i ∈ conf.modConfinedEntry, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (ρ i) → isConfined W₀ loc = true) :
    LocalConfinement.ModConfinedAt conf start ρ W₀ := by
  simp only [SinglePass.checkStartNoConfined, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hst
  intro x hx k loc hkl
  exact hmc x (hst.1.1.1 x hx).2 k loc hkl

private theorem modConfinedAt_of_start_empty {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hemp : conf.modConfinedEntry.isEmpty = true) :
    LocalConfinement.ModConfinedAt conf start ρ W₀ :=
  modConfinedAt_of_start hst fun i hi => by
    rw [List.isEmpty_iff.mp hemp] at hi; cases hi

private theorem modCellsAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hmc : ∀ i ∈ conf.modCellsEntry,
      ∀ {k' : Nat} (hk' : k' ≤ k₀) (W' : WorldT k') (h' : Heap),
        WExt (trunc k' hk' W₀) W' → HeapOk k' W' h' →
        ∃ loc, (Footprints.fieldsOf (ρ i)).lookup (PropKey.str "value") = some loc ∧
          ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u) :
    LocalConfinement.ModCellsAt conf start ρ W₀ := by
  simp only [SinglePass.checkStartNoConfined, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hst
  intro x hx k' hk' W' h' hw' hok'
  exact hmc x (hst.1.1.2 x hx).2 hk' W' h' hw' hok'

private theorem modCellsAt_of_start_empty {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hemp : conf.modConfinedEntry.isEmpty = true) :
    LocalConfinement.ModCellsAt conf start ρ W₀ := by
  have hce : conf.modCellsEntry.isEmpty = true := by
    simp only [SinglePass.checkStartNoConfined, hemp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hst
    exact hst.1.2
  exact modCellsAt_of_start hst fun i hi => by
    rw [List.isEmpty_iff.mp hce] at hi; cases hi

private theorem modClosureAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true)
    (hmcl : ∀ i ∈ conf.modClosureEntry, ModuleOwnership.ConfinedClosure h₀.length W₀ (ρ i)) :
    LocalConfinement.ModClosureAt conf start ρ W₀ h₀ := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hst
  intro x hx k h1 h2 u args h1le _ hst' hv loc hlt hnc
  exact ((hmcl x (hst.1.2 x hx).2).2 k h1 h2 .undef args u h1le hst' hv).2 loc hlt hnc

/-- `checkStartNoPrivLeak` discharges `NoPrivLeakAt` at `start` when
`conf.noPrivLeakParams = some nArgs` and capture slots `nArgs .. inputs.length - 1`
have `NoPrivRef Priv`. -/
private theorem noPrivLeakAt_of_start {start nArgs : Nat} {G : NormalGraph ι}
    {inputs : List (Ty ι)} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {ρ : Env} {s : IndexedHeap} {Priv : Nat → Prop}
    (hnpl : conf.noPrivLeakParams = some nArgs)
    (hst : SinglePass.checkStartNoPrivLeak G inputs start conf = true)
    (hws : widthFn start = inputs.length)
    (he : EnvOk G inputs ρ s.n s.W)
    (hlt : ∀ loc, Priv loc → loc < s.h.length)
    (hcl : CallEffects.ClosedOutRef s.h Priv)
    (hcaps : ∀ i, nArgs ≤ i → i < inputs.length → CallEffects.NoPrivRef Priv (ρ i)) :
    LocalConfinement.NoPrivLeakAt conf widthFn start ρ s.h Priv := by
  intro _
  simp only [SinglePass.checkStartNoPrivLeak, hnpl, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem] at hst
  refine ⟨hlt, (LocalConfinement.closedOutRef_iff_closedOut (heapVals_of_indexed s)).mp hcl, ?_⟩
  intro y hy hnm
  rw [hws] at hy
  by_cases hyn : y < nArgs
  · rcases hst.2 y hyn with hm | hin
    · exact absurd hm hnm
    · have hty := he.2 y (inputs[y]'hy) (List.getElem?_eq_getElem hy)
      have hgd : inputs.getD y [] = inputs[y]'hy := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy]
      rw [hgd] at hin
      exact Confinement.NoPriv.of_inert (LocalConfinement.inertTy_sound hin hty)
  · have hval : isVal (ρ y) = true := (meaning_value (he.2 y (inputs[y]'hy) (List.getElem?_eq_getElem hy))).1
    exact (LocalConfinement.noPrivRef_iff_noPriv hval).mp (hcaps y (Nat.le_of_not_lt hyn) hy)

/-- `checkWalkConfinement` gives `claims[l]? = some cl` and `LocalConfinement.checkNode = true`
for every visited label whose `P[l]?` and recorded `stepped` are known. -/
private theorem checkNode_of_walkConfinement {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    ∃ cl, claims[l]? = some cl ∧
      LocalConfinement.checkNode G I codes sums claims conf l node cl st.stepK st.stepDeriv none false st.stepEffect = true := by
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
    exact ⟨cl, rfl, (LocalConfinement.checkNodeFast_eq G I codes sums claims conf l node cl st.stepK st.stepDeriv none false st.stepEffect).symm.trans hall⟩

end Helpers

section ConfinedWalk
variable {ι : Type} [Labels ι]

/-- Node assertion with the walk's mark, entry heap lower bound, role
preservation from `W₀`, local confinement invariant, and entry-old public
closure (`OldPublicAt`). -/
def confinedPreA {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat)
    (Cl₀_pred : (Nat → Prop) → Prop := fun _ => False) (requireNc : Bool := false)
    (Priv_pred : (Nat → Prop) → Prop := fun _ => False) (requireNpl : Bool := false) : Nat → Assertion :=
  fun l ρ m s =>
    marked (passPreA G w startNames ε ctx stated) l ρ m s ∧
    ε.heap.length ≤ s.h.length ∧
    WBelow W₀ s ∧
    (∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc) ∧
    LocalConfinement.ConfinedAt conf widthFn l ρ ε.heap.length s.h ∧
    LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h ∧
    LocalConfinement.DirectPublicAt conf l ρ W₀ ε.heap ∧
    (conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true → LocalConfinement.NoConfinedAt (fun _ => False) conf l ρ s.W s.h) ∧
    (requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ → LocalConfinement.NoConfinedAt Cl₀ conf l ρ s.W s.h) ∧
    ((conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) →
      LocalConfinement.ModConfinedAt conf l ρ s.W ∧ LocalConfinement.ModCellsAt conf l ρ s.W) ∧
    LocalConfinement.PublicSpinesAt conf l ρ s.W ∧
    LocalConfinement.ModClosureAt conf l ρ s.W s.h ∧
    (requireNpl = true → ∀ Priv, Priv_pred Priv → LocalConfinement.NoPrivLeakAt conf widthFn l ρ s.h Priv)

/-- Node assertion adding regional field stability (`StableNow`) on top of
`confinedPreA`. -/
def confinedPreU {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat) (fields : List (Nat × String)) (h₀ : Heap)
    (Cl₀_pred : (Nat → Prop) → Prop := fun _ => False) (requireNc : Bool := false) :
    Nat → Assertion :=
  fun l ρ m s =>
    confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc (fun _ => False) false l ρ m s ∧
    GraphCode.ArgumentPathTracking.StableNow fields ε.env h₀ s.W

private theorem safe_steps_val_pos {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t → isVal t' = true →
    ∃ (m : Nat) (_ : 0 < m) (hm : m ≤ n) (U : WorldT m),
      WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t' ∧ T m U t'
  | 0, 0, _, _, _, _, _, hlt, _, _, _, _, _ => by omega
  | 0, n + 1, W, _, _, _, _, _, hadm, hok, .refl, hs, hv => by
    obtain ⟨href, hstep⟩ := hs
    rcases hstep with (⟨_, hT⟩ | hth) | ⟨_, _, _, _, _, step', _, _⟩
    · exact ⟨n + 1, Nat.zero_lt_succ _, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, href, hT⟩
    · exact absurd hv (by simp [hth.not_val])
    · exact absurd step' (value_no_step hv)
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs, hv => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv0)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hpos, hm, U, hU, hadmU, hokU, htr, hT⟩ :=
        safe_steps_val_pos (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs' hv
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hpos, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr, hT⟩

private theorem roles_transfer {k₀ : Nat} {W₀ : WorldT k₀} {m₀ : Nat} {s s' : IndexedHeap}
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

omit [Labels ι] in
theorem confinedPreU_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {fields : List (Nat × String)} {h₀ : Heap} {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool} {m : Nat} :
    AdminClosed (confinedPreU G w startNames W₀ ε ctx stated conf widthFn fields h₀ Cl₀_pred requireNc) m := by
  intro l ρ s s' ha hh ⟨⟨hmk, hlen, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc, hps, hmcl, hnpl⟩, hst⟩
  have hpu := passPreU_adminClosed (G := G) (w := w) (startNames := startNames) (ε := ε)
    (ctx := ctx) (stated := stated) (fields := fields) (h₀ := h₀) (m := m) l ρ s s' ha hh ⟨hmk, hst⟩
  exact ⟨⟨hpu.1, hh ▸ hlen, wBelow_transfer ha hwb, roles_transfer ha hlen hroles, hh ▸ hcf, hh ▸ hold, hdir,
    fun hms hme => LocalConfinement.noConfinedAt_transfer ha hh (hncMod hms hme),
    fun hreq Cl₀ hCl₀ => LocalConfinement.noConfinedAt_transfer ha hh (hncPub hreq Cl₀ hCl₀),
    fun hor => ⟨LocalConfinement.modConfinedAt_transfer ha (hmc hor).1, LocalConfinement.modCellsAt_transfer ha (hmc hor).2⟩,
    LocalConfinement.publicSpinesAt_transfer ha hh hps,
    LocalConfinement.modClosureAt_transfer ha hh hmcl,
    fun hreqP Priv hP => hh ▸ hnpl hreqP Priv hP⟩, hpu.2⟩

omit [Labels ι] in
theorem confinedPreA_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool}
    {Priv_pred : (Nat → Prop) → Prop} {requireNpl : Bool} {m : Nat} :
    AdminClosed (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc Priv_pred requireNpl) m := by
  intro l ρ s s' ha hh ⟨hmk, hlen, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc, hps, hmcl, hnpl⟩
  have hpu := passPreU_adminClosed (G := G) (w := w) (startNames := startNames) (ε := ε)
    (ctx := ctx) (stated := stated) (fields := []) (h₀ := s.h) (m := m) l ρ s s' ha hh
    ⟨hmk, fun _ hp => by simp at hp, fun _ hl => Footprints.HeapOk.isSpineCell_role s.ok hl⟩
  exact ⟨hpu.1, hh ▸ hlen, wBelow_transfer ha hwb, roles_transfer ha hlen hroles, hh ▸ hcf, hh ▸ hold, hdir,
    fun hms hme => LocalConfinement.noConfinedAt_transfer ha hh (hncMod hms hme),
    fun hreq Cl₀ hCl₀ => LocalConfinement.noConfinedAt_transfer ha hh (hncPub hreq Cl₀ hCl₀),
    fun hor => ⟨LocalConfinement.modConfinedAt_transfer ha (hmc hor).1, LocalConfinement.modCellsAt_transfer ha (hmc hor).2⟩,
    LocalConfinement.publicSpinesAt_transfer ha hh hps,
    LocalConfinement.modClosureAt_transfer ha hh hmcl,
    fun hreqP Priv hP => hh ▸ hnpl hreqP Priv hP⟩

/-! ### Core checked-nodes proof for confined walks (`NodesCheckedStep`) -/

/-- Core checked-nodes proof for confined walks, delivering world-indexed return
postcondition `Qret` (used for ordinary `NodesChecked`, `PreservesClosedPublic`,
and `EffectSpecCheck`'s `PlainFresh*` via `NodesCheckedStep`). -/
private theorem nodesChecked_confined_core {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam}
    {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool}
    (Priv_pred : (Nat → Prop) → Prop := fun _ => False) (requireNpl : Bool := false) {m : Nat}
    (hreq_ok : requireNc = true → conf.preservesPublicParams.isSome = true)
    (hreqNpl_ok : requireNpl = true → conf.noPrivLeakParams.isSome = true)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (htb0 : requireNpl = true → ∀ node ∈ P, Confinement.TmRefsBelow 0 node.expression)
    (nodeAt : ∀ l, w.visited l → NodeChecked G images codes pc P w startNames ctx l false (conf.at l).ownedArr)
    (hacc : ∀ l (hl : w.visited l),
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l (nodeAt l hl).node (nodeAt l hl).c
          (nodeAt l hl).entry (nodeAt l hl).st ys
          (framedK (ε := ε) (HeapExpressionRules.framedReadContext G (nodeAt l hl).c.context) (HeapExpressionRules.directTypeSpineQuery G (nodeAt l hl).c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l (nodeAt l hl).st.stepK) ∧
        claims[l]? = some (nodeAt l hl).c ∧
        LocalConfinement.checkNode G images_c codes sums claims conf l (nodeAt l hl).node (nodeAt l hl).c (nodeAt l hl).st.stepK (nodeAt l hl).st.stepDeriv none false (nodeAt l hl).st.stepEffect = true) :
    NodesCheckedStep P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) Cl₀_pred requireNc Priv_pred requireNpl)
      (excOf G) Tres
      (fun _ V h' v =>
        (requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
          ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
            ModuleOwnership.ClosedPublic V h' Cl' ∧
            ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v)) ∧
        (requireNpl = true → ∀ Priv, Priv_pred Priv →
          CallEffects.ClosedOutRef h' Priv))
      (fun l _ _ s' v => ∀ (hl : w.visited l),
        StepPlainFresh G images_c codes sums (nodeAt l hl).c (nodeAt l hl).node
          (nodeAt l hl).st.stepK (nodeAt l hl).st.stepDeriv s'.W s'.h v) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, hm⟩, hm₀, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc, hps, hmcl, hnpl⟩
  have hl_vis : w.visited l := hp.1.1.1
  let na := nodeAt l hl_vis
  obtain ⟨ys, hY, hcl, hchk⟩ := hacc l hl_vis
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl, na]
  refine ⟨na.node, na.hP, fun hr hρ => ?_⟩
  have hclean_l : ∀ x ∈ (conf.at l).ownedArr, Footprints.NoNonIndexOwnFields (ρ x) := by
    obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hcf; exact fun x hx => (hoa x hx).2.2
  obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts_clean na.hstep hS na.wf na.below na.width he hcodes na.sums hclean_l
  have hjY := hY.judged ρ s _ _ hS he hkS (hparts.1 hr hρ)
  obtain ⟨Extra, hjEx, hExtra⟩ : ∃ Extra : Fam,
      SafePostExc (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u)
        (fun h' v => cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h')
        (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
      (∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
        (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v) →
        (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ Extra (s'.n + 1) U v) →
        ((LocalConfinement.noConfinedPlainAlloc G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect = true ∨
            LocalConfinement.noConfinedBoundedWrite G images_c na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect = true) →
          ProgramTyping.PlainNew s.h.length s'.W) ∧
        (LocalConfinement.noConfinedCallPreserves G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
            ModuleOwnership.PreservesClosedPublic s.W s.h
              (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
              (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad)
              s'.W s'.h v) ∧
        (LocalConfinement.noConfinedCallPreservesHeap G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv = true →
          ModuleOwnership.PreservesClosedPublicHeap s.W s.h s'.W s'.h) ∧
        (LocalConfinement.callReturnsPublic G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv = true →
          ModuleOwnership.PublicValue s'.W s'.h v) ∧
        (LocalConfinement.publicSpinesFreshArr G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv = true →
          ProgramTyping.PlainNew s.h.length s'.W) ∧
        StepPlainFresh G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv s'.W s'.h v) := by
    by_cases hpa : (LocalConfinement.noConfinedPlainAlloc G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect ||
        LocalConfinement.noConfinedBoundedWrite G images_c na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect ||
        LocalConfinement.publicSpinesFreshArr G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv) = true
    · have ⟨hsafe, hye, hnotCall⟩ :
          Safe (excOf G) (fun j U u => meaning G na.c.type j U u ∧ ProgramTyping.PlainNew s.h.length U)
            s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧ ys = [] ∧
            (match na.node.expression with | .invoke .. | .construct .. => false | _ => true) = true := by
        simp only [Bool.or_eq_true] at hpa
        rcases hpa with (hpa | hbw) | hpsfa
        · have hpa' := hpa
          simp only [LocalConfinement.noConfinedPlainAlloc, Bool.and_eq_true] at hpa'
          have hhead := hpa'.1.1
          have hpin := hpa'.1.2
          have hnc : (match na.node.expression with | .invoke .. | .construct .. => false | _ => true) = true := by
            cases hex : na.node.expression <;> rw [hex] at hhead <;> simp [LocalConfinement.isPlainAllocHead] at hhead ⊢
          cases hsd : na.st.stepDeriv with
          | none =>
            rw [hsd] at hpa'
            cases hse : na.st.stepEffect with
            | none => rw [hse] at hpa'; cases hpa'.2
            | some eff =>
              rw [hse] at hpa'
              cases eff with
              | boundedWrite a i v sub =>
                refine ⟨IndexWrites.boundedWrite_sound_plain hpa'.2 he hkS s.adm s.ok hr,
                  hY.yieldsEmpty ⟨
                    (by cases hex : na.node.expression <;> rw [hex] at hhead <;> simp [LocalConfinement.isPlainAllocHead] at hhead ⊢),
                    Or.inl (by rw [hsd]; rfl)⟩, hnc⟩
              | _ => cases hpa'.2
          | some d =>
            simp only [hsd, Bool.and_eq_true] at hpa'
            obtain ⟨⟨_, _⟩, ⟨⟨⟨hty_eq, htm_eq⟩, href_ctx⟩, hchk_tree⟩⟩ := hpa'
            have hty : (ProgramCertificates.claim d).type = na.c.type := beq_iff_eq.mp hty_eq
            have htm : (ProgramCertificates.claim d).term = na.node.expression := beq_iff_eq.mp htm_eq
            have hye : ys = [] := hY.yieldsEmpty ⟨
              (by cases hex : na.node.expression <;> rw [hex] at hhead <;> simp [LocalConfinement.isPlainAllocHead] at hhead ⊢),
              Or.inl (by
                rw [hsd]; simp only [Option.bind_some]
                cases d with
                | node jd rd psd =>
                  cases rd <;> try rfl
                  simp only [PromiseCalls.promiseOf]
                  split
                  · simp only [ProgramCertificates.claim] at htm
                    cases hex : na.node.expression <;> rw [htm, hex] <;> simp
                    rw [hex] at hhead; simp [LocalConfinement.isPlainAllocHead] at hhead
                  · rfl)⟩
            have htyd := ProgramCertificates.checkTreeUsing_sound d hchk_tree hcodes hsums
            have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
              PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
            have hsafe := ProgramTyping.HasTyUsing.sound_plainAlloc htyd
              (htm ▸ LocalConfinement.plainAllocInNc_isPlainAllocTerm hpin) hed s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsafe
            exact ⟨hsafe, hye, hnc⟩
        · have hbw' := hbw
          simp only [LocalConfinement.noConfinedBoundedWrite, Bool.and_eq_true, Option.isNone_iff_eq_none] at hbw'
          obtain ⟨hderivNone, hbw'⟩ := hbw'
          cases hse : na.st.stepEffect with
          | none => rw [hse] at hbw'; cases hbw'
          | some eff =>
            rw [hse] at hbw'
            cases eff with
            | boundedWrite a' i' v' sub =>
              simp only [Bool.and_eq_true] at hbw'
              have hcb := hbw'.2
              have hcb' := hcb
              simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq] at hcb'
              have hex_eq := IndexWrites.boundedSlots_eq hcb'.1.1.1.1
              have hye : ys = [] := hY.yieldsEmpty ⟨by rw [hex_eq], Or.inr (Or.inr (by change (match na.node.expression with | .invoke .. => false | _ => true) = true; rw [hex_eq]))⟩
              exact ⟨IndexWrites.boundedWrite_sound_plain hcb he hkS s.adm s.ok hr, hye, by rw [hex_eq]⟩
            | _ => cases hbw'
        · have hfa' := hpsfa
          simp only [LocalConfinement.publicSpinesFreshArr, Bool.and_eq_true] at hfa'
          have hlit := hfa'.1
          have hnc : (match na.node.expression with | .invoke .. | .construct .. => false | _ => true) = true := by
            cases hex : na.node.expression <;> rw [hex] at hlit <;> simp [LocalConfinement.isFreshPlainArrLit] at hlit ⊢
          cases hsd : na.st.stepDeriv with
          | none => rw [hsd] at hfa'; cases hfa'.2
          | some d =>
            simp only [hsd, Bool.and_eq_true] at hfa'
            obtain ⟨_, ⟨⟨⟨hty_eq, htm_eq⟩, href_ctx⟩, hchk_tree⟩⟩ := hfa'
            have hty : (ProgramCertificates.claim d).type = na.c.type := beq_iff_eq.mp hty_eq
            have htm : (ProgramCertificates.claim d).term = na.node.expression := beq_iff_eq.mp htm_eq
            have hye : ys = [] := hY.yieldsEmpty ⟨
              (by cases hex : na.node.expression <;> rw [hex] at hlit <;> simp [LocalConfinement.isFreshPlainArrLit] at hlit ⊢),
              Or.inl (by
                rw [hsd]; simp only [Option.bind_some]
                cases d with
                | node jd rd psd =>
                  cases rd <;> try rfl
                  simp only [PromiseCalls.promiseOf]
                  split
                  · simp only [ProgramCertificates.claim] at htm
                    cases hex : na.node.expression <;> rw [htm, hex] <;> simp
                    rw [hex] at hlit; simp [LocalConfinement.isFreshPlainArrLit] at hlit
                  · rfl)⟩
            have htyd := ProgramCertificates.checkTreeUsing_sound d hchk_tree hcodes hsums
            have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
              PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
            have hsafe := ProgramTyping.HasTyUsing.sound_plainAlloc htyd
              (htm ▸ LocalConfinement.isFreshPlainArrLit_isPlainAllocTerm hlit) hed s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsafe
            exact ⟨hsafe, hye, hnc⟩
      refine ⟨fun _ U _ => ProgramTyping.PlainNew s.h.length U, ?_, ?_⟩
      · have hs' : SafePost (excOf G)
            (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ ProgramTyping.PlainNew s.h.length U)
            (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
          HeapObservations.consequence
            (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hye]; intro _ h; cases h⟩, h2⟩)
            (fun _ _ _ => trivial) (HeapObservations.of_safe hsafe)
        exact SafePostExc.conj_post hjY hs'
      · intro s' v _ hv ⟨k, _, hsteps⟩ ⟨U, hU, hpn⟩
        have hpn' : ProgramTyping.PlainNew s.h.length s'.W :=
          fun loc hloc r hr' => hpn loc hloc r (by rw [← hU, roleAt_trunc] at hr'; exact hr')
        refine ⟨fun _ => hpn',
          (fun hcp => by
            simp only [LocalConfinement.noConfinedCallPreserves, Bool.and_eq_true] at hcp
            cases hex : na.node.expression <;> rw [hex] at hnotCall hcp <;> simp at hnotCall hcp),
          (fun hcph => by
            simp only [LocalConfinement.noConfinedCallPreservesHeap, Bool.and_eq_true] at hcph
            cases hex : na.node.expression <;> rw [hex] at hnotCall hcph <;> simp at hnotCall hcph),
          (fun hpr => by
            simp only [LocalConfinement.callReturnsPublic, Bool.and_eq_true] at hpr
            cases hex : na.node.expression <;> rw [hex] at hnotCall hpr <;> simp at hnotCall hpr),
          fun _ => hpn',
          ⟨fun hpo => plainOwnAlloc_of_plainNew hpo hpn' hsteps hv,
           fun d eff _ hdc _ _ hse _ => by
             simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdc
             have hch : (match na.node.expression with | .invoke .. | .construct .. => true | _ => false) = true :=
               hdc.1.1 ▸ selectedEffect_is_call (k := na.st.stepK) d hse hdc.2
             cases hex : na.node.expression <;> rw [hex] at hnotCall hch <;> simp at hnotCall hch⟩⟩
    · by_cases hcpOrPr : (LocalConfinement.noConfinedCallPreserves G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) ||
          LocalConfinement.noConfinedCallPreservesHeap G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv ||
          LocalConfinement.callReturnsPublic G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv ||
          isPlainFreshCall G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv) = true
      · have hcomm : (match na.node.expression with | .invoke .. | .construct .. => true | _ => false) = true ∧
            ∃ d, na.st.stepDeriv = some d ∧ (ProgramCertificates.claim d).type == na.c.type ∧
              LocalConfinement.derivChecked G images_c codes sums na.c na.node na.st.stepK d = true ∧
              ExpressionEffects.selectedOperands d = true ∧ (PromiseCalls.promiseOf G d).isNone = true ∧
              ∃ eff, ExpressionEffects.selectedEffect d = some eff := by
          simp only [Bool.or_eq_true] at hcpOrPr
          rcases hcpOrPr with ((hcp | hcph) | hpr) | hpfc
          · simp only [LocalConfinement.noConfinedCallPreserves, Bool.and_eq_true] at hcp
            cases hsd : na.st.stepDeriv with
            | none => rw [hsd] at hcp; cases hcp.2
            | some d =>
              simp only [hsd] at hcp
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp only [hse] at hcp; simp at hcp
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hcp
                exact ⟨hcp.1, d, rfl, hcp.2.1.1.1.1, hcp.2.1.1.1.2, hcp.2.1.1.2, hcp.2.1.2, eff, hse⟩
          · simp only [LocalConfinement.noConfinedCallPreservesHeap, Bool.and_eq_true] at hcph
            cases hsd : na.st.stepDeriv with
            | none => rw [hsd] at hcph; cases hcph.2
            | some d =>
              simp only [hsd] at hcph
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp only [hse] at hcph; simp at hcph
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hcph
                exact ⟨hcph.1, d, rfl, hcph.2.1.1.1.1, hcph.2.1.1.1.2, hcph.2.1.1.2, hcph.2.1.2, eff, hse⟩
          · simp only [LocalConfinement.callReturnsPublic, Bool.and_eq_true] at hpr
            cases hsd : na.st.stepDeriv with
            | none => rw [hsd] at hpr; cases hpr.2
            | some d =>
              simp only [hsd] at hpr
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp only [hse] at hpr; simp at hpr
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hpr
                exact ⟨hpr.1, d, rfl, hpr.2.1.1.1.1, hpr.2.1.1.1.2, hpr.2.1.1.2, hpr.2.1.2, eff, hse⟩
          · cases hsd : na.st.stepDeriv with
            | none => simp [isPlainFreshCall, hsd] at hpfc
            | some d =>
              simp only [isPlainFreshCall, hsd] at hpfc
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp [hse] at hpfc
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hpfc
                have hdrv_p := hpfc.1.1.1.2
                simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdrv_p
                have hch := hdrv_p.1.1 ▸ selectedEffect_is_call (k := na.st.stepK) d hse hdrv_p.2
                exact ⟨hch, d, rfl, hpfc.1.1.1.1, hpfc.1.1.1.2, hpfc.1.1.2, hpfc.1.2, eff, hse⟩
        obtain ⟨hcall_head, d, hsd, hty_eq, hdrv, hsel_op, hprom, eff, hse⟩ := hcomm
        have hty : (ProgramCertificates.claim d).type = na.c.type := beq_iff_eq.mp hty_eq
        simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdrv
        obtain ⟨⟨htm, href_ctx⟩, htree_or_req⟩ := hdrv
        have hye : ys = [] := hY.yieldsEmpty ⟨by
            cases hex : na.node.expression <;> rw [hex] at hcall_head <;> simp at hcall_head ⊢,
          .inl (by rw [hsd]; simpa using hprom)⟩
        have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
          PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
        obtain ⟨pad, hpad, hv_call⟩ : ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
            SafePostExcV (excOf G) (meaning G na.c.type)
              (eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
                (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
              (eff.heldExc (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
                (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
              s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
          rcases htree_or_req with hchk_t | hreq_t
          · obtain ⟨pad, hpad, _, hsV⟩ := ExpressionEffects.selected_exits_sound d hchk_t hsel_op hse hcodes hsums hed s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsV
            exact ⟨pad, hpad, hsV⟩
          · obtain ⟨eff', hse', hrun_req⟩ := PromiseCalls.requiresTree_exits_sound hcodes hsums d hreq_t
            rw [hse] at hse'; cases hse'
            obtain ⟨pad, hpad, hsV⟩ := hrun_req hed hkS s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsV
            exact ⟨pad, hpad, hsV⟩
        let Qcall := eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
          (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h
        refine ⟨fun j U u => ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
            0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u, ?_, ?_⟩
        · have hs' : SafePost (excOf G)
              (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧
                ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
                  0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u)
              (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
            HeapObservations.consequence
              (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hye]; intro _ h; cases h⟩, h2⟩)
              (fun _ _ _ => trivial) (safePostExcV_into_result_ok s.adm s.ok hv_call)
          exact SafePostExc.conj_post hjY hs'
        · intro s' v _ hv ⟨k, _, hst⟩ ⟨U, hU, hQ⟩
          obtain ⟨hposU, hadmU, hokU, s₀, ⟨hs₀_h, hs₀_le, hs₀_wx⟩, hexitW⟩ := hQ s'.h hv ⟨k, hst⟩
          let s₁ : IndexedHeap := ⟨s'.n + 1, U, s'.h, hposU, hadmU, hokU⟩
          have hexit := hexitW s₀.pos s₀.adm s₀.ok hposU hadmU hokU
          refine ⟨fun hpa2 => absurd (by simp [hpa2]) hpa, fun hcp => ?_, fun hcph => ?_, fun hpr => ?_, fun hpsfa => absurd (by simp [hpsfa]) hpa, ?_⟩
          · have hpcp_eff : eff.preservesClosedPublic = true := by
              simp only [LocalConfinement.noConfinedCallPreserves, hsd, hse, Bool.and_eq_true] at hcp
              exact hcp.2.2.1
            have hpcpU := hexit.2.2.1 rfl hpcp_eff
            refine ⟨pad, hpad, fun Cl hcl hrc hargs => ?_⟩
            have hcl₀ : ModuleOwnership.ClosedPublic s₀.W s₀.h Cl := by
              rw [hs₀_h]
              exact ⟨fun loc hloc =>
                  let ⟨r, hr', ho⟩ := hcl.1 loc hloc
                  ⟨r, WExt_roleAt hs₀_wx (by simp [roleAt_trunc, hr']), ho⟩,
                hcl.2.1, hcl.2.2⟩
            obtain ⟨Cl', hsub, hcl', hdv⟩ := hpcpU Cl hcl₀ hrc hargs
            exact ⟨Cl', hsub, hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl', hdv⟩
          · have hpcph_eff : eff.preservesClosedPublicHeap = true := by
              simp only [LocalConfinement.noConfinedCallPreservesHeap, hsd, hse, Bool.and_eq_true] at hcph
              exact hcph.2.2
            have hpcphU := hexit.2.2.2.2.1 rfl hpcph_eff
            intro Cl hcl
            have hcl₀ : ModuleOwnership.ClosedPublic s₀.W s₀.h Cl := by
              rw [hs₀_h]
              exact ⟨fun loc hloc =>
                  let ⟨r, hr', ho⟩ := hcl.1 loc hloc
                  ⟨r, WExt_roleAt hs₀_wx (by simp [roleAt_trunc, hr']), ho⟩,
                hcl.2.1, hcl.2.2⟩
            obtain ⟨Cl', hsub, hcl'⟩ := hpcphU Cl hcl₀
            exact ⟨Cl', hsub, hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl'⟩
          · simp only [LocalConfinement.callReturnsPublic, hsd, hse, Bool.and_eq_true, Bool.or_eq_true] at hpr
            rcases hpr.2.2 with hpr_eff | ⟨hpcp_eff, hop⟩
            · obtain ⟨Cl', hcl', hdv⟩ := hexit.2.2.2.1 rfl hpr_eff
              exact ⟨Cl', hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl', hdv⟩
            · have hpcpU := hexit.2.2.1 rfl hpcp_eff
              have hcl₀ : ModuleOwnership.ClosedPublic s₀.W s₀.h (fun _ => False) :=
                ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
              have hval_lt : ∀ i, i < na.c.context.length → isVal (ρ i) = true := fun i hi => by
                obtain ⟨A, hA⟩ : ∃ A, na.c.context[i]? = some A := ⟨na.c.context[i], List.getElem?_eq_getElem hi⟩
                exact (meaning_value (he.2 i A hA)).1
              have hinert : ∀ i, i < na.c.context.length →
                  LocalConfinement.inertTy G (na.c.context.getD i []) = true →
                  ModuleOwnership.DirectIn (fun _ => False) (ρ i) := fun i hi hin => by
                have hA : na.c.context[i]? = some (na.c.context.getD i []) := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                exact ModuleOwnership.DirectIn.of_inert
                  (LocalConfinement.inertTy_sound hin (he.2 i _ hA))
              obtain ⟨hr_nc, hargs_nc⟩ := LocalConfinement.callOperandsInNc_directIn hpr.1 hop hval_lt hinert
              have hargs_pad : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad,
                  ModuleOwnership.DirectIn (fun _ => False) a := fun a ha => by
                rcases List.mem_append.mp ha with ha1 | ha2
                · exact hargs_nc a ha1
                · rw [hpad a ha2]; exact ModuleOwnership.DirectIn.of_undef
              obtain ⟨Cl', _, hcl', hdv⟩ := hpcpU (fun _ => False) hcl₀ hr_nc hargs_pad
              exact ⟨Cl', hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl', hdv⟩
          · refine ⟨fun hpo => by
                cases hex : na.node.expression <;> rw [hex] at hcall_head hpo <;> simp [ProgramTyping.isPlainOwnAlloc] at hcall_head hpo,
              fun d' eff' hsd' _ _ _ hse' hpf_eff => ?_⟩
            rw [hsd] at hsd'; cases hsd'
            rw [hse] at hse'; cases hse'
            exact plainFreshResult_of_exitPost (s₁ := s₁) (hm := Nat.le_succ s'.n) hU hpf_eff hexit
      · obtain ⟨ExtraPF, hjPF, hPF⟩ := stepExtra_plainFresh hS he hkS hcodes hsums hY.yieldsEmpty hjY hr
        refine ⟨ExtraPF, hjPF, fun s' v hadm hv hst hU => ⟨fun h => absurd (by simp [h]) hpa,
          fun h => absurd (by simp [h]) hcpOrPr,
          fun h => absurd (by simp [h]) hcpOrPr,
          fun h => absurd (by simp [h]) hcpOrPr,
          fun h => absurd (by simp [h]) hpa,
          hPF s' v hadm hv hst hU⟩⟩
  obtain ⟨hj, ho⟩ :
      SafePostExc (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u)
        (fun h' v => cn.Holds s.h h' ∧ (HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h' ∧
          ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v))
        (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
      NodeObligationsV (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc Priv_pred requireNpl) (excOf G) Tres
        (fun _ V h' v =>
          (requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
            ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
              ModuleOwnership.ClosedPublic V h' Cl' ∧
              ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v)) ∧
          (requireNpl = true → ∀ Priv, Priv_pred Priv →
            CallEffects.ClosedOutRef h' Priv))
        (fun _ _ _ _ => True)
        (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u) cn ce
        (fun h' v => HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h' ∧ ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v)
        (fun _ => True) ρ m s na.node.continuation na.node.handler := by
    obtain ⟨-, hn, hx⟩ := hparts
    refine ⟨SafePostExc.weaken (fun _ _ ⟨⟨hc, ho⟩, hk⟩ => ⟨hc, ho, hk⟩) (fun _ h => h) (safePostExc_trace_lt hjEx),
      ⟨fun _ _ _ _ _ hT _ _ => nodeShape_of na.hshape hT.1.1, ?_, ?_⟩⟩
    · intro s' v hact hv ⟨U, hU, ⟨hTv, hY_v⟩, hEx⟩ ⟨hout, k, hkn, hsteps⟩
      have hadm : Admissible s s' := hact.1
      have hT' : meaning G na.c.type s'.n s'.W v := by
        have := (meaning_adm G na.c.type).down_le (s'.n + 1) s'.n (Nat.le_succ _) U v hTv
        rwa [hU] at this
      have hy : PromiseCalls.YieldsOk G ys ρ s'.n s'.W v :=
        hY_v.transfer s'.n (Nat.le_succ _) s'.W (by rw [hU]; exact WExt_refl _)
      have hF := hn k s'.h v s' hsteps hv hact rfl hout
      have he' : EnvOk G (na.c.type :: na.c.context) (push v ρ) s'.n s'.W := (envOk_admissible hadm he).push hT'
      obtain ⟨hplain_s, hcall_s, hcallHeap_s, hpubRet_s, hplain_ps_s, _⟩ := hExtra s' v hadm hv ⟨k, hkn, hsteps⟩ ⟨U, hU, hEx⟩
      have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
      have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
        htbP na.node (List.mem_of_getElem? na.hP)
      obtain ⟨hfr, hout_cf, hexits_cf⟩ := LocalConfinement.checkNode_sound_normal hchk hcodes hsums hwl he he'
        hρ hρ' hkS hm₀ htb hcf hv hr hsteps hkn
      obtain ⟨_, hexits_old⟩ := LocalConfinement.checkNode_sound_oldPublic hchk hcodes hsums he he'
        hρ hρ' hkS hm₀ hroles hcf hold hmcl hv hr hsteps hkn
      obtain ⟨_, hexits_dir⟩ := LocalConfinement.checkNode_sound_directPublic hchk hcodes hsums hok₀ hwb.1 hwb.2 he he'
        hρ hρ' hkS hm₀ hroles hcf hold hdir hmcl hv hr hsteps hkn
      have hmod_cf := LocalConfinement.checkNode_sound_mod_nc hchk hcodes hsums hok₀ hwb.1 hwb.2 he
        hρ hkS hroles hcf hold hdir hncMod hps hmcl hv hr hsteps hkn
      have hcall_fr := LocalConfinement.checkNode_sound_callFrame hchk hcodes hsums he hρ hkS hv hr hsteps hkn
      have hexits_ps := LocalConfinement.checkNode_sound_publicSpines hchk hadm he hρ hps hv hsteps hplain_ps_s hpubRet_s
      have hexits_mc : ∀ (hor : conf.modConfinedEntry.isEmpty = true ∨ requireNc = true),
          ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W ∧
            LocalConfinement.ModCellsAt conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W :=
        fun hor t pushed hm =>
          ⟨LocalConfinement.checkNode_sound_modConfined hchk hadm he (hmc hor).1 hsteps t pushed hm,
           LocalConfinement.checkNode_sound_modCells hchk hadm he (hmc hor).2 hsteps t pushed hm⟩
      have hexits_nc_mod : ∀ (hms : conf.modHolders.isSome = true) (hme : conf.modConfinedEntry.isEmpty = true),
          ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h :=
        fun hms hme => (LocalConfinement.checkNode_sound_noConfined hchk hcodes hsums hadm he he'
          hkS (hncMod hms hme) (hmc (.inl hme)).1 (hmc (.inl hme)).2 hmcl hv hr hsteps hkn hplain_s hcall_s hcallHeap_s hpubRet_s (fun _ _ h => h)).1
      have hexits_nc_pub : ∀ (hreq : requireNc = true) (Cl₀ : Nat → Prop), Cl₀_pred Cl₀ →
          (∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h) ∧
          (conf.preservesPublicParams.isSome = true → na.node.continuation = .ret →
            ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
              ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
              ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v)) :=
        fun hreq Cl₀ hCl₀ => LocalConfinement.checkNode_sound_noConfined hchk hcodes hsums hadm he he'
          hkS (hncPub hreq Cl₀ hCl₀) (hmc (.inr hreq)).1 (hmc (.inr hreq)).2 hmcl hv hr hsteps hkn hplain_s hcall_s hcallHeap_s hpubRet_s
          (fun hnone _ _ => by
            have hs := hreq_ok hreq
            rw [Option.isNone_iff_eq_none.mp hnone] at hs; cases hs)
      have hexits_npl : ∀ (hreqP : requireNpl = true) (Priv : Nat → Prop), Priv_pred Priv →
          (∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.NoPrivLeakAt conf widthFn t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h Priv) ∧
          (na.node.continuation = .ret → Confinement.ClosedOut s'.h Priv) :=
        fun hreqP Priv hP => LocalConfinement.checkNode_sound_noPrivLeak hchk (hreqNpl_ok hreqP) hcodes hsums hwl he he'
          hρ hkS (htb0 hreqP na.node (List.mem_of_getElem? na.hP)) (hnpl hreqP Priv hP) hv hr hsteps hkn
      have hexits_mcl := LocalConfinement.checkNode_sound_modClosure hchk hadm he hmcl hsteps
      have hK : framedK (ε := ε) (HeapExpressionRules.framedReadContext G na.c.context)
          (HeapExpressionRules.directTypeSpineQuery G na.c.context)
          (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK (push v ρ) s'.h := by
        intro hFl
        unfold framedFOf at hFl
        cases hfa : SinglePass.framedAt conf.framedFull l with
        | none => rw [hfa] at hFl; cases hFl
        | some Ss =>
          have hsupp : ∀ S ∈ framedSOf conf.framedFull l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
            intro S hSmem
            simp only [framedSOf, hfa, Option.getD_some] at hSmem
            rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩ | ⟨fr, hmem_cf, rfl⟩
            · exact hfr hmem_fr
            · exact hout_cf w hmem_out na.st.stepK
            · exact hmod_cf sp hmem_mod hne
            · exact hcall_fr fr hmem_cf
          exact framedKept_holds (HeapExpressionRules.framedReadContext_holds he hρ hadm) hkS s.ok hρ hsupp
            (HeapExpressionRules.directTypeSpineQuery_sound_or_eq he s.ok hρ hsteps hkn)
      have hshape := nodeShape_of na.hshape (he'.2 0 _ rfl)
      have hm' : m ≤ s'.h.length := Nat.le_trans hm hadm.length_le
      have hm₀' : ε.heap.length ≤ s'.h.length := Nat.le_trans hm₀ hadm.length_le
      have hwb' := wBelow_transfer hadm hwb
      have hroles' := roles_transfer hadm hm₀ hroles
      by_cases hk : na.node.continuation = .ret
      · rw [hk]
        exact ⟨hY.ret hk ρ s' v hv hF hK he' hy,
          ⟨fun hreq Cl₀ hCl₀ => (hexits_nc_pub hreq Cl₀ hCl₀).2 (hreq_ok hreq) hk,
           fun hreqP Priv hP =>
             (LocalConfinement.closedOutRef_iff_closedOut (heapVals_of_indexed s')).mpr ((hexits_npl hreqP Priv hP).2 hk)⟩⟩
      · have hnt : NormalTarget (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc Priv_pred requireNpl) Tres (fun _ => True) ρ m s' v na.node.continuation :=
          normalTarget_of_exits
            (Fn := fun ρ' m' s'' => ρ' = push v ρ ∧ s'' = s' ∧
              (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l)
                  startNames ε ρ' m' s'' ∧
                PromiseCalls.YieldsOk G ys ρ s''.n s''.W (ρ' 0) ∧
                HeapKnowledge.Holds na.st.stepOut ε ρ' s''.h ∧
                ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s''.h (ρ' 0)) ∧
              framedK (ε := ε) (HeapExpressionRules.framedReadContext G na.c.context) (HeapExpressionRules.directTypeSpineQuery G na.c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK ρ' s''.h)
            (fun t p o q hmem => by
              intro s'' v'' hv'' ⟨hρeq, hseq, hF'', hK''⟩ he'' hobs
              have hv_eq : v'' = v := by
                have h0 := congrFun hρeq 0
                simpa [push] using h0
              subst hseq hv_eq
              have hed := hY.exits t p o q hmem ρ s hS he hkS hm hr s'' v'' hv''
                ⟨⟨hF''.1, hF''.2.1, hF''.2.2.1, .inl hF''.2.2.2⟩, hK''⟩ he'' hobs
              have hpa := passPreA_of_edgeAJ hT hheads hnear hed
              have hcf' := hexits_cf t p (mem_normalExits_of_exit hmem)
              have hold' := hexits_old t p (mem_normalExits_of_exit hmem)
              have hdir' := hexits_dir t p (mem_normalExits_of_exit hmem)
              have hncMod' : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
                  LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W s''.h :=
                fun hms hme => hexits_nc_mod hms hme t p (mem_normalExits_of_exit hmem)
              have hncPub' : requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
                  LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W s''.h :=
                fun hreq Cl₀ hCl₀ => (hexits_nc_pub hreq Cl₀ hCl₀).1 t p (mem_normalExits_of_exit hmem)
              have hmc' : (conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) →
                  LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W ∧
                  LocalConfinement.ModCellsAt conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W :=
                fun hor => hexits_mc hor t p (mem_normalExits_of_exit hmem)
              have hps' := hexits_ps t p (mem_normalExits_of_exit hmem)
              have hmcl' := hexits_mcl t p (mem_normalExits_of_exit hmem)
              have hnpl' : requireNpl = true → ∀ Priv, Priv_pred Priv →
                  LocalConfinement.NoPrivLeakAt conf widthFn t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.h Priv :=
                fun hreqP Priv hP => (hexits_npl hreqP Priv hP).1 t p (mem_normalExits_of_exit hmem)
              exact ⟨⟨hpa, hm'⟩, hm₀', hwb', hroles', hcf', hold', hdir', hncMod', hncPub', hmc', hps', hmcl', hnpl'⟩)
            (fun h => absurd h hk)
            (fun _ => trivial) s' v hv ⟨rfl, rfl, ⟨hF, hy, hout, ⟨k, hkn, hsteps⟩⟩, hK⟩ he' hshape
        cases hkc : na.node.continuation with
        | ret => exact absurd hkc hk
        | _ => rw [hkc] at hnt; exact hnt
    · intro s' e hact hsc ⟨U, hU, hΞ⟩ _
      have hadm : Admissible s s' := hact.1
      have hFe := hx s' hact
      have he' : EnvOk G na.c.context ρ s'.n s'.W := envOk_admissible hadm he
      have hΞ' : excOf G s'.n s'.W e := by
        have := (builtinExc_adm G _).down_le (s'.n + 1) s'.n (Nat.le_succ _) U e hΞ
        rwa [hU] at this
      cases hh : na.node.handler with
      | none => exact ⟨hΞ', trivial⟩
      | some t =>
        have hed := hY.handler t hh ρ s' e hFe he' hsc hΞ'
        have hpa := passPreA_of_edgeAJ hT hheads hnear hed
        have hcf' := LocalConfinement.checkNode_sound_handler hchk hh (m₀ := ε.heap.length) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hold' := LocalConfinement.checkNode_sound_oldPublic_handler hchk hh (W₀ := W₀) (h₀ := ε.heap) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hdir' := LocalConfinement.checkNode_sound_directPublic_handler hchk hh (W₀ := W₀) (h₀ := ε.heap)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hncMod' : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
            LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W s'.h :=
          fun _ _ => LocalConfinement.checkNode_sound_noConfined_handler hchk hh (W := s'.W) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hncPub' : requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
            LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W s'.h :=
          fun _ _ _ => LocalConfinement.checkNode_sound_noConfined_handler hchk hh (W := s'.W) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hmc' : (conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) →
            LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W ∧
            LocalConfinement.ModCellsAt conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W :=
          fun _ => ⟨LocalConfinement.checkNode_sound_modConfined_handler hchk hh (W := s'.W) (ρ := PointClaims.mapEnv t.mapping (push e ρ)),
            LocalConfinement.checkNode_sound_modCells_handler hchk hh (W := s'.W) (ρ := PointClaims.mapEnv t.mapping (push e ρ))⟩
        have hps' := LocalConfinement.checkNode_sound_publicSpines_handler hchk hh (W := s'.W)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hmcl' := LocalConfinement.checkNode_sound_modClosure_handler hchk hh (W := s'.W) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hnpl' : requireNpl = true → ∀ Priv, Priv_pred Priv →
            LocalConfinement.NoPrivLeakAt conf widthFn t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.h Priv :=
          fun hreqP _ _ => LocalConfinement.checkNode_sound_noPrivLeak_handler hchk (hreqNpl_ok hreqP) hh
        exact ⟨⟨hpa, Nat.le_trans hm hadm.length_le⟩, Nat.le_trans hm₀ hadm.length_le,
          wBelow_transfer hadm hwb, roles_transfer hadm hm₀ hroles, hcf', hold', hdir', hncMod', hncPub', hmc', hps', hmcl', hnpl'⟩
  exact ⟨_, _, cn, ce, _, _, hj, ho, fun s' v hact hv ⟨U, hU, _, hEx⟩ ⟨_, k, hkn, hsteps⟩ _ =>
    (hExtra s' v hact.1 hv ⟨k, hkn, hsteps⟩ ⟨U, hU, hEx⟩).2.2.2.2.2⟩

/-- **Every checked node delivers `confinedPreA`**, using `LocalConfinement.checkNode_sound_normal`,
`LocalConfinement.checkNode_sound_oldPublic`, `LocalConfinement.checkNode_sound_directPublic`,
and `LocalConfinement.checkNode_sound_handler` to discharge both `framedK` at framed nodes and
`ConfinedAt` / `OldPublicAt` / `DirectPublicAt` at every normal and exceptional exit. -/
theorem nodesChecked_confined {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam} {m : Nat}
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (nodeAt : ∀ l, w.visited l → NodeChecked G images codes pc P w startNames ctx l false (conf.at l).ownedArr)
    (hacc : ∀ l (hl : w.visited l),
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l (nodeAt l hl).node (nodeAt l hl).c
          (nodeAt l hl).entry (nodeAt l hl).st ys
          (framedK (ε := ε) (HeapExpressionRules.framedReadContext G (nodeAt l hl).c.context) (HeapExpressionRules.directTypeSpineQuery G (nodeAt l hl).c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l (nodeAt l hl).st.stepK) ∧
        claims[l]? = some (nodeAt l hl).c ∧
        LocalConfinement.checkNode G images_c codes sums claims conf l (nodeAt l hl).node (nodeAt l hl).c (nodeAt l hl).st.stepK (nodeAt l hl).st.stepDeriv none false (nodeAt l hl).st.stepEffect = true) :
    NodesChecked P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (excOf G) Tres (fun _ => True) (fun _ => True) m := by
  have hcore := nodesChecked_confined_core (Cl₀_pred := fun _ => False) (requireNc := false)
    (Priv_pred := fun _ => False) (requireNpl := false)
    (fun h => by cases h) (fun h => by cases h) hok₀ hT hheads hnear hcodes hsums htbP (fun h => by cases h) nodeAt hacc
  intro l ρ s hpre
  obtain ⟨node, hP, hrun⟩ := hcore l ρ s hpre
  refine ⟨node, hP, fun hr hρ => ?_⟩
  obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob, _⟩ := hrun hr hρ
  refine ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, ⟨hob.shape, fun s' v ha hv hT' hQn => ?_, fun s' e ha hsc hΞ hQe => ?_⟩⟩
  · have hn := hob.normal s' v ha hv hT' hQn
    cases hkc : node.continuation with
    | ret => rw [hkc] at hn; exact ⟨hn.1, trivial⟩
    | _ => rw [hkc] at hn; exact hn
  · have hr' := hob.raise s' e ha hsc hΞ hQe
    cases hh : node.handler with
    | none => rw [hh] at hr'; exact ⟨hr'.1, trivial⟩
    | some _ => rw [hh] at hr'; exact hr'

/-- `NodesKeep` for `ensures` over `confinedPreA`, keeping framed facts at return nodes. -/
private theorem returnsEnsured_confined [Instantiates ι] {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {m : Nat}
    {goal : ControlFlow.Goal ι} {ens : List HeapKnowledge.IndexFact}
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l false (conf.at l).ownedArr,
      claims[l]? = some r.c ∧
      LocalConfinement.checkNode G images_c codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv none false r.st.stepEffect = true ∧
      ReturnChecked r goal ens (SinglePass.framedAt conf.framedFull l)) :
    NodesKeep P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (fun _ _ _ => True) (fun h' v => GraphCode.EnsuresAt ens ε h' (push v ε.env)) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, _⟩, hm₀, hwb, hroles, hcf, hold, hdir, hncMod, _, _, hps, hmcl, _⟩ _
  obtain ⟨na, hcl, hchk, hrc⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  refine ⟨na.node, na.hP, fun hr hρ k h' t' hst hk => ?_⟩
  have hclean_l : ∀ x ∈ (conf.at l).ownedArr, Footprints.NoNonIndexOwnFields (ρ x) := by
    obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hcf; exact fun x hx => (hoa x hx).2.2
  obtain ⟨-, hkS, -, cn, ce, hj, hn, hx⟩ :=
    stepChecked_parts_clean na.hstep hS na.wf na.below na.width he hcodes na.sums hclean_l
  have hex := (stepExits_of (hj hr hρ) hn hx).2
  refine ⟨fun hv => ?_, fun _ _ => by cases na.node.handler <;> trivial⟩
  obtain ⟨s', ha, hh, -, hT, -, hF⟩ := (hex k h' t' hst hk).1 hv
  refine contKeeps_of (fun _ _ _ => trivial) fun hret => ?_
  obtain ⟨start, argName, yields, debugNode, answers, hr'⟩ := hrc hret
  have he' := envOk_admissible ha.1 he
  have he_push : EnvOk G (na.c.type :: na.c.context) (push t' ρ) s'.n s'.W := he'.push hT
  have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible ha.1 hρ
  have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
    htbP na.node (List.mem_of_getElem? na.hP)
  have hsteps : Steps k s.h (instantiate 0 ρ na.node.expression) s'.h t' := hh ▸ hst
  obtain ⟨hfr, hout_cf, _⟩ := LocalConfinement.checkNode_sound_normal hchk hcodes hsums hwl he he_push
    hρ hρ' hkS hm₀ htb hcf hv hr hsteps hk
  have hmod_cf := LocalConfinement.checkNode_sound_mod_nc hchk hcodes hsums hok₀ hwb.1 hwb.2 he
    hρ hkS hroles hcf hold hdir hncMod hps hmcl hv hr hsteps hk
  have hcall_fr := LocalConfinement.checkNode_sound_callFrame hchk hcodes hsums he hρ hkS hv hr hsteps hk
  have hK : framedK (ε := ε) (HeapExpressionRules.framedReadContext G na.c.context)
      (HeapExpressionRules.directTypeSpineQuery G na.c.context)
      (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK (push t' ρ) s'.h := by
    intro hFl
    unfold framedFOf at hFl
    cases hfa : SinglePass.framedAt conf.framedFull l with
    | none => rw [hfa] at hFl; cases hFl
    | some Ss =>
      have hsupp : ∀ S ∈ framedSOf conf.framedFull l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
        intro S hSmem
        simp only [framedSOf, hfa, Option.getD_some] at hSmem
        rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩ | ⟨fr, hmem_cf, rfl⟩
        · exact hfr hmem_fr
        · exact hout_cf w hmem_out na.st.stepK
        · exact hmod_cf sp hmem_mod hne
        · exact hcall_fr fr hmem_cf
      exact framedKept_holds (HeapExpressionRules.framedReadContext_holds he hρ ha.1) hkS s.ok hρ hsupp
        (HeapExpressionRules.directTypeSpineQuery_sound_or_eq he s.ok hρ hsteps hk)
  have hF_kept : StateHolds G ⟨na.st.result :: na.entry.names,
      (SinglePass.keptStep (HeapExpressionRules.framedReadContext G na.c.context)
        (HeapExpressionRules.directTypeSpineQuery G na.c.context)
        (SinglePass.framedAt conf.framedFull l) na.entry na.st).store, na.entry.fresh⟩
      (w.implies l) startNames ε (push t' ρ) m s' :=
    stateHolds_keep hF (keptHolds_of_framedK hK)
  rcases returnCheck_ensures hr' with hnil | hempty | hctxe | hc
  · subst hnil; intro F hF'; cases hF'
  · exact (ExpressionEffects.emptyType_sound hempty hT).elim
  · obtain ⟨A, hA, hnil⟩ := List.any_eq_true.mp hctxe
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    exact (ExpressionEffects.emptyType_sound hnil (he'.2 i A hi)).elim
  · rw [← hh]
    exact pass_return_ensures hF_kept he' passTracked_names hc

omit [Labels ι] in
/-- Lift `NodesChecked` from `confinedPreA` to `confinedPreU` by adjoining
`StableNow`. -/
theorem nodesChecked_confined_U {k₀ : Nat} {P : Program} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {widthFn : Nat → Nat} {Ξres Tres : Fam} {m : Nat}
    (hw : NodesChecked P (confinedPreA G w startNames W₀ ε ctx stated conf widthFn) Ξres Tres
      (fun _ => True) (fun _ => True) m)
    (fields : List (Nat × String)) (h₀ : Heap) :
    NodesChecked P (confinedPreU G w startNames W₀ ε ctx stated conf widthFn fields h₀) Ξres Tres
      (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => GraphCode.ArgumentPathTracking.StableNow fields ε.env h₀ s.W)
    (fun _ _ ha hs => hs.transfer ha.1 ha.2) hw.toR).toPlain

end ConfinedWalk

section ConfinedSound
variable {ι : Type} [Labels ι]

/-- **THE GRAPH THEOREM for a confined run**: when `c.confinement = some conf`
and `c.AcceptsWalk after`, `SinglePass.run` checked `c.framed = conf.framed`
and `checkWalkConfinement` on every visited node. Threading `ConfinedAt` and
`OldPublicAt` through `confinedPreU` yields `Target.GraphGuarantee` with
`publicEntry = conf.modHolders`. -/
theorem run_sound_checked_confined (hrun : RunTraversedC ι) (hyield : NodesYield ι) (hnear : LinearNearFuelEq)
    (hreg : RegionsHeld ι) {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop} {conf : LocalConfinement.Table}
    (hacc : c.AcceptsWalk after) (hconf : c.confinement = some conf) (hpoly : c.poly = none)
    (hscope : Target.CheckerScope G I c.passChecker admits)
    (hcodes : CodesSound G c.codes) (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    (hsums : SummariesSound G I after.summaries.toList)
    (hfields : ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true) :
    Target.GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices c.assertions
      c.bound c.ensures (Target.regionOf c.regional) (Target.specOf c.effectSpec) conf.modHolders
      conf.preservesPublicParams conf.modConfinedEntry conf.modCellsEntry conf.modClosureEntry
      conf.noPrivLeakParams := by
  have hp : RunPremises G I c after admits := ⟨hacc, hscope, hcodes, hsums, hfields⟩
  obtain ⟨r, hchk⟩ := hrun G I c after hacc hsums
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  obtain ⟨hfr_eq, hwc⟩ := confinement_of_accepts hacc hconf hw
  have hdir_ok := startDirectPublic_of_accepts hacc hconf hpoly hw
  have hnc_ok := startNoConfined_of_accepts_any hacc hconf hw
  have hnpl_ok := startNoPrivLeak_of_accepts_any hacc hconf hw
  simp only [hpoly, SinglePass.combinedFramed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfr_eq hwc
  have hpf : c.poly.isSome = false := by simp [hpoly]
  have hsums_c : SummariesSound G (after.images I) after.summaries.toList :=
    ProgramCertificates.summariesSound_knownExt (after.images_knownExt I) hsums
  have hstart_ok := start_ok_of_walkConfinement hwc
  let widthFn : Nat → Nat := fun lbl => ((c.claims[lbl]?).map (·.context.length)).getD 0
  have hnode_conf : ∀ l (hl : r.w.visited l),
      c.claims[l]? = some (r.node l hl).c ∧
      LocalConfinement.checkNode G (after.images I) c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect = true := by
    intro l hl
    have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
    obtain ⟨lw, hlw, hvis⟩ := hl'
    have hstep_rec := hst_eq l hl
    simp only [hlw, Option.bind_some] at hstep_rec
    obtain ⟨cl, hcl, hchk_l⟩ := checkNode_of_walkConfinement hwc hlw hvis (r.node l hl).hP hstep_rec
    obtain ⟨_, env, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
    have hlt : l < c.claims.length := by
      cases h : decide (l < c.claims.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have : c.claims[l]? = none := List.getElem?_eq_none (by simpa using h)
        rw [this] at hcl; cases hcl
    have hcl_eq : cl = (r.node l hl).c := by
      have h1 : c.claims[l] = cl := by
        have := List.getElem?_eq_getElem hlt
        rw [hcl] at this
        exact Option.some.inj this.symm
      rw [hrc, hclaimed]
      simpa [hlt] using h1.symm
    subst hcl_eq
    exact ⟨hcl, hchk_l⟩
  have hwalk_of : ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (ε : HeapKnowledge.EntryState) (m : Nat),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ => True) (fun _ => True) m := by
    intro η hη k₀ W₀ ε m hok₀ htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    refine nodesChecked_confined (pc := pc') (W₀ := W₀) hok₀ (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP
      (fun l hl => ((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr (by simp [hconf, Target.ownedArrAt])) fun l hl => ?_
    obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
      ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
    obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
    refine ⟨ys, ?_, hcl, ?_⟩
    · rw [hfr_eq] at hY; exact hY
    · exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
  have hwalk_step : ∀ (Cl₀_pred : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → (Nat → Prop) → Prop) (requireNc : Bool),
      (requireNc = true → conf.preservesPublicParams.isSome = true) →
      ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (ε : HeapKnowledge.EntryState) (m : Nat),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesCheckedStep c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn
          (Cl₀_pred k₀ W₀ ε) requireNc)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ V h' v => requireNc = true → ∀ Cl₀, Cl₀_pred k₀ W₀ ε Cl₀ →
          ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
            ModuleOwnership.ClosedPublic V h' Cl' ∧
            ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v))
        (fun l _ _ s' v => ∀ (hl : r.w.visited l),
          StepPlainFresh (reassign G η) ((after.images I).reassign η) c.codes after.summaries.toList
            (r.node l hl).c (r.node l hl).node (r.node l hl).st.stepK (r.node l hl).st.stepDeriv s'.W s'.h v) m := by
    intro Cl₀_pred requireNc hreq_ok η hη k₀ W₀ ε m hok₀ htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    have hcore := nodesChecked_confined_core (Cl₀_pred := Cl₀_pred k₀ W₀ ε) (requireNc := requireNc)
      (Priv_pred := fun _ => False) (requireNpl := false) hreq_ok (fun h => by cases h)
      (pc := pc') (W₀ := W₀) hok₀ (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP
      (fun h => by cases h)
      (fun l hl => ((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr (by simp [hconf, Target.ownedArrAt])) fun l hl => by
        obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
          ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
        obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
        refine ⟨ys, ?_, hcl, ?_⟩
        · rw [hfr_eq] at hY; exact hY
        · exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
            (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
    intro l ρ s hpre
    obtain ⟨node, hP_l, hck⟩ := hcore l ρ s hpre
    refine ⟨node, hP_l, fun hr hρ => ?_⟩
    obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob, hstep_ok⟩ := hck hr hρ
    refine ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, ⟨hob.shape, fun s' v ha hv hT' hQn => ?_, hob.raise⟩, hstep_ok⟩
    have hn := hob.normal s' v ha hv hT' hQn
    cases hkc : node.continuation with
    | ret => rw [hkc] at hn; exact ⟨hn.1, hn.2.1⟩
    | _ => rw [hkc] at hn; exact hn
  have hwalk_npl : ∀ (Priv_pred : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → (Nat → Prop) → Prop),
      conf.noPrivLeakParams.isSome = true →
      ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (ε : HeapKnowledge.EntryState) (m : Nat),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow 0 node.expression) →
      NodesCheckedV c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn
          (fun _ => False) false (Priv_pred k₀ W₀ ε) true)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ _ h' _ => ∀ Priv, Priv_pred k₀ W₀ ε Priv → CallEffects.ClosedOutRef h' Priv)
        (fun _ _ _ _ => True) m := by
    intro Priv_pred hreqNpl_ok η hη k₀ W₀ ε m hok₀ htbP htb0
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    have hcore := nodesChecked_confined_core (Cl₀_pred := fun _ => False) (requireNc := false)
      (Priv_pred := Priv_pred k₀ W₀ ε) (requireNpl := true) (fun h => by cases h) (fun _ => hreqNpl_ok)
      (pc := pc') (W₀ := W₀) hok₀ (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP
      (fun _ => htb0)
      (fun l hl => ((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr (by simp [hconf, Target.ownedArrAt])) fun l hl => by
        obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
          ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
        obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
        refine ⟨ys, ?_, hcl, ?_⟩
        · rw [hfr_eq] at hY; exact hY
        · exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
            (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
    intro l ρ s hpre
    obtain ⟨node, hP_l, hck⟩ := hcore l ρ s hpre
    refine ⟨node, hP_l, fun hr hρ => ?_⟩
    obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob, _⟩ := hck hr hρ
    refine ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, ⟨hob.shape, fun s' v ha hv hT' hQn => ?_, hob.raise⟩⟩
    have hn := hob.normal s' v ha hv hT' hQn
    cases hkc : node.continuation with
    | ret => rw [hkc] at hn; exact ⟨hn.1, hn.2.2 rfl⟩
    | _ => rw [hkc] at hn; exact hn
  have howned_confined : ∀ (Cl₀_pred : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → (Nat → Prop) → Prop) (requireNc : Bool),
      ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn (Cl₀_pred k₀ W₀ ε) requireNc (fun _ => False) false l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (Footprints.fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u := by
    intro Cl₀_pred requireNc η hη k₀ W₀ ε htb l hl ρ s h' v k hu href hρ hv hsteps hkn x hx loc u hlk hget
    simp only [specConfOwned, hconf] at hx
    by_cases hfr_l : conf.framedNodes.contains l = true
    · simp only [hfr_l, ↓reduceIte] at hx
      obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
      obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
      let na := ((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr
        (oa₂ := (conf.at l).ownedArr) (by simp [hconf, Target.ownedArrAt])
      have hchk' := (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
      have hpass := hu.1.1.1
      have hS : StateHolds (reassign G η) na.entry (r.w.implies l) (List.range c.inputs.length) ε ρ ε.heap.length s :=
        na.hentry ▸ hpass.1.2
      have he : EnvOk (reassign G η) na.c.context ρ s.n s.W := na.hctx ▸ hpass.2
      have hcf : LocalConfinement.ConfinedAt conf widthFn l ρ ε.heap.length s.h := hu.2.2.2.2.1
      have hclean_l : ∀ y ∈ (conf.at l).ownedArr, Footprints.NoNonIndexOwnFields (ρ y) := by
        obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hcf; exact fun y hy => (hoa y hy).2.2
      obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts_clean na.hstep hS na.wf na.below na.width he (codesSound_reassign hcodes η) na.sums hclean_l
      have hsafe := SafePostW.erase (SafePostExc.post (hparts.1 href hρ))
      obtain ⟨m', hpos', hm', W', hW', hadm', hok', hvref, hT⟩ := safe_steps_val_pos hkn s.adm s.ok hsteps hsafe hv
      let s' : IndexedHeap := ⟨m', W', h', hpos', hadm', hok'⟩
      have he' : EnvOk (reassign G η) (na.c.type :: na.c.context) (push v ρ) s'.n s'.W :=
        (he.transfer m' hm' W' hW').push hT
      have hρ' : ∀ j, RefsOk s'.W (ρ j) := fun j => RefsOk_mono hW' (RefsOk_trunc hm' (hρ j))
      have hwl : widthFn l = na.c.context.length := by
        change widthFn l = (r.node l hl).c.context.length
        simp [widthFn, hcl]
      have htb_l : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
        htb na.node (List.mem_of_getElem? na.hP)
      have hm₀ : ε.heap.length ≤ s.h.length := hu.2.1
      obtain ⟨hfr, -, -⟩ := LocalConfinement.checkNode_sound_normal (s' := s') hchk' (codesSound_reassign hcodes η)
        (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) hwl he he' hρ hρ' hkS hm₀ htb_l hcf hv href hsteps hkn
      have hsupp := hfr (List.contains_iff_mem.mp hfr_l)
      have hmem_fp : (Footprints.Region.fields x, Footprints.Change.keep) ∈
          Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr :=
        List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      have hrm : Footprints.Region.mem ρ s.h (Footprints.Region.fields x) loc = true := by
        simp only [Footprints.Region.mem, List.contains_iff_mem, Footprints.fieldLocs,
          List.mem_map, List.mem_filter, bne_iff_ne]
        have hlk_mem : (GraphCode.ArgumentRegionFresh.cellKey, loc) ∈ Footprints.fieldsOf (ρ x) := by
          revert hlk
          induction Footprints.fieldsOf (ρ x) with
          | nil => intro h; cases h
          | cons hd tl ih =>
            obtain ⟨k, v⟩ := hd
            intro h
            simp only [List.lookup] at h
            split at h
            · rename_i heq
              cases h
              rw [beq_iff_eq.mp heq]
              exact List.Mem.head _
            · exact List.Mem.tail _ (ih h)
        refine ⟨(GraphCode.ArgumentRegionFresh.cellKey, loc),
          ⟨hlk_mem, ?_⟩, rfl⟩
        change GraphCode.ArgumentRegionFresh.cellKey ≠ arraySpineKey
        decide
      obtain ⟨v', hv', hch⟩ := hsupp _ hmem_fp loc u hrm hget
      exact hch ▸ hv'
    · rw [ite_eq_right hfr_l] at hx; cases hx
  have hstable : ∀ (η : MixedAssignment ι), admits η →
      ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
        ∀ ρ (s : IndexedHeap), EnvOk (reassign G η) c.inputs ρ s.n s.W →
          GraphCode.ArgumentPathTracking.StableNow (GraphCode.ArgumentPathTracking.stableFields regions) ρ s.h s.W := by
    intro η _ Φ regions exc hr ρ s he
    exact GraphCode.ArgumentPathTracking.checkEntryFields_sound
      ((checkEntryFields_reassign G η c.inputs regions).trans (hfields Φ regions exc hr)) he s.pos s.ok
  have hstartU : ∀ (η : MixedAssignment ι) (hη : admits η) {ρ : Env} {m : Nat} {s : IndexedHeap},
      EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
      HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
      ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length ρ s.W s.h →
      (∀ i ∈ conf.modClosureEntry, ModuleOwnership.ConfinedClosure s.h.length s.W (ρ i)) →
      m ≤ s.h.length →
      confinedPreU (reassign G η) r.w (List.range c.inputs.length) s.W ⟨ρ, s.h⟩ r.ctx r.stated conf widthFn
        (regionFields (Target.regionOf c.regional)) s.h (fun _ => False) false c.start ρ m s := by
    intro η hη ρ m s hv hs hi hpub hmcl hm
    refine ⟨⟨⟨r.start.entered η ρ m s hv hs hi, hm⟩, Nat.le_refl _,
      ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, fun _ _ => rfl,
      confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok s.ok hpub,
      directPublicAt_of_start hdir_ok s.ok hpub,
      fun hms _ => noConfinedAt_of_start hnc_ok s.ok hpub hms,
      (fun h => by cases h),
      fun hor => hor.elim (fun he => ⟨modConfinedAt_of_start_empty hnc_ok he, modCellsAt_of_start_empty hnc_ok he⟩) (fun h => by cases h),
      publicSpinesAt_of_start hdir_ok s.ok hpub,
      modClosureAt_of_start hstart_ok hmcl,
      fun h => by cases h⟩, ?_⟩
    cases hr : Target.regionOf c.regional with
    | none => exact ⟨fun p hp' => by simp [regionFields] at hp', fun l hl => Footprints.HeapOk.isSpineCell_role s.ok hl⟩
    | some reg =>
      obtain ⟨Φ, regions, exc⟩ := reg
      simpa [regionFields] using hstable η hη Φ regions exc hr ρ s hv
  have hlabelled := assertionsLabelled_of_checked labelsChecked G I c after admits hp r
  exact
    { source := accepts_source hacc
      safe := fun η hη n W h ρ he hpub hmcl hPn hρ => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        cases n with
        | zero => exact hρ
        | succ n =>
          let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
          exact graph_safe_at (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 ho htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub hmcl (by simp)) hPn hρ
      bounded := fun Φ Ψ fr hb E K hP η hη n W h L d _ he hpub hmcl hgo _ _ => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
        have hkeep := footprintKept_of_at (ε := ⟨envOf L d, h⟩) (h₀ := h) (dead := dead) (ret := fr)
          (pre := confinedPreU (reassign G η) r.w (List.range c.inputs.length) W ⟨envOf L d, h⟩ r.ctx r.stated conf widthFn
            (regionFields (Target.regionOf c.regional)) h (fun _ => False) false)
          (ownedArr := fun l => (conf.at l).ownedArr)
          (fun _ _ _ hu => hu.1.1.1.1)
          (fun l ρ s hu x hx => by obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hu.1.2.2.2.2.1; exact (hoa x hx).2.2)
          (fun l hl =>
            let hnc : NodeChecked (reassign G η) (I.reassign η) c.codes pc' c.P r.w (List.range c.inputs.length) r.ctx l false (conf.at l).ownedArr :=
              ((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr (by simp [hconf, Target.ownedArrAt])
            ⟨hnc, fun _ _ hq => hnc.hentry ▸ hq.1.2, ((hd l hl).1.bound Φ Ψ fr hb).reassign hpc⟩)
          (codesSound_reassign hcodes η)
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (hP ▸ hkeep) (fun _ _ _ h => h)
          n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub hmcl (by simp))
          (.inr (Footprints.Closed.Holds.refl Φ h))
      ensured := fun hne E K hP η hη n W h L d _ he hpub hmcl hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
        have hret := returnsEnsured_confined (pc := pc') (goal := c.goal) (ens := c.ensures)
          (W₀ := W) (ε := ⟨envOf L d, h⟩) (m := 0) (stated := r.stated) (conf := conf) ho
          (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP (fun l hl => by
            obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
            have hrc_k := ((hd l hl).1.ret hne).reassign hpc
            rw [hfr_eq] at hrc_k
            refine ⟨((nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf).castOwnedArr (by simp [hconf, Target.ownedArrAt]), hcl, ?_, fun hret => hrc_k hret⟩
            exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
              (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l)
        exact (keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ 0 ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => hu.1) (hP ▸ hret)) (fun _ _ _ h => h)
          n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub hmcl (by simp))
          (by simp [StateKeeps])).post
      regionally := fun Φ regions exc hr E K hP η hη n W h L d _ he hpub hmcl hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨X, hX⟩ := hreg G I c after admits hpoly hp r
          ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη Φ regions exc hr
        have hcat : GraphCode.ArgumentRegionGraph.InitHeapOk (envOf L d) h := ⟨n, W, ho, (GraphCode.goto_refs hgo).2⟩
        have hf : regionFields (Target.regionOf c.regional) = GraphCode.ArgumentPathTracking.stableFields regions := by
          simp [regionFields, hr]
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => ⟨hu.1.1.1.1, hf ▸ hu.2⟩) (hP ▸ (hX ⟨envOf L d, h⟩ h hcat).2))
          (fun _ _ _ h => h) n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub hmcl (by simp))
          (hX ⟨envOf L d, h⟩ h hcat).1
      specd := specd_of_walk (publicEntry := conf.modHolders) (modClosureEntry := conf.modClosureEntry) (by simp [hconf]) hp hfc ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ hpoly
        (pre := fun η _ W₀ ε _ => confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn (fun _ => False) false)
        (fun η hη _ W₀ ε hok₀ htb => by
          have hws := hwalk_step (fun _ _ _ _ => False) false (fun h => by cases h) η hη W₀ ε ε.heap.length hok₀ htb
          intro l ρ s hpre
          obtain ⟨node, hP_l, hck⟩ := hws l ρ s hpre
          refine ⟨node, hP_l, fun hr hρ => ?_⟩
          obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob, hstep_ok⟩ := hck hr hρ
          refine ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, ⟨hob.shape, fun s' v ha hv hT' hQn => ?_, hob.raise⟩, hstep_ok⟩
          have hn := hob.normal s' v ha hv hT' hQn
          cases hkc : node.continuation with
          | ret => rw [hkc] at hn; exact ⟨hn.1, trivial⟩
          | _ => rw [hkc] at hn; exact hn)
        (fun _ _ _ _ => confinedPreA_adminClosed)
        (fun _ _ _ _ _ _ _ hu => hu.1.1.1)
        (howned_confined (fun _ _ _ _ => False) false)
        (fun _ _ _ _ _ _ _ _ _ hu x hx => by
          simp only [Target.ownedArrAt, hconf] at hx
          obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hu.2.2.2.2.1; exact (hoa x hx).2.2)
        (fun η hη ρ s hv hs hi hpub hmcl => (hstartU η hη hv hs hi hpub hmcl (Nat.le_refl _)).1)
      asserted := fun η hη n W h ρ he hpub hmcl hPn hρ l k hl j h' ρ' hj hrun => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        cases n with
        | zero => omega
        | succ n =>
          let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
          obtain ⟨s', he', hp'⟩ := reached_pre (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 ho htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub hmcl (by simp)) hPn hρ (transitions_of_reachesIn hrun) hj
          exact he' ▸ hp'.1.1.1.2 k (hlabelled l k hl hp'.1.1.1.1.1.1)
      preservesPub := fun np needRes hnp E K hP η hη n W h L d comp he hpub hmc hmcCells hmcl hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        let Cl₀_pred : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → (Nat → Prop) → Prop :=
          fun _ W₀ ε Cl₀ => ModuleOwnership.ClosedPublic W₀ ε.heap Cl₀ ∧ ∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (ε.env i)
        have hreq_ok : true = true → conf.preservesPublicParams.isSome = true := fun _ => by rw [hnp]; rfl
        have hstartPub : ∀ η' (_ : admits η') ρ (s : IndexedHeap),
            EnvOk (reassign G η') c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
            HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
            ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length ρ s.W s.h →
            (∀ i ∈ conf.modConfinedEntry, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (ρ i) → isConfined s.W loc = true) →
            (∀ i ∈ conf.modCellsEntry,
              ∀ {k' : Nat} (hk' : k' ≤ s.n) (W' : WorldT k') (h' : Heap),
                WExt (trunc k' hk' s.W) W' → HeapOk k' W' h' →
                ∃ loc, (Footprints.fieldsOf (ρ i)).lookup (PropKey.str "value") = some loc ∧
                  ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u) →
            (∀ i ∈ conf.modClosureEntry, ModuleOwnership.ConfinedClosure s.h.length s.W (ρ i)) →
            ∀ m, m ≤ s.h.length →
            confinedPreA (reassign G η') r.w (List.range c.inputs.length) s.W ⟨ρ, s.h⟩ r.ctx r.stated conf widthFn
              (Cl₀_pred s.n s.W ⟨ρ, s.h⟩) true (fun _ => False) false c.start ρ m s := fun η' _ ρ s hv' hs' hi' hpub' hmc' hmcCells' hmcl' m hm' =>
          ⟨⟨r.start.entered η' ρ m s hv' hs' hi', hm'⟩, Nat.le_refl _,
            ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, fun _ _ => rfl,
            confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok s.ok hpub',
            directPublicAt_of_start hdir_ok s.ok hpub',
            fun hms _ => noConfinedAt_of_start hnc_ok s.ok hpub' hms,
            fun _ Cl₀ ⟨hcl₀, hargs⟩ => noConfinedAt_of_start_pub hnp hnc_ok s.ok hpub' hcl₀ hargs,
            fun _ => ⟨modConfinedAt_of_start hnc_ok hmc', modCellsAt_of_start hnc_ok hmcCells'⟩,
            publicSpinesAt_of_start hdir_ok s.ok hpub',
            modClosureAt_of_start hstart_ok hmcl',
            fun h => by cases h⟩
        have hplain_only : SafePostExcV (excOf (reassign G η))
            (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
            (fun _ V h' v => ∀ Cl₀ : Nat → Prop, ModuleOwnership.ClosedPublic W h Cl₀ →
              (∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (envOf L d i)) →
              ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
                ModuleOwnership.ClosedPublic V h' Cl' ∧
                (needRes = true → ModuleOwnership.DirectIn Cl' v))
            (fun _ _ _ _ => True) n W h (.goto E K c.start L d comp) := by
          have hcore := hwalk_step Cl₀_pred true hreq_ok η hη W ⟨envOf L d, h⟩ 0 ho htbP
          have hnodesV : NodesCheckedV c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W ⟨envOf L d, h⟩
              r.ctx r.stated conf widthFn (Cl₀_pred n W ⟨envOf L d, h⟩) true)
              (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
              (fun _ V h' v => true = true → ∀ Cl₀, Cl₀_pred n W ⟨envOf L d, h⟩ Cl₀ →
                ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
                  ModuleOwnership.ClosedPublic V h' Cl' ∧
                  ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v))
              (fun _ _ _ _ => True) 0 := fun l ρ s hp' => by
            obtain ⟨node, hP_l, hck⟩ := hcore l ρ s hp'
            exact ⟨node, hP_l, fun hr hρ =>
              let ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob, _⟩ := hck hr hρ
              ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob⟩⟩
          have hsaf := graph_safeV (hP ▸ hnodesV) confinedPreA_adminClosed n W h (.goto E K c.start L d comp)
            (.at c.start (envOf L d)) .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
            (fun hpos ha' ho' => hstartPub η hη (envOf L d) ⟨n, W, h, hpos, ha', ho'⟩ hv hs hi hpub hmc hmcCells hmcl 0 (Nat.zero_le _))
          exact SafePostExcV.weaken (fun _ _ _ _ hq Cl₀ hcl₀ hargs => by
            simpa [hnp] using hq rfl Cl₀ ⟨hcl₀, hargs⟩) (fun _ _ _ _ h => h) hsaf
        cases hes : c.effectSpec with
        | none =>
          exact SafePostExcV.weaken (fun _ _ _ _ hq => ⟨hq, fun _ _ _ _ _ _ hsp => by simp [Target.specOf] at hsp⟩)
            (fun _ _ _ _ h => h) hplain_only
        | some g =>
          by_cases hce : g.confined.HoldsAlways h W (envOf L d)
          · have hspec_eq : Target.specOf c.effectSpec = some (g.spec, g.onThrow, g.freshRegion, g.freshObj, g.freshArrFields, g.confined) := by
              simp [Target.specOf, hes]
            let ModEntryOk : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → Prop :=
              fun k₀ W₀ ε =>
                (∀ i ∈ conf.modConfinedEntry, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (ε.env i) → isConfined W₀ loc = true) ∧
                (∀ i ∈ conf.modCellsEntry,
                  ∀ {k' : Nat} (hk' : k' ≤ k₀) (W' : WorldT k') (h' : Heap),
                    WExt (trunc k' hk' W₀) W' → HeapOk k' W' h' →
                    ∃ loc, (Footprints.fieldsOf (ε.env i)).lookup (PropKey.str "value") = some loc ∧
                      ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u)
            have hsaf_both := specd_of_walk_with (publicEntry := conf.modHolders) (modClosureEntry := conf.modClosureEntry)
              (extraEntry := ModEntryOk) (by simp [hconf]) hp hfc ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ hpoly
              (pre := fun η k₀ W₀ ε _ => confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn
                (Cl₀_pred k₀ W₀ ε) true)
              (Qextra := fun _ k₀ W₀ ε _ V h' v =>
                true = true → ∀ Cl₀, Cl₀_pred k₀ W₀ ε Cl₀ →
                  ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
                    ModuleOwnership.ClosedPublic V h' Cl' ∧
                    ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v))
              (fun η' hη' _ W₀ ε hok₀ htb => hwalk_step Cl₀_pred true hreq_ok η' hη' W₀ ε ε.heap.length hok₀ htb)
              (fun _ _ _ _ => confinedPreA_adminClosed)
              (fun _ _ _ _ _ _ _ hu => hu.1.1.1)
              (howned_confined Cl₀_pred true)
              (fun _ _ _ _ _ _ _ _ _ hu x hx => by
                simp only [Target.ownedArrAt, hconf] at hx
                obtain ⟨_, _, _, _, hoa, _, _, _⟩ := hu.2.2.2.2.1; exact (hoa x hx).2.2)
              (fun η' hη' ρ s hv' hs' hi' hpub' hmcl' ⟨hmc', hmcCells'⟩ =>
                hstartPub η' hη' ρ s hv' hs' hi' hpub' hmc' hmcCells' hmcl' s.h.length (Nat.le_refl _))
              g.spec g.onThrow g.freshRegion g.freshObj g.freshArrFields g.confined hspec_eq
              E K hP η hη n W h L d comp ⟨hv, hs, hi, ha, ho⟩ hpub hce hmcl ⟨hmc, hmcCells⟩ hgo
            exact SafePostExcV.weaken (fun _ _ _ _ hq =>
              ⟨fun Cl₀ hcl₀ hargs => by simpa [hnp] using hq.1 rfl Cl₀ ⟨hcl₀, hargs⟩,
               fun sp ot fr fo faf ce hsp _ => by
                 simp only [Target.specOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
                 obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsp
                 exact ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩⟩) (fun _ _ _ _ _ => trivial) hsaf_both
          · exact SafePostExcV.weaken (fun _ _ _ _ hq =>
              ⟨hq, fun sp ot fr fo faf ce hsp hce' => by
                simp only [Target.specOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
                obtain ⟨_, _, _, _, _, rfl⟩ := hsp
                exact absurd hce' hce⟩) (fun _ _ _ _ h => h) hplain_only
      noPrivLeak := fun nArgs hnpl E K hP η hη n W h L d comp he hpub hmcl hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        have hok_empty : HeapOk 1 (ofEntries [] : WorldT 1) [] :=
          ⟨⟨by simp [toList, entries_ofEntries], fun _ _ hl => by simp [lookup, toList, entries_ofEntries] at hl⟩,
           fun _ _ hl => by simp [roleAt, entries_ofEntries] at hl⟩
        have htb0 : ∀ node ∈ c.P, Confinement.TmRefsBelow 0 node.expression := fun node hm =>
          Confinement.refsOk_tmRefsBelow hok_empty (program_source_refsOk (accepts_source hacc) (ofEntries [] : WorldT 1) node hm)
        let Priv_pred : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → (Nat → Prop) → Prop :=
          fun _ _ ε Priv =>
            (∀ loc, Priv loc → loc < ε.heap.length) ∧
            CallEffects.ClosedOutRef ε.heap Priv ∧
            (∀ i, nArgs ≤ i → i < c.inputs.length → CallEffects.NoPrivRef Priv (ε.env i))
        have hreqNpl_ok : conf.noPrivLeakParams.isSome = true := by rw [hnpl]; rfl
        obtain ⟨_, _, _, _, _, _, _, hstart_ent, -, -, -, -, -⟩ := r.start
        obtain ⟨⟨cl_st, hcl_st, hctx_st⟩, -⟩ := entryRefusal_ok hstart_ent
        have hws : widthFn c.start = c.inputs.length := by simp [widthFn, hcl_st, hctx_st]
        have hnpl_ok' : SinglePass.checkStartNoPrivLeak (reassign G η) c.inputs c.start conf = true :=
          (SinglePass.checkStartNoPrivLeak_reassign G η c.inputs c.start conf).trans hnpl_ok
        have hnodesV := hwalk_npl Priv_pred hreqNpl_ok η hη W ⟨envOf L d, h⟩ 0 ho htbP htb0
        have hsaf := graph_safeV (hP ▸ hnodesV) confinedPreA_adminClosed n W h (.goto E K c.start L d comp)
          (.at c.start (envOf L d)) .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hpos ha' ho' => by
            let s : IndexedHeap := ⟨n, W, h, hpos, ha', ho'⟩
            exact ⟨⟨r.start.entered η (envOf L d) 0 s hv hs hi, Nat.zero_le _⟩, Nat.le_refl _,
              ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, fun _ _ => rfl,
              confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok s.ok hpub,
              directPublicAt_of_start hdir_ok s.ok hpub,
              fun hms _ => noConfinedAt_of_start hnc_ok s.ok hpub hms,
              (fun h => by cases h),
              fun hor => hor.elim (fun he' => ⟨modConfinedAt_of_start_empty hnc_ok he', modCellsAt_of_start_empty hnc_ok he'⟩) (fun h => by cases h),
              publicSpinesAt_of_start hdir_ok s.ok hpub,
              modClosureAt_of_start hstart_ok hmcl,
              fun _ Priv ⟨hlt, hcl, hcaps⟩ =>
                noPrivLeakAt_of_start hnpl hnpl_ok' hws hv hlt hcl hcaps⟩)
        exact SafePostExcV.weaken (fun _ _ _ _ hq Priv hlt hcl hcaps => hq Priv ⟨hlt, hcl, hcaps⟩) (fun _ _ _ _ h => h) hsaf }

/-- **THE GRAPH THEOREM of the single pass**: dispatches `Target.RunCall.Accepts`
between the checked local-confinement walk (`run_sound_checked_confined`) and
the unframed walk (`run_sound_checked_unframed`). -/
theorem run_sound_pass (hrec : RecordsSound ι) (hchk : RecordsChecked ι) (hyield : NodesYield ι)
    (hnear : LinearNearFuelEq) (hreg : RegionsHeld ι) : Target.RunSound ι := by
  intro G I c after admits ⟨hacc, hmode, hpoly⟩ hscope hcodes hfc hsums hfields
  cases hconf : c.confinement with
  | some conf =>
    simp only [Target.publicEntryOf, Target.preservesPublicOf, Target.modConfinedOf, Target.modCellsOf, Target.modClosureOf, Target.noPrivLeakOf]
    exact run_sound_checked_confined (run_traversedC hrec hchk) hyield hnear hreg hacc hconf hpoly hscope hcodes hfc hsums hfields
  | none =>
    have hnf : c.framed = [] := by
      rcases hmode with hcf | hnf
      · rw [hconf] at hcf; cases hcf
      · exact hnf
    simp only [Target.publicEntryOf, Target.preservesPublicOf, Target.modConfinedOf, Target.modCellsOf, Target.modClosureOf, Target.noPrivLeakOf]
    exact run_sound_checked_unframed (run_traversedC hrec hchk) hyield hnear hreg hacc hnf hconf hpoly hscope hcodes hfc hsums hfields

end ConfinedSound

end Verification.TolerantFrames
