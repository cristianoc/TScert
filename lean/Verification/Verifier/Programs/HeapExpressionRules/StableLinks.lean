module

public import Verification.Verifier.Programs.HeapExpressionRules.WeakUpdate

@[expose] public section

namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-! ### Stable links (HOST-FAMILIES.md, "Stable links")

A step's context keeps the stable keys of the slots' objects
(`stableContext`): an admissible transition keeps their contents (the note,
(T4) "Immutable locations"). A fact whose support in that context (the
note, §5, "Supports of the atoms": a field the condition keeps is left out
of the reads) `⊤` respects, the effect bounding every admissible transition,
holds through every step: the tolerant frame keeps it from the step's first
state to its normal exit (`TolerantFrames.frame_run_top`). These are the
cell facts and read links whose support in the context is empty
(`FactKind.supportIn`), and the index facts whose produced support in the
context is (`IndexFact.keeps`). -/

/-- The read links a step keeps through its every effect: those whose
support in the step's context `⊤` respects with no separation evidence. -/
def stableLinks (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : HeapLinks.Links :=
  k.links.filter fun g =>
    Footprints.respects .empty ((Footprints.FactKind.link g).supportIn (stableContext G Γ))
      Footprints.Closed.top.fp

/-- The cell facts a step keeps through its every effect: those whose
support in the step's context `⊤` respects with no separation evidence. -/
def stableCells (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Facts :=
  k.cells.filter fun f =>
    Footprints.respects .empty ((Footprints.FactKind.cell f).supportIn (stableContext G Γ))
      Footprints.Closed.top.fp

/-- The index facts a step keeps through its every effect: those whose
produced support in the step's context (`IndexFact.support?`) `⊤` respects
with no separation evidence (`IndexFact.keeps`). -/
def stableIndices (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : List IndexAtom :=
  k.indices.filter fun a => a.fact.keeps .empty (stableContext G Γ) Footprints.Closed.top.fp

/-- A step's output with the input's stable links, stable cell facts and
stable index facts, past the result slot, each once. -/
def withStable (G : NormalGraph ι) (Γ : List (Ty ι)) (k out : Knowledge) : Knowledge :=
  let outLinks := Std.HashSet.ofList out.links
  let outIndices := Std.HashSet.ofList out.indices
  { out with
    cells := out.cells ++
      (HeapFacts.shift (stableCells G Γ k)).filter fun f => !out.cells.contains f
    links := out.links ++
      (HeapLinks.pull (stableLinks G Γ k) (fun i => [i+1])).filter fun g => !outLinks.contains g
    indices := out.indices ++
      (mapIndices (fun i => some (i+1)) (stableIndices G Γ k)).filter fun a => !outIndices.contains a }

private theorem pull_shift_eq_map (ls : HeapLinks.Links) :
    HeapLinks.pull ls (fun i => [i + 1]) =
      ls.map fun g => ⟨g.cell + 1, g.value + 1, g.alias, g.field, g.optional⟩ := by
  induction ls with
  | nil => rfl
  | cons g gs ih =>
    simp only [HeapLinks.pull, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.singleton_append, List.cons.injEq, true_and]
    exact ih

def stableContextFast (G : NormalGraph ι) (Γ : List (Ty ι)) : Footprints.ReadContext :=
  let expanded : Array (Thunk (Bool × List (PositiveNormalization.Clause (Ty ι)))) :=
    Γ.toArray.map fun A => Thunk.mk fun _ =>
      if G.plainTy A then (true, expand G A) else (false, [])
  { stable := fun x fld =>
      match expanded[x]? with
      | some th =>
        let (plain, cs) := th.get
        plain && cs.any (fun c => c.stableKeys.contains fld) &&
          cs.all (fun c => c.stableKeys.contains fld || c matches .nul || c matches .undef)
      | none => false }

private theorem stableContextFast_eq (G : NormalGraph ι) (Γ : List (Ty ι)) :
    stableContextFast G Γ = stableContext G Γ := by
  unfold stableContextFast stableContext
  dsimp only
  congr 1
  funext x fld
  simp only [Array.getElem?_map, List.getElem?_toArray]
  cases h : Γ[x]? with
  | none => rfl
  | some A =>
    simp only [Option.map_some, Thunk.get, stableFieldPresent]
    by_cases hp : G.plainTy A <;> simp [hp] <;> rfl

/-- Fast `@[csimp]` implementation of `framedReadContext`: reuses
`stableContextFast` so slot expansion is cached in the returned concrete
`ReadContext`. -/
@[nospecialize] def framedReadContextFast [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Footprints.ReadContext :=
  { stableContextFast G Γ with arrayPath := arrayPathOf G Γ }

@[csimp] theorem framedReadContext_eq_fast : @framedReadContext = @framedReadContextFast := by
  funext ι _ G Γ
  unfold framedReadContext framedReadContextFast
  rw [stableContextFast_eq]

/-- Fast `@[csimp]` implementation of `withStable`: uses the lazy-array
`stableContextFast` so slot types expand at most once, and skips building
`Std.HashSet`s over `out.links` / `out.indices` whenever no stable links or
indices exist. -/
def withStableFast (G : NormalGraph ι) (Γ : List (Ty ι)) (k out : Knowledge) : Knowledge :=
  if k.cells.isEmpty && k.links.isEmpty && k.indices.isEmpty then out
  else
    let ctx := stableContextFast G Γ
    let sCells := k.cells.filter fun f =>
      Footprints.respects .empty ((Footprints.FactKind.cell f).supportIn ctx) Footprints.Closed.top.fp
    let sLinks := k.links.filter fun g =>
      Footprints.respects .empty ((Footprints.FactKind.link g).supportIn ctx) Footprints.Closed.top.fp
    let sIndices := k.indices.filter fun a =>
      a.fact.keeps .empty ctx Footprints.Closed.top.fp
    if sCells.isEmpty && sLinks.isEmpty && sIndices.isEmpty then out
    else
      let addCells := if sCells.isEmpty then [] else
        (HeapFacts.shift sCells).filter fun f => !out.cells.contains f
      let addLinks := if sLinks.isEmpty then [] else
        let outLinks := Std.HashSet.ofList out.links
        (sLinks.map fun g => ⟨g.cell + 1, g.value + 1, g.alias, g.field, g.optional⟩).filter fun g => !outLinks.contains g
      let addIndices := if sIndices.isEmpty then [] else
        let outIndices := Std.HashSet.ofList out.indices
        (mapIndices (fun i => some (i + 1)) sIndices).filter fun a => !outIndices.contains a
      { out with
        cells := if addCells.isEmpty then out.cells else out.cells ++ addCells
        links := if addLinks.isEmpty then out.links else out.links ++ addLinks
        indices := if addIndices.isEmpty then out.indices else out.indices ++ addIndices }

@[csimp] theorem withStable_eq_fast : @withStable = @withStableFast := by
  funext ι G Γ k out
  have hnil : ∀ {α : Type} (xs ys : List α), (if ys.isEmpty then xs else xs ++ ys) = xs ++ ys := by
    intro α xs ys
    cases ys <;> simp
  have hcells : (if (stableCells G Γ k).isEmpty then ([] : Facts) else
      (HeapFacts.shift (stableCells G Γ k)).filter fun f => !out.cells.contains f) =
      (HeapFacts.shift (stableCells G Γ k)).filter fun f => !out.cells.contains f := by
    cases h : stableCells G Γ k <;> simp [HeapFacts.shift]
  have hlinks : (if (stableLinks G Γ k).isEmpty then ([] : HeapLinks.Links) else
      ((stableLinks G Γ k).map fun g => ⟨g.cell + 1, g.value + 1, g.alias, g.field, g.optional⟩).filter
        fun g => !(Std.HashSet.ofList out.links).contains g) =
      (HeapLinks.pull (stableLinks G Γ k) (fun i => [i + 1])).filter
        fun g => !(Std.HashSet.ofList out.links).contains g := by
    rw [pull_shift_eq_map]
    cases h : stableLinks G Γ k <;> simp
  have hidx : (if (stableIndices G Γ k).isEmpty then ([] : List IndexAtom) else
      (mapIndices (fun i => some (i + 1)) (stableIndices G Γ k)).filter
        fun a => !(Std.HashSet.ofList out.indices).contains a) =
      (mapIndices (fun i => some (i + 1)) (stableIndices G Γ k)).filter
        fun a => !(Std.HashSet.ofList out.indices).contains a := by
    cases h : stableIndices G Γ k <;> simp [mapIndices]
  unfold withStableFast
  by_cases hempty : (k.cells.isEmpty && k.links.isEmpty && k.indices.isEmpty) = true
  · simp only [hempty, ↓reduceIte]
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hempty
    obtain ⟨⟨hc, hl⟩, hi⟩ := hempty
    simp only [withStable, stableCells, stableLinks, stableIndices, hc, hl, hi,
      List.filter_nil, HeapFacts.shift, HeapLinks.pull, mapIndices, List.map_nil, List.flatMap_nil,
      List.filterMap_nil, List.append_nil]
  · simp only [Bool.not_eq_true] at hempty
    simp only [hempty, Bool.false_eq_true, ↓reduceIte, stableContextFast_eq]
    have hsC : (k.cells.filter fun f =>
        Footprints.respects .empty ((Footprints.FactKind.cell f).supportIn (stableContext G Γ))
          Footprints.Closed.top.fp) = stableCells G Γ k := rfl
    have hsL : (k.links.filter fun g =>
        Footprints.respects .empty ((Footprints.FactKind.link g).supportIn (stableContext G Γ))
          Footprints.Closed.top.fp) = stableLinks G Γ k := rfl
    have hsI : (k.indices.filter fun a =>
        a.fact.keeps .empty (stableContext G Γ) Footprints.Closed.top.fp) = stableIndices G Γ k := rfl
    rw [hsC, hsL, hsI]
    by_cases hnone : ((stableCells G Γ k).isEmpty && (stableLinks G Γ k).isEmpty && (stableIndices G Γ k).isEmpty) = true
    · simp only [hnone, ↓reduceIte]
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hnone
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnone
      simp only [withStable, h1, h2, h3, HeapFacts.shift, HeapLinks.pull, mapIndices,
        List.map_nil, List.flatMap_nil, List.filterMap_nil, List.filter_nil, List.append_nil]
    · simp only [Bool.not_eq_true] at hnone
      simp only [hnone, Bool.false_eq_true, ↓reduceIte, hnil, hcells, hlinks, hidx]
      rfl

/-- The stable cell facts and read links, as fact kinds. -/
def stableKinds (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : List Footprints.FactKind :=
  (stableCells G Γ k).map .cell ++ (stableLinks G Γ k).map .link

/-- A stable fact kind's support in the step's context `⊤` respects, and it
is a fact of the knowledge. -/
private theorem stableKinds_mem {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {F : Footprints.FactKind} (hF : F ∈ stableKinds G Γ k) :
    Footprints.respects .empty (F.supportIn (stableContext G Γ)) Footprints.Closed.top.fp = true ∧
      ((∃ f ∈ k.cells, F = .cell f) ∨ (∃ g ∈ k.links, F = .link g)) := by
  rcases List.mem_append.mp hF with hF | hF
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hf
    exact ⟨hr, .inl ⟨f, hm, rfl⟩⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hg
    exact ⟨hr, .inr ⟨g, hm, rfl⟩⟩

/-- **Stable facts survive every step.** Whatever a step's postcondition,
its input's stable links, stable cell facts and stable index facts hold of
every heap it returns in: each has a support in the step's context that
`⊤` respects, and every admissible transition keeps the context
(`stableContext_holds`, `TolerantFrames.frame_run_top`). -/
theorem withStable_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {k out : Knowledge} {ρ n W h t} {T : Fam}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePost (excOf G) T (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h') n W h t) :
    SafePost (excOf G) T (fun h' v => HeapKnowledge.Holds (withStable G Γ k out) ε (push v ρ) h') n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
  let s : TolerantFrames.IndexedHeap := ⟨n + 1, W, h, Nat.succ_pos n, hw, hh⟩
  have hctx : ∀ s', TolerantFrames.Admissible s s' → (stableContext G Γ).Holds ρ s.h s'.h :=
    fun _ ha => stableContext_holds (s := s) he ha
  have hkinds := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty)
    (I := fun F => F ∈ stableKinds G Γ k) (P := fun F => F.Holds)
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h)
    (S := fun F => F.supportIn (stableContext G Γ))
    (fun F _ => (Footprints.FactKind.supportsIn _ F).pullback TolerantFrames.indexed)
    (fun F hF => (stableKinds_mem hF).1)
    (Footprints.SepQuery.empty_sound _ _) (fun _ _ s' ha => hctx s' ha)
    (fun F hF => by
      rcases (stableKinds_mem hF).2 with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · intro f' hf'; rw [List.mem_singleton.mp hf']; exact hk.1 f hf
      · intro g' hg'; rw [List.mem_singleton.mp hg']; exact hk.2.2.1 g hg)
    (TolerantFrames.WorldReach.refl W) hw hh (SafePostExc.of_post (fun _ => trivial) hs)
  have hidx := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty)
    (I := fun a => a ∈ stableIndices G Γ k ∧ ∀ b, a.cond = some b → tagHolds .truthy (ρ b) = !a.negated)
    (P := fun a ρ h => a.fact.HoldsAt ε ρ h)
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h)
    (S := fun a => (a.fact.support? (stableContext G Γ)).getD [])
    (fun a ha => by
      have hkeep := (List.mem_filter.mp ha.1).2
      unfold IndexFact.keeps at hkeep
      split at hkeep
      · rename_i S hS
        rw [hS]
        exact (Footprints.IndexFact.support?_supports _ _ hS).pullback TolerantFrames.indexed
      · cases hkeep)
    (fun a ha => by
      have hkeep := (List.mem_filter.mp ha.1).2
      unfold IndexFact.keeps at hkeep
      split at hkeep
      · rename_i S hS
        rw [hS]
        exact hkeep
      · cases hkeep)
    (Footprints.SepQuery.empty_sound _ _) (fun _ _ s' ha => hctx s' ha)
    (fun a ha => hk.2.2.2.2.2 a (List.mem_filter.mp ha.1).1 ha.2)
    (TolerantFrames.WorldReach.refl W) hw hh hkinds
  replace hidx := hidx.post
  refine consequence (fun _ _ _ h => h) (fun h' v hq => ?_) hidx
  obtain ⟨⟨hout, hall⟩, hI⟩ := hq
  have hcells : HeapFacts.Holds (stableCells G Γ k) ρ h' := fun f hf =>
    hall (.cell f) (List.mem_append_left _ (List.mem_map_of_mem hf)) f (List.mem_singleton_self _)
  have hS : HeapLinks.Holds (stableLinks G Γ k) ρ h' := fun g hg =>
    hall (.link g) (List.mem_append_right _ (List.mem_map_of_mem hg)) g (List.mem_singleton_self _)
  have hpull := HeapLinks.pull_holds (pre := fun i => [i+1]) (τ := push v ρ) hS
    (fun i j hj => by simp at hj; subst hj; rfl)
  have hshift := HeapFacts.shift_holds (v := v) hcells
  have hidx' : IndexHolds ε (stableIndices G Γ k) ρ h' := fun a ha hc => hI a ⟨ha, hc⟩
  have hmap := mapIndices_holds (f := fun i => some (i+1)) (ρ' := push v ρ)
    (fun s t hst => by simp only [Option.some.injEq] at hst; subst hst; rfl) hidx'
  refine ⟨fun f hf => ?_, hout.2.1, fun g hg => ?_, hout.2.2.2.1, hout.2.2.2.2.1, fun a ha => ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact hout.1 f hf
    · exact hshift f (List.mem_filter.mp hf).1
  · rcases List.mem_append.mp hg with hg | hg
    · exact hout.2.2.1 g hg
    · exact hpull g (List.mem_filter.mp hg).1
  · rcases List.mem_append.mp ha with ha | ha
    · exact hout.2.2.2.2.2 a ha
    · exact hmap a (List.mem_filter.mp ha).1

/-- A checker whose every step also keeps its input's stable links and
stable cell facts. -/
@[nospecialize] def Checker.keepingStable [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    (base : Checker G images) : Checker G images where
  run := fun j k e codes sums => (base.run j k e codes sums).map (withStable G j.context k)
  select := fun j k e codes sums => (base.select j k e codes sums).map (withStable G j.context k)
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, h0, rfl⟩ := hc
    exact withStable_sound he hk hw hh (base.sound h0 hcodes hsums he hk hw hh href hρ)
  normal := base.normal
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, h0, -⟩ := hc
    exact base.normal_sound h0 hcodes hsums he hk hw hh href hn

/-! ### The base rules' normal effect -/

section BaseNormal
variable {ι : Type} [DecidableEq ι]

/-- An inspection's normal exit is within `{values: keep, spines: keep}`
(`inspect_frame`): reads, tests, arithmetic and
allocations of evaluated operands. -/
theorem inspection_keeps {Ξ T : Fam} {n W h t} (hs : Safe Ξ T n W h t) (hp : Purity.inspectTerm t = true)
    (hw : WorldAdm W) (hh : HeapOk n W h) :
    SafePost Ξ T (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h t :=
  inspect_frame hs hp hw hh fun _ _ hpre => ⟨Footprints.Closed.holds_empty.mpr hpre, trivial⟩

/-- The step's normal exit is within `{values: keep, spines: keep}` from `h`. -/
def KeepsPost (G : NormalGraph ι) (j : Sequent ι) (ρ : Env) (n : Nat) (W : WorldT n) (h : Heap) : Prop :=
  SafePost (excOf G) (meaning G j.type) (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h
    (instantiate 0 ρ j.term)

/-! ## Term shapes -/

/-- A pure term is an inspection. -/
theorem pure_inspect : ∀ {t : Tm}, Purity.pureTerm t = true → Purity.inspectTerm t = true := by
  intro t
  induction t using Tm.induct with
  | var => intro; rfl
  | _ =>
    intro hp
    first
      | (simp only [Purity.pureTerm, Purity.inspectTerm, Bool.and_eq_true] at hp ⊢; simp_all; done)
      | exact Purity.inspect_value (by simpa [Purity.pureTerm] using hp)

omit [DecidableEq ι] in
/-- A slot of the context holds a value, an inspection. -/
theorem slot_inspect {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env} {n : Nat} {W : WorldT n} {i : Nat}
    (he : EnvOk G Γ ρ n W) (hi : i < Γ.length) : Purity.inspectTerm (ρ i) = true :=
  Purity.inspect_value (meaning_value (he.2 i Γ[i] (List.getElem?_eq_getElem hi))).1

theorem slot_lt_of_any {Γ : List α} {i : Nat} {p : α → Bool} (h : (Γ[i]?).any p = true) : i < Γ.length := by
  cases hg : Γ[i]? with
  | none => rw [hg] at h; cases h
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

/-- **Creating a graph closure only extends the heap**: one step allocating
its two frames, to a value. -/
theorem created_keeps {Ξ T : Fam} {n : Nat} {W : WorldT n} {h : Heap} {ρ : Env} {arity E K start caps kind rest}
    (hs : Safe Ξ T n W h (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul))) :
    SafePost Ξ T (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h
      (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul)) := by
  cases n with
  | zero => exact hs
  | succ n =>
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with (⟨hv, _⟩ | ⟨_, hr, _⟩) | ⟨U, h', t', hx, hu, step, hh', hs'⟩
    · simp [instantiate, isVal] at hv
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at hr
      cases hr with | makeArg hg _ hr => obtain ⟨rfl, rfl⟩ := singleton_get hg; cases hr
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at step hs' ⊢
      obtain ⟨rfl, rfl⟩ := makeFn_step_inv rfl step
      exact Or.inr ⟨U, _, _, hx, hu, step, hh',
        refine_value rfl ⟨Footprints.Closed.holds_empty.mpr ⟨[.nul, .nul], by simp⟩, trivial⟩ hs'⟩

/-- **The base rule of a step other than a call or a write fixes the term's
shape**: the instantiated term is an inspection, or the term creates a graph
closure. -/
theorem base_shape {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hc : checkStepUsing G images j k e codes sums = some out) (hord : ∀ p, e ≠ .ordinary p)
    (hwr : ∀ i v R q, e ≠ .written i v R q)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) :
    Purity.inspectTerm (instantiate 0 ρ j.term) = true ∨
      ∃ arity E K start caps kind rest comp, j.term = .makeFn (.graph arity E K start caps kind rest comp) .nul := by
  have read : ∀ fld i, j.term = .readAt fld (.var i) → Purity.inspectTerm (ρ i) = true →
      Purity.inspectTerm (instantiate 0 ρ j.term) = true := fun fld i ht hi => by
    rw [ht]; simpa [instantiate, Purity.inspectTerm] using hi
  rw [checkStepUsing_eq] at hc
  cases e with
  | ordinary p => exact absurd rfl (hord p)
  | written i v R q => exact absurd rfl (hwr i v R q)
  | boundedWrite | boundedLengthWrite | boundedRead | ownIndexRead => simp at hc
  | pure e =>
    simp only at hc
    split at hc
    · rename_i hq
      exact .inl (inspect_instantiate (d := 0) (pure_inspect hq.2.2.2) (by simpa using hq.2.1) he)
    · cases hc
  | reading e =>
    simp only at hc
    split at hc
    · rename_i hq
      exact .inl (inspect_instantiate (d := 0) hq.2.2.2 (by simpa using hq.2.1) he)
    · cases hc
  | created e =>
    simp only at hc
    split at hc
    · split at hc
      · rename_i heq; exact .inr ⟨_, _, _, _, _, _, _, _, heq⟩
      · cases hc
    · cases hc
  | typedRead i e =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      have ht := readSlot_eq hr
      split at hc
      · rename_i hq
        obtain ⟨-, -, rfl, hany⟩ := hq
        exact .inl (read fld i' ht (slot_inspect he (slot_lt_of_any hany)))
      · split at hc
        · rename_i hq
          obtain ⟨-, -, rfl, hany⟩ := hq
          exact .inl (read fld i' ht (slot_inspect he (slot_lt_of_any hany)))
        · cases hc
    · cases hc
  | observedRead i R =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      split at hc
      · rename_i hq
        obtain ⟨rfl, hi, -⟩ := hq
        exact .inl (read fld i' (readSlot_eq hr) (slot_inspect he hi))
      · cases hc
    · cases hc
  | slicedRead tag q i e p =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      split at hc
      · rename_i hq
        obtain ⟨-, -, -, rfl, hany, -⟩ := hq
        exact .inl (read fld i' (readSlot_eq hr) (slot_inspect he (slot_lt_of_any hany)))
      · cases hc
    · cases hc
  | knownValue i R =>
    simp only at hc
    split at hc
    · rename_i hq
      obtain ⟨ht, hi, -⟩ := hq
      exact .inl (by rw [ht]; simpa [instantiate] using slot_inspect he hi)
    · cases hc
  | linkedRead i y p =>
    simp only at hc
    split at hc
    · rename_i fld i' B hr hB
      split at hc
      · rename_i hq
        obtain ⟨rfl, hl, -⟩ := hq
        obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp hl
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at hm
        obtain ⟨⟨⟨hal, -⟩, ha⟩, -⟩ := hm
        have hcell : ρ g.cell = ρ i' := HeapLinks.aliases_eq hk.2.2.1 hal
        have hgl := hk.2.2.1 g hg
        simp only [ha, Bool.false_eq_true, ite_false] at hgl
        have hobj : ∃ flds c oid, ρ i' = .objAt flds c oid := by
          split at hgl
          · obtain ⟨flds, c, oid, ho, -⟩ := hgl; exact ⟨flds, c, oid, hcell ▸ ho⟩
          · obtain ⟨flds, c, oid, -, ho, -⟩ := hgl; exact ⟨flds, c, oid, hcell ▸ ho⟩
        obtain ⟨flds, c, oid, ho⟩ := hobj
        exact .inl (read fld i' (readSlot_eq hr) (by rw [ho]; rfl))
      · cases hc
    · cases hc
  | allocated e =>
    simp only at hc
    split at hc
    · rename_i slots hs
      split at hc
      · rename_i hq
        obtain ⟨code, ht⟩ := allocationSlots_eq hs
        refine .inl (inspect_instantiate (d := 0) ?_ (by simpa using hq.2.1) he)
        rw [ht]; simp [Purity.inspectTermList_eq_all, Purity.inspectTerm]
      · cases hc
    · split at hc
      · rename_i d a b hm
        split at hc
        · rename_i hq
          obtain ⟨-, -, ha, hb⟩ := hq
          rcases mergeSlots_eq hm with ht | ht <;> rw [ht] <;>
            simp [instantiate, Purity.inspectTerm, slot_inspect he ha, slot_inspect he hb]
        · cases hc
      · split at hc
        · rename_i slots hs
          split at hc
          · rename_i hq
            obtain ⟨-, -, hin⟩ := hq
            refine .inl ?_
            rw [spineSlots_eq hs]
            simp only [instantiate, instantiateArgs_eq_map, Purity.inspect_arrLit_iff, List.map_map,
              List.all_eq_true, List.mem_map]
            rintro _ ⟨i, hi, rfl⟩
            have hv := (meaning_value (he.2 i _ (List.getElem?_eq_getElem (hin i hi)))).1
            simp only [Function.comp, instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero]
            exact Purity.inspect_value hv
          · cases hc
        · cases hc

/-- **The base rule of a step other than a call or a write keeps the heap on
its normal exit.** -/
theorem base_keeps {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hc : checkStepUsing G images j k e codes sums = some out) (hord : ∀ p, e ≠ .ordinary p)
    (hwr : ∀ i v R q, e ≠ .written i v R q) (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) : KeepsPost G j ρ n W h := by
  have hs := erase (checkStep_sound hc hcodes hsums he hk hw hh href
    fun ⟨i, v, R, q, hq⟩ => absurd hq (hwr i v R q))
  rcases base_shape hc hord hwr he hk with hi | ⟨_, _, _, _, _, _, _, _, ht⟩
  · exact inspection_keeps hs hi hw hh
  · unfold KeepsPost; rw [ht] at hs ⊢; exact created_keeps hs

/-- **The normal effect of a step's base rule** (the note, §5, Theorem
"Tolerant frame": the effect a Frame reads): an ordinary step and a write
may change any location; every other base rule fixes an inspection or a
closure's creation (`base_shape`), whose normal exit keeps every old
location (`base_keeps`). -/
def stepsNormal (e : StepEvidence ι) : Footprints.Closed :=
  match e with
  | .ordinary _ | .written .. | .boundedWrite .. | .boundedLengthWrite .. | .boundedRead .. | .ownIndexRead .. => .top
  | _ => .empty

omit [DecidableEq ι] in
/-- A step's base rule of empty normal effect is neither an ordinary step nor
a write. -/
theorem stepsNormal_empty {e : StepEvidence ι} (hn : stepsNormal e = Footprints.Closed.empty) :
    (∀ p, e ≠ .ordinary p) ∧ ∀ i v R q, e ≠ .written i v R q := by
  cases e <;> first
    | exact absurd hn Footprints.Closed.top_ne_empty
    | exact ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

end BaseNormal

/-- The steps' own rules, without the stable links every step keeps. -/
@[nospecialize] def Checker.steps [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) : Checker G images where
  run := fun j k e codes sums => checkStepResult G images j k e codes sums
  select := fun j k e codes sums => checkStepResult G images j k e codes sums (tree := false)
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    exact checkStep_sound hc hcodes hsums he hk hw hh href fun _ => hρ
  normal := fun _ _ e _ _ => stepsNormal e
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    obtain ⟨hord, hwr⟩ := stepsNormal_empty hn
    exact base_keeps hc hord hwr hcodes hsums he hk hw hh href


/-- Descriptor-aware ordinary expressions use the same heap-forgetting rule
as ordinary calls. Other effect rules retain their existing checks. A read
summary's comparisons are the ordinary checker's, which the body's rule
admits (`ordinary`). -/
@[nospecialize] def Checker.subtypingSteps [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (subtyping : BodySubtyping G)
    (ordinary : ∀ {A B p}, PositiveCertificates.checkUsing G images A B p = true → subtyping.check A B p = true) :
    Checker G images where
  run := fun j k step codes sums => match step with
    | .ordinary e =>
      (CheckResult.ofBool (decide (claim e = j ∧ checkScope j.context.length j.term = true) &&
        checkTreeWith G images subtyping.check e codes sums)).bind fun _ => pure (ordinaryOutput k)
    | step => checkStepResult G images j k step codes sums
  sound := by
    intro j k step out codes sums checked hcodes hsums ε ρ n W h he hk hw hh href hρ
    cases step with
    | ordinary e =>
      simp only [CheckResult.value_bind_const, CheckResult.accepted_ofBool] at checked
      change (if decide (claim e = j ∧ checkScope j.context.length j.term = true) &&
        checkTreeWith G images subtyping.check e codes sums then some (ordinaryOutput k) else none) = some out at checked
      split at checked
      · rename_i tests
        simp only [Bool.and_eq_true, decide_eq_true_eq] at tests
        cases checked
        have typed := checkTreeWith_sound subtyping e tests.2 hcodes hsums ordinary
        rw [tests.1.1] at typed
        exact ordinary_sound typed he hk hw hh href
      · cases checked
    | _ => exact checkStep_sound checked hcodes hsums he hk hw hh href fun _ => hρ
  normal := fun _ _ e _ _ => stepsNormal e
  normal_sound := by
    intro j k step out codes sums checked hcodes hsums ε ρ n W h he hk hw hh href hn
    obtain ⟨hord, hwr⟩ := stepsNormal_empty hn
    cases step with
    | ordinary e => exact absurd rfl (hord e)
    | _ => exact base_keeps checked hord hwr hcodes hsums he hk hw hh href

end Verification.HeapExpressionRules

