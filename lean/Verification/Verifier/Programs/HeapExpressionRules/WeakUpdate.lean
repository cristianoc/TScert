module

public import Verification.Verifier.Programs.HeapExpressionRules.SpineApartness

@[expose] public section

namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-! ## A field's contents across a write (`weak-update`)

The tolerant frame theorem for a cell fact `y.f ∈ V`: its support is the
location `y.f`, at the change "into `V`" (the location keeps its value or
comes to hold one of `V`). A write's effect states the locations it changes
(`changed`) and, where it is known, a set `C` holding every value a changed
location may come to hold, a spine's change into a spine aside: a location
holding a spine meets `V` only where every spine does (`IntoContents`). The effect respects the support
where the two are apart (`apart`) or where `C ⊆ V` (`cellKept`); every write
the pass checks states its effect so and keeps its cell facts by
`keptCells_holds`. -/

/-- A change from `h` to `h'` that leaves each old location's value, or
replaces an array spine by an array spine, or changes a location of
`changed` to a value of `C` where `C` is known. -/
def IntoContents (changed : Nat → Prop) (C : Option ValueSets.ValueSet) (h h' : Heap) : Prop :=
  ∀ (l : Nat) (w : Tm), h[l]? = some w → h'[l]? = some w ∨
    (∃ xs ys, w = .arr xs ∧ h'[l]? = some (.arr ys)) ∨
    (changed l ∧ ∃ u, h'[l]? = some u ∧ ∀ R, C = some R → R.mem u = true)

/-- Whether a change into `C` respects a cell fact's support: the fact is
known apart from the change (`apart`), or its contents hold every value of
`C`. -/
def cellKept (apart : HeapFacts.Fact → Bool) (C : Option ValueSets.ValueSet) (f : HeapFacts.Fact) : Bool :=
  apart f || match C with
    | some R => R.le f.contents
    | none => false

/-- The cell facts a change into `C` respects, renamed past the step's
result. -/
def keptCells (apart : HeapFacts.Fact → Bool) (C : Option ValueSets.ValueSet) (cells : HeapFacts.Facts) :
    HeapFacts.Facts :=
  (cells.filter (cellKept apart C)).map fun f => { f with slot := f.slot + 1 }

/-- **Weak update** (the tolerant frame for cell facts): a cell fact whose
support a change respects holds after it. -/
theorem keptCells_holds {apart : HeapFacts.Fact → Bool} {C : Option ValueSets.ValueSet}
    {cells : HeapFacts.Facts} {changed : Nat → Prop} {ρ : Env} {h h' : Heap} {u : Tm}
    (hk : HeapFacts.Holds cells ρ h) (hc : IntoContents changed C h h')
    (hapart : ∀ f ∈ cells, apart f = true → ∀ flds c oid l, ρ f.slot = .objAt flds c oid →
      flds.lookup f.field = some l → ¬ changed l) :
    HeapFacts.Holds (keptCells apart C cells) (push u ρ) h' := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hfm, hkept⟩ := List.mem_filter.mp hf
  obtain ⟨flds, c, oid, w, hρ, hr, hm⟩ := hk f hfm
  suffices hv : ∃ v, ReadGave flds f.field h' v ∧ f.contents.mem v = true by
    obtain ⟨v, hrv, hmv⟩ := hv
    exact ⟨flds, c, oid, v, by simpa [push] using hρ, hrv, hmv⟩
  unfold ReadGave at hr
  cases hl : flds.lookup f.field with
  | none =>
    rw [hl] at hr
    exact ⟨w, by unfold ReadGave; rw [hl]; exact hr, hm⟩
  | some l =>
    rw [hl] at hr
    rcases hc l w hr with hw | ⟨xs, ys, rfl, hys⟩ | ⟨hch, u', hu', hR⟩
    · exact ⟨w, by unfold ReadGave; rw [hl]; exact hw, hm⟩
    · exact ⟨.arr ys, by unfold ReadGave; rw [hl]; exact hys, by simpa [ValueSets.ValueSet.mem] using hm⟩
    · unfold cellKept at hkept
      rcases Bool.or_eq_true_iff.mp hkept with ha | hle
      · exact absurd hch (hapart f hfm ha flds c oid l hρ hl)
      · cases hC : C with
        | none => rw [hC] at hle; cases hle
        | some R =>
          rw [hC] at hle
          exact ⟨u', by unfold ReadGave; rw [hl]; exact hu', ValueSets.ValueSet.le_sound hle (hR R hC)⟩

/-- **A field write's frame** (the note *Tolerant frames*, Frame): the
location of the key `fld` of slot `i`'s object, at any change. -/
def writeFrame (i : Nat) (fld : PropKey) : Footprints.Footprint := [(.field i fld, .any)]

/-- **A field write is within its frame**: it changes the written location
alone and keeps the heap's length. -/
theorem writeFrame_post {ρ : Env} {h : Heap} {i : Nat} {fld : PropKey} {flds : List (PropKey × Nat)}
    {c : CallCode} {oid l : Nat} (b : Val) (hl : ρ i = .objAt flds c oid) (hfd : flds.lookup fld = some l) :
    Footprints.Post (writeFrame i fld) ρ h (h.set l b) := by
  refine ⟨by simp, fun l0 v hv => ?_⟩
  by_cases h0 : l0 = l
  · subst h0
    refine ⟨b, ?_, .inr ⟨_, List.mem_singleton_self _, ?_, trivial⟩⟩
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv).1]
    · simp [Footprints.Region.mem, hl, Footprints.fieldsOf, hfd]
  · exact ⟨v, by rw [List.getElem?_set_ne (Ne.symm h0)]; exact hv, .inl rfl⟩

/-- Whether a write keeps an index atom by its frame alone: the change rule
of `keptIndicesWith` does not keep it, and the write's frame respects a
support of its fact under the knowledge's query (`IndexFact.keeps`, the
note's Frame). -/
def frameKept (k : Knowledge) (i : Nat) (fld : PropKey) (chg : Changes) (first stable : Nat → String → Bool)
    (a : IndexAtom) : Bool :=
  !(a.fact.keptWith chg first || a.fact.everyKept chg first) &&
    a.fact.keeps (Footprints.knowledgeQuery k) (.ofFirst stable) (writeFrame i fld)

/-- A write keeps the cell observations it respects (`keptCells`: about
locations known distinct from the written one, or whose contents hold every
value `R` admits for the written one, `weak-update`), establishes its new
contents where the
written value is a known primitive (`R`), states that reading the field from
the receiver gives the written slot's value (a read link, `write-link`), and
retains immutable values already read into slots. An index atom is kept
where `chg` keeps it, its first locations kept by separation or
`write-sibling`, or stable (`stable`, `stable-first`), or where the write's
frame respects its support (`frameKept`). -/
def writeOutput (k : Knowledge) (i v : Nat) (fld : PropKey) (R : Option ValueSets.ValueSet)
    (chg : Changes) (stable : Nat → String → Bool) : Knowledge :=
  HeapKnowledge.withReadAtoms ⟨(R.map fun R => (HeapLinks.aliases k.links i).map (fun j => (⟨j+1,R,fld⟩ : Fact))).getD [] ++
      keptCells (fun f => writeKeeps k i fld f.slot f.field) R k.cells,
    ⟨0,{ nul := true },valueField⟩ :: HeapFacts.shift k.values,
    ⟨i+1, v+1, false, fld, false⟩ ::
      HeapLinks.pull (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field) (fun i => [i+1]),
    HeapSeparation.shift k.separation, [],
    HeapKnowledge.shiftIndices
      (HeapKnowledge.keptIndicesWith chg (fun s g => writeKeeps k i fld s (.str g) || stable s g)
          k.indices ++
        k.indices.filter (frameKept k i fld chg (fun s g => writeKeeps k i fld s (.str g) || stable s g) stable) ++
        k.indices.filter (fieldEvery k.indices chg (fun s g => writeKeeps k i fld s (.str g))
          (pick (HeapLinks.aliases k.links) (intSlot k.indices) v)))⟩

/-- `writeKeeps` reusing a precomputed `LinkClasses.closure` map `M` and
short-circuiting on `g != fld` before querying `HeapSeparation.apartBy`. -/
def writeKeepsFast (M : Nat → List Nat) (sep : HeapSeparation.Separation)
    (i : Nat) (fld : PropKey) (s : Nat) (g : PropKey) : Bool :=
  g != fld || HeapSeparation.apartBy M sep i fld s g

private theorem writeKeepsFast_eq (k : Knowledge) (i : Nat) (fld : PropKey) (s : Nat) (g : PropKey) :
    writeKeepsFast (Partitions.cls (LinkClasses.closure k.links)) k.separation i fld s g =
      writeKeeps k i fld s g := by
  unfold writeKeepsFast writeKeeps
  exact Bool.or_comm _ _

/-- Fast `@[csimp]` implementation of `writeOutput`: hoists
`LinkClasses.closure`, `Footprints.knowledgeQuery`, and `pick` strictly out of
the per-cell, per-link, and per-index filters. -/
def writeOutputFast (k : Knowledge) (i v : Nat) (fld : PropKey) (R : Option ValueSets.ValueSet)
    (chg : Changes) (stable : Nat → String → Bool) : Knowledge :=
  let M : Nat → List Nat := Partitions.cls (LinkClasses.closure k.links)
  let q : Footprints.SepQuery := Footprints.knowledgeQuery k
  let wk : Nat → PropKey → Bool := writeKeepsFast M k.separation i fld
  let wkStr : Nat → String → Bool := fun s g => wk s (.str g)
  let first : Nat → String → Bool := fun s g => wkStr s g || stable s g
  let rc : Footprints.ReadContext := .ofFirst stable
  let wf : Footprints.Footprint := writeFrame i fld
  let picked : Nat := pick (HeapLinks.aliases k.links) (intSlot k.indices) v
  HeapKnowledge.withReadAtoms ⟨(R.map fun R => (HeapLinks.aliases k.links i).map (fun j => (⟨j+1,R,fld⟩ : Fact))).getD [] ++
      keptCells (fun f => wk f.slot f.field) R k.cells,
    ⟨0,{ nul := true },valueField⟩ :: HeapFacts.shift k.values,
    ⟨i+1, v+1, false, fld, false⟩ ::
      HeapLinks.pull (k.links.filter fun g => g.alias || wk g.cell g.field) (fun i => [i+1]),
    HeapSeparation.shift k.separation, [],
    HeapKnowledge.shiftIndices
      (HeapKnowledge.keptIndicesWith chg first k.indices ++
        k.indices.filter (fun a => !(a.fact.keptWith chg first || a.fact.everyKept chg first) &&
          a.fact.keeps q rc wf) ++
        k.indices.filter (fun a => fieldEvery k.indices chg wkStr picked a))⟩

@[csimp] theorem writeOutput_eq_fast : @writeOutput = @writeOutputFast := by
  funext k i v fld R chg stable
  unfold writeOutput writeOutputFast frameKept
  have hwk : writeKeepsFast (Partitions.cls (LinkClasses.closure k.links)) k.separation i fld =
      writeKeeps k i fld := by
    funext s g; exact writeKeepsFast_eq k i fld s g
  simp only [hwk]

/-- **A kept location differs from the written one**: a separation fact
states it, or `write-sibling`: the two are slots under different keys, so
locations of different keys (`Footprints.slotRole_key`). -/
theorem writeKeeps_ne {k : Knowledge} {i : Nat} {fld g : PropKey}
    {s : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {flds flds0 : List (PropKey × Nat)} {c c0 : CallCode}
    {oid oid0 l l0 : Nat} (hk : HeapKnowledge.Holds k ε ρ h) (hρ : RootsOk W ρ)
    (hw : writeKeeps k i fld s g = true)
    (hl : ρ i = .objAt flds c oid) (hfd : flds.lookup fld = some l)
    (hs0 : ρ s = .objAt flds0 c0 oid0) (hfd0 : flds0.lookup g = some l0) : l ≠ l0 := by
  have hM : ∀ x, ∀ y ∈ Partitions.cls (LinkClasses.closure k.links) x, ρ y = ρ x :=
    fun _ _ hy => (LinkClasses.gen_sound hk.2.2.1 (LinkClasses.mem_cls_closure.mp hy)).symm
  unfold writeKeeps at hw
  rcases Bool.or_eq_true_iff.mp hw with ha | hgf
  · exact HeapSeparation.apartBy_sound hM ha hk.2.2.2.1 hl hfd hs0 hfd0
  · intro heq
    subst heq
    have h1 := Footprints.slotRole_of_refs (hρ i) (k := fld) (by rw [hl]; exact hfd)
    have h2 := Footprints.slotRole_of_refs (hρ s) (k := g) (by rw [hs0]; exact hfd0)
    have hgf' : g ≠ fld := by simpa using hgf
    rcases hr : roleAt W l with _ | role
    · rw [hr] at h1; cases h1
    · rw [hr] at h1 h2
      cases role with
      | mk b o =>
        cases b with
        | field key => simp only [SlotRole] at h1 h2; exact hgf' (h2.1.trans h1.1.symm)
        | cell key => simp only [SlotRole] at h1 h2; exact hgf' (h2.1.trans h1.1.symm)
        | spine f => cases f <;> simp only [SlotRole] at h1 h2 <;> first | exact hgf' (h2.trans h1.symm) | exact h1.elim
        | _ => simp [SlotRole] at h1

theorem write_inv {f h a b h' t} (ha : isVal a = true) (hb : isVal b = true)
    (hs : Step h (.writeAt f a b) h' t) :
    ∃ flds c oid l, a = .objAt flds c oid ∧ flds.lookup f = some l ∧ l < h.length ∧
      h' = h.set l b ∧ t = .nul := by
  cases hs with
  | writeC1 hs => exact False.elim (value_no_step ha hs)
  | writeC2 _ hs => exact False.elim (value_no_step hb hs)
  | writeField _ hf hl => exact ⟨_,_,_,_,rfl,hf,hl,rfl,rfl⟩

/-- The ordinary typing proof guarantees a writable location. An old observation
is unnecessary: the postcondition depends only on the value being written. -/
theorem write_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i j fld R A ρ n W h}
    (ht : HasTyUsing G images Γ (.writeAt fld (.var i) (.var j)) A) (hi : i < Γ.length) (hj : j < Γ.length)
    (hr : valuesAt G Γ k j = R)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.writeAt fld (ρ i) (ρ j))) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (writeOutput k i j fld R
        (fieldChanges G (expand G (Γ.getD i [])) fld) (stableFirst G Γ)) ε (push v ρ) h')
      n W h (.writeAt fld (ρ i) (ρ j)) := by
  have hvv : isVal (ρ j) = true :=
    (meaning_value (he.2 j Γ[j] (List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩))).1
  have hiv := (meaning_value (he.2 i Γ[i] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
  have hs : Safe (excOf G) (meaning G A) n W h (.writeAt fld (ρ i) (ρ j)) := by
    simpa [instantiate] using ht.sound n W h ρ he hw hh (by simpa [instantiate] using href)
  cases n with
  | zero => exact href
  | succ n =>
    have step := hs.2
    rcases step with (⟨hbad,_⟩ | ⟨_,hr,_⟩) | ⟨U,h',t',hx,hu,step,hh',hs'⟩
    · contradiction
    · cases hr with
      | writeC1 hr => rw [raises_not_val hr] at hiv; contradiction
      | writeC2 _ hr => rw [raises_not_val hr] at hvv; contradiction
    · obtain ⟨flds,c,oid,l,hl,hfd,hlt,rfl,rfl⟩ := write_inv hiv hvv step
      -- At budget one the step ends the observed run: no heap is observed after it.
      cases n with
      | zero => exact ⟨href, .inr ⟨U, _, _, hx, hu, step, hh', hs'⟩⟩
      | succ m =>
      rw [hl] at hs ⊢
      apply one_step rfl rfl (.writeField hvv hfd hlt) _ hs
      have hindex : HeapKnowledge.IndexHolds ε (HeapKnowledge.shiftIndices (HeapKnowledge.keptIndicesWith
          (fieldChanges G (expand G (Γ.getD i [])) fld)
          (fun s g => writeKeeps k i fld s (.str g) ||
            stableFirst G Γ s g)
          k.indices ++
          k.indices.filter (frameKept k i fld (fieldChanges G (expand G (Γ.getD i [])) fld)
            (fun s g => writeKeeps k i fld s (.str g) || stableFirst G Γ s g) (stableFirst G Γ)) ++
          k.indices.filter (fieldEvery k.indices (fieldChanges G (expand G (Γ.getD i [])) fld)
            (fun s g => writeKeeps k i fld s (.str g))
            (pick (HeapLinks.aliases k.links) (intSlot k.indices) j))))
          (push .nul ρ) (h.set l (ρ j)) := by
        obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l], List.getElem?_eq_getElem hlt⟩
        have hRef : meaning G (Γ.getD i []) (m + 1 + 1) W (ρ i) :=
          he.2 i (Γ.getD i []) (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        have hc := set_changes (b := ρ j) hu (fieldChanges_alters hRef hh hl hfd hu) (fieldChanges_spine _ _ _)
        have hf : FirstKept (fun s g => writeKeeps k i fld s (.str g))
            ρ h (h.set l (ρ j)) := by
          intro s g fs cd o l0 v hfirst hs0 hl0 hv
          rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hfirst hl hfd hs0 hl0)]
          exact hv
        have hstable : FirstKept (stableFirst G Γ) ρ h (h.set l (ρ j)) := by
            intro s g fs cd o l0 w hsf hs0 hl0 hw0
            unfold stableFirst at hsf
            split at hsf
            · rename_i A hA
              obtain hv0 | hv0 | ⟨flds0, oid0, hv0, hst⟩ := stableFieldPresent_at hsf (he.2 s A hA)
              · rw [hs0] at hv0; cases hv0
              · rw [hs0] at hv0; cases hv0
              rw [hs0] at hv0; cases hv0
              obtain ⟨c0, u0, hlk, hcs⟩ := hst.present hl0
              have h0 := hh.stable_value (Nat.zero_lt_succ (m + 1)) hlk hcs
              rw [hw0] at h0; cases h0
              exact hh'.stable_value (Nat.zero_lt_succ m)
                (WExt_lookup hx (lookup_trunc (Nat.le_succ (m + 1)) W l0 c0 hlk)) (hcs.restrict (Nat.le_succ (m + 1)))
            · cases hsf
        refine HeapKnowledge.shiftIndices_holds fun a ha hcond => ?_
        rcases List.mem_append.mp ha with ha | ha
        rcases List.mem_append.mp ha with ha | ha
        · exact HeapKnowledge.keptIndicesWith_holds hk.2.2.2.2.2 hc (HeapKnowledge.firstKept_or hf hstable)
            a ha hcond
        · obtain ⟨ha, hkeep⟩ := List.mem_filter.mp ha
          simp only [frameKept, Bool.and_eq_true] at hkeep
          exact Footprints.IndexFact.keeps_sound hkeep.2 (Footprints.knowledgeQuery_sound hk hh hρ)
            (writeFrame_post (ρ j) hl hfd) (Footprints.ReadContext.ofFirst_holds hstable)
            (hk.2.2.2.2.2 a ha hcond)
        · obtain ⟨ha, hkeep⟩ := List.mem_filter.mp ha
          have hv := pick_eq (fun a b hab => HeapLinks.aliases_eq hk.2.2.1 hab) (p := intSlot k.indices) j
          have hout := fieldEvery_holds hk.2.2.2.2.2 (by simpa only [hv] using hc)
            (by simpa only [hv] using hf) hlt (hk.2.2.2.2.2 a ha hcond) hkeep
          simpa only [hv] using hout
      -- A link kept by the write reads a location other than the written one.
      have hkept : HeapLinks.Holds (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field)
          ρ (h.set l (ρ j)) := by
        intro g hg
        obtain ⟨hg, hkg⟩ := List.mem_filter.mp hg
        have hold := hk.2.2.1 g hg
        by_cases ha : g.alias = true
        · simpa [ha] using hold
        · have hw : writeKeeps k i fld g.cell g.field = true := by simpa [ha] using hkg
          simp only [ha, ite_false, Bool.false_eq_true] at hold ⊢
          split at hold
          · rename_i hop
            simp only [hop, ite_true]
            obtain ⟨flds0, c0, oid0, hs0, hr⟩ := hold
            refine ⟨flds0, c0, oid0, hs0, ?_⟩
            unfold ReadGave at hr ⊢
            split at hr
            · rename_i l0 hfd0
              rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hw hl hfd hs0 hfd0)]
              exact hr
            · exact hr
          · rename_i hop
            simp only [hop, ite_false, Bool.false_eq_true]
            obtain ⟨flds0, c0, oid0, l0, hs0, hfd0, hr⟩ := hold
            exact ⟨flds0, c0, oid0, l0, hs0, hfd0,
              by rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hw hl hfd hs0 hfd0)]; exact hr⟩
      have hlinks : HeapLinks.Holds (⟨i+1, j+1, false, fld, false⟩ ::
          HeapLinks.pull (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field) (fun i => [i+1]))
          (push .nul ρ) (h.set l (ρ j)) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨flds, c, oid, l, by simpa [push] using hl, hfd, by simp [push, hlt]⟩
        · exact HeapLinks.pull_holds hkept (fun a b hb => by simp at hb; subst hb; rfl) g hg
      apply HeapKnowledge.withReadAtoms_holds
      refine ⟨?_,?_,hlinks,
        (HeapKnowledge.shift_holds (v := .nul) hk).2.2.2.1, HeapKnowledge.elemsHolds_nil _ _, hindex⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · cases hR : R with
          | none => simp [hR] at hf
          | some R' =>
            rw [hR] at hf
            have hv := valuesAt_sound (hR ▸ hr) he hk
            obtain ⟨slot,hs,rfl⟩ := List.mem_map.mp (by simpa using hf)
            have heq := HeapLinks.aliases_eq hk.2.2.1 hs
            exact ⟨flds,c,oid,ρ j,heq.trans hl,ReadGave.present hfd (write_new hlt),hv⟩
        · refine keptCells_holds (changed := (· = l)) hk.1 (fun l0 w hw => ?_)
            (fun g _ hg flds0 c0 oid0 l0 hs0 hfd0 hl0 => writeKeeps_ne hk hρ hg hl hfd hs0 hfd0 hl0.symm) f hf
          by_cases hl0 : l0 = l
          · subst hl0
            exact .inr (.inr ⟨rfl, ρ j, write_new hlt, fun R' hR' => valuesAt_sound (hR' ▸ hr) he hk⟩)
          · exact .inl (by rw [List.getElem?_set_ne (Ne.symm hl0)]; exact hw)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · rfl
        · exact (HeapKnowledge.shift_holds (v := .nul) hk).2.1 f hf

export Purity (pureTerm pure_step)

theorem pure_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : pureTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : pureTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d <;>
    simp_all [pureTerm,isVal,instantiate,checkScope,Nat.add_assoc]
  case var i =>
    split
    · rfl
    · have hi : i - d < Γ.length := by omega
      have hv := (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
      cases h : ρ (i-d) <;> simp_all [pureTerm,isVal]

/-- Any heap predicate that survives heap extension can be framed across a
checked pure computation. -/
theorem pure_frame {T Q} : ∀ {n W h t}, Safe Ξ T n W h t → pureTerm t = true →
    (∀ h', h.IsPrefix h' → ∀ v, Q h' v) → SafePost Ξ T Q n W h t := by
  intro n; induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hs hp hq
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh,hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq h (List.prefix_refl h) t⟩)
    · exact Or.inl (Or.inr hr)
    · obtain ⟨hpre,hp'⟩ := pure_step step hp
      exact Or.inr ⟨U,_,t',hx,hu,step,hh,ih hs hp' fun h'' hh'' v => hq h'' (hpre.trans hh'') v⟩

/-- A variable copy records the observation justified by its current facts
or its value type, retaining the copy's equality and read links. -/
def copyValue (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (i : Nat) : Knowledge :=
  match valuesAt G Γ k i with
  | some R => withResult (copy k i) R
  | none => copy k i

theorem copyValue_holds {G : NormalGraph ι} {Γ k i ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) :
    HeapKnowledge.Holds (copyValue G Γ k i) ε (push (ρ i) ρ) h := by
  unfold copyValue
  split
  · rename_i R hr
    exact result_holds (copy_holds hk) (valuesAt_sound hr he hk)
  · exact copy_holds hk

def pureOutput (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → Knowledge
  | .var i => copyValue G Γ k i
  | .nul => withResult (HeapKnowledge.shift k) { nul := true }
  | .undef => withResult (HeapKnowledge.shift k) { undef := true }
  | .tru => withResult (HeapKnowledge.shift k) { tru := true }
  | .fls => withResult (HeapKnowledge.shift k) { fls := true }
  | _ => HeapKnowledge.shift k

theorem pure_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images Γ t A) (hp : pureTerm t = true)
    (hc : checkScope Γ.length t = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (pureOutput G Γ k t) ε (push v ρ) h')
      n W h (instantiate 0 ρ t) := by
  have hs := ht.sound n W h ρ he hw hh href
  have hpClosed := pure_instantiate (d := 0) hp hc he
  cases t <;> simp only [pureTerm,isVal] at hp
  case var i =>
    have hi : i < Γ.length := by simpa [checkScope] using hc
    have hv := meaning_value (he.2 i Γ[i] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))
    simpa [instantiate,pureOutput] using
      refine_value hv.1 (copyValue_holds he hk) (show Safe (excOf G) (meaning G A) n W h (ρ i) by simpa [instantiate] using hs)
  all_goals first
    | exact pure_frame hs hpClosed (fun _ hpre _ => HeapKnowledge.shift_holds
        (Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr hpre)))
    | exact refine_value rfl (result_holds (HeapKnowledge.shift_holds hk) rfl) hs
    | exact refine_value rfl (HeapKnowledge.shift_holds hk) hs

export Purity (readTerm read_step read_value)

/-- A heap that meets an admissible world, above level zero, holds values:
every location has a contract, and a contract admits only values. -/
theorem heap_values {n W h} (hw : WorldAdm W) (hh : HeapOk (n+1) W h) :
    ∀ (l : Nat) (v : Tm), h[l]? = some v → isVal v = true := by
  intro l v hl
  have hlt : l < (toList W).length := by
    have := (List.getElem?_eq_some_iff.mp hl).1; rw [← hh.1.1]; exact this
  obtain ⟨c, hc⟩ : ∃ c, lookup W l = some c :=
    ⟨_, by simp only [lookup]; exact List.getElem?_eq_getElem hlt⟩
  obtain ⟨u, hu, hmem⟩ := hh.1.2 l c hc
  rw [hl] at hu; cases hu
  exact (hw l c hc).2 0 (by omega) _ v (hmem 0 (by omega))

theorem read_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : readTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : readTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d <;>
    simp_all [readTerm,isVal,instantiate,checkScope]
  case var i =>
    split
    · rfl
    · have hi : i - d < Γ.length := by omega
      have hv := (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
      exact read_value hv

/-- Substituting the environment's values for the free slots keeps an
inspection: a slot becomes the value it holds. -/
theorem inspect_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : Purity.inspectTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : Purity.inspectTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · simp [Purity.inspectTerm]
    · have hi : i - d < Γ.length := by simp [checkScope] at hc; omega
      exact Purity.inspect_value
        (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
  all_goals
    simp only [Purity.inspect_makeAt_iff, Purity.inspect_arrLit_iff, Purity.inspectTerm,
      Purity.inspectTermList_eq_all, instantiate, instantiateArgs_eq_map, List.all_eq_true,
      List.mem_map, Bool.and_eq_true, checkScope, checkScopes_iff] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

/-- **Inspections keep the heap.** A read changes no location and an
allocation appends fresh ones, so the heap an inspection ends with extends the
one it starts from, and a predicate of every extension holds where it ends. -/
theorem inspect_frame {T Q} : ∀ {n W h t}, Safe Ξ T n W h t → Purity.inspectTerm t = true →
    WorldAdm W → HeapOk n W h → (∀ h' v, h.IsPrefix h' → Q h' v) → SafePost Ξ T Q n W h t := by
  intro n; induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hs hp hw hh hq
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh',hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq h t (List.prefix_refl h)⟩)
    · exact Or.inl (Or.inr hr)
    · obtain ⟨hpre, hp'⟩ := Purity.inspect_step step hp (heap_values hw hh)
      exact Or.inr ⟨U,h',t',hx,hu,step,hh',ih hs hp' hu hh' (fun h'' v he => hq h'' v (hpre.trans he))⟩

/-- **Every heap fact survives a step whose effect is empty**: the tolerant
frame at the support `all` (`Footprints.knowledge_frame_empty`). -/
theorem knowledge_extend {k : Knowledge} {ρ h h'} (hk : HeapKnowledge.Holds k ε ρ h)
    (hpre : h.IsPrefix h') : HeapKnowledge.Holds k ε ρ h' :=
  Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr hpre)

theorem reading_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images Γ t A) (hp : Purity.inspectTerm t = true)
    (hc : checkScope Γ.length t = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (instantiate 0 ρ t) :=
  inspect_frame (ht.sound n W h ρ he hw hh href) (inspect_instantiate (d := 0) hp (by simpa using hc) he) hw hh
    (fun _ _ hpre => knowledge_extend (HeapKnowledge.shift_holds hk) hpre)

/-- Creating graph code allocates a fresh bag without running its code or
invalidating knowledge about existing cells: its captures are slots, already
values. -/
theorem graphCreation_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {Γ k arity E K start caps kind rest A ρ n W h}
    (ht : HasTyUsing G images Γ (.makeFn (.graph arity E K start caps kind rest comp) .nul) A) (he : EnvOk G Γ ρ n W)
    (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul)) := by
  have hs := ht.sound n W h ρ he hw hh href
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, _⟩ | ⟨_,hr,_⟩) | ⟨U,h',t',hx,hu,step,hh',hs'⟩
    · simp [instantiate,isVal] at hv
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at hr
      cases hr with | makeArg hg _ hr => obtain ⟨rfl, rfl⟩ := singleton_get hg; cases hr
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at step hs' ⊢
      obtain ⟨rfl,rfl⟩ := makeFn_step_inv rfl step
      exact Or.inr ⟨U,_,_,hx,hu,step,hh',
        refine_value rfl (HeapKnowledge.shift_holds (knowledge_extend hk
          ⟨_, (List.append_assoc h [_] [_]).symm⟩)) hs'⟩

/-- The field an operation names, read off the term rather than supplied by the
producer, so evidence cannot claim a fact about a field the program never
touched. -/
def readSlot : Tm → Option (PropKey × Nat)
  | .readAt f (.var i) => some (f, i)
  | _ => none

def writeSlots : Tm → Option (PropKey × Nat × Nat)
  | .writeAt f (.var i) (.var v) => some (f, i, v)
  | _ => none

theorem readSlot_eq {t f i} (h : readSlot t = some (f, i)) : t = .readAt f (.var i) := by
  unfold readSlot at h
  split at h <;> simp_all

/-- A merge of two slots, which allocates the object it copies into, or an
allocation at one slot's key holding the other's value. -/
def mergeSlots : Tm → Option (List PropKey × Nat × Nat)
  | .merge d (.var a) (.var b) => some (d, a, b)
  | .makeKey (.var a) (.var b) => some ([], a, b)
  | _ => none

theorem mergeSlots_eq {t d a b} (h : mergeSlots t = some (d, a, b)) :
    t = .merge d (.var a) (.var b) ∨ t = .makeKey (.var a) (.var b) := by
  unfold mergeSlots at h
  split at h <;> simp_all

/-- A spine allocated from value slots: its elements' fresh locations lie past
the heap's end, so what was known of the heap stays known. -/
def spineSlots : Tm → Option (List Nat)
  | .arrLit inits => ProgramCertificates.varSlots inits
  | _ => none

theorem spineSlots_eq {t slots} (h : spineSlots t = some slots) :
    t = .arrLit (slots.map .var) := by
  unfold spineSlots at h
  split at h
  · rw [ProgramCertificates.varSlots_eq h]
  · simp at h

/-- A spine of values takes one fresh location per element, past the heap's
end: every fact about the old heap, and every link, still holds. -/
theorem spine_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {k A ρ n W h}
    {vs : List Tm} (hvals : ∀ v ∈ vs, isVal v = true)
    (hk : HeapKnowledge.Holds k ε ρ h)
    (hs : Safe (excOf G) (meaning G A) n W h (.arrLit vs)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (.arrLit vs) := by
  by_cases hmax : vs.length ≤ maxArrayLength
  · exact one_step rfl rfl (.arrAlloc hvals hmax)
      (HeapKnowledge.shift_holds (knowledge_extend hk (List.prefix_append h _))) hs
  · exact one_step_throw rfl rfl (.arrAllocThrow hvals (by omega)) hs

theorem writeSlots_eq {t f i v} (h : writeSlots t = some (f, i, v)) :
    t = .writeAt f (.var i) (.var v) := by
  unfold writeSlots at h
  split at h <;> simp_all

/-- An expression's derivation checked, or, where `tree` is false, taken as
given: search selects a step for a derivation it built itself, which the
final check validates. -/
@[nospecialize] def treeChecked [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (tree : Bool) :
    ProgramCertificates.CheckResult ι Unit :=
  if tree then checkTreeResult G images e codes sums else pure ()

@[simp] theorem treeChecked_true [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    treeChecked G images e codes sums true = checkTreeResult G images e codes sums := rfl

/-- A typed expression establishes an output only when its metadata checks pass. -/
@[nospecialize] def checkedOutput [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (metadata : Bool) (out : Knowledge)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) (tree : Bool := true) :
    ProgramCertificates.CheckResult ι Knowledge :=
  (CheckResult.ofBool metadata).bind fun _ => (treeChecked G images e codes sums tree).map fun _ => out

theorem checkedOutput_value [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (metadata : Bool) (out : Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) :
    (checkedOutput G images e metadata out codes sums).value =
      if metadata && checkTreeUsing G images e codes sums then some out else none := by
  rw [checkedOutput, treeChecked_true, CheckResult.value_bind_const, CheckResult.accepted_ofBool,
    CheckResult.value_map_const]
  cases metadata <;> simp [checkTreeUsing]

/-- The successful result is the guaranteed postcondition in the result-pushed
frame. Subtype comparisons retain unfinished work through the step validation. -/
@[nospecialize] def checkStepResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) (tree : Bool := true) :
    ProgramCertificates.CheckResult ι Knowledge :=
  match step with
  | .ordinary e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true))
      (ordinaryOutput k) codes sums tree
  | .pure e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
      pureTerm j.term = true)) (pureOutput G j.context k j.term) codes sums tree
  | .reading e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
      Purity.inspectTerm j.term = true)) (HeapKnowledge.shift k) codes sums tree
  | .created e =>
    (CheckResult.ofBool (decide (claim e = j ∧ checkScope j.context.length j.term = true))).bind fun _ =>
    (treeChecked G images e codes sums tree).bind fun _ =>
      CheckResult.fromOption (match j.term with
        | .makeFn (.graph _ _ _ _ _ _ _ _) .nul => some (HeapKnowledge.shift k)
        | _ => none)
  | .typedRead i e =>
    match readSlot j.term with
    | some (fld, i') =>
      (checkedOutput G images e (decide (claim e = j ∧ i' = i ∧
        (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) (readFrame k i fld) codes sums tree).orElse fun _ =>
        checkedOutput G images e (decide (claim e = j ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => optionalOperand (expand G Ref) fld))) (readFrame k i fld true) (fun _ => false) sums tree
    | none => failure
  | .observedRead i R =>
    CheckResult.fromOption (match readSlot j.term with
      | some (fld, i') =>
        if i' = i ∧ i < j.context.length ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) ∧ includes G j.type R = true
        then some (readOutput k i fld R (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
      | none => none)
  | .slicedRead tag q i e p =>
    match readSlot j.term with
    | some (fld, i') =>
      (CheckResult.ofBool (decide ((claim e).context = j.context ∧ (claim e).term = j.term ∧ i' = i ∧
        (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld || optionalOperand (expand G Ref) fld) ∧
        (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.answers tag q)))).bind fun _ =>
      (treeChecked G images e codes sums tree).bind fun _ =>
      (BranchRefinement.checkObservedSubResult G images (claim e).type j.type (.tag tag q) p).map
        fun _ => readFrame k i fld (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))
    | none => failure
  | .knownValue i R =>
    CheckResult.fromOption (if j.term = .var i ∧ i < j.context.length ∧
      valuesAt G j.context k i = some R ∧ includes G j.type R = true
      then some (withResult (copy k i) R) else none)
  | .linkedRead i y p =>
    match readSlot j.term, j.context[y]? with
    | some (fld, i'), some B =>
      (CheckResult.ofBool (decide (i' = i ∧ linksField k i y fld = true))).bind fun _ =>
        (ProgramCertificates.checkSubtypeUsing G images B j.type p).map fun _ => linkedOutput k y
    | _, _ => failure
  | .allocated e =>
    match allocationSlots j.term with
    | some slots =>
      checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
        (slots.map Prod.fst).Nodup ∧ ∀ p ∈ slots, p.2 < j.context.length))
        (allocLinked k (allocationFacts G j.context k slots) j.context.length (contractFields G j.context) slots)
        codes sums tree
    | none =>
      match mergeSlots j.term with
      | some (d, a, b) =>
        checkedOutput G images e (decide (claim e = j ∧ a < j.context.length ∧ b < j.context.length))
          (match j.term with
           | .merge _ _ _ => mergeLinked G j.context k d a b
           | _ => allocOutput k [] j.context.length (contractFields G j.context)) codes sums tree
      | none =>
        match spineSlots j.term with
        | some slots =>
          checkedOutput G images e (decide (claim e = j ∧ ∀ i ∈ slots, i < j.context.length))
            (HeapKnowledge.shift k) codes sums tree
        | none => failure
  | .written i v R e =>
    match writeSlots j.term with
    | some (fld, i', v') =>
      checkedOutput G images e (decide (claim e = j ∧ i' = i ∧ v' = v ∧ i < j.context.length ∧
        v < j.context.length ∧ valuesAt G j.context k v = R))
        (writeOutput k i v fld R
          (fieldChanges G (expand G (j.context.getD i [])) fld) (stableFirst G j.context)) codes sums tree
    | none => failure
  | .boundedWrite .. | .boundedLengthWrite .. | .boundedRead .. | .ownIndexRead .. => failure

@[nospecialize] def checkStepUsing [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι) (codes : CodeEntry ι → Bool := fun _ => false)
    (sums : List (ReadSummary ι) := []) : Option Knowledge :=
  (checkStepResult G images j k step codes sums).value

private theorem guard_conjunction (p q : Prop) [Decidable p] [Decidable q] (r : Option α) :
    (if p then if q then r else none else none) = if p ∧ q then r else none := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem option_choice (p : Prop) [Decidable p] (a : α) (b : Unit → Option α) :
    (if p then some a else none).orElse b = if p then some a else b () := by
  by_cases hp : p <;> simp [hp, Option.orElse]

/-- The postcondition projection has exactly the existing step premises. -/
theorem checkStepUsing_eq [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    checkStepUsing G images j k step codes sums =
  match step with
  | .ordinary e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true
    then some (ordinaryOutput k) else none
  | .pure e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧
        checkTreeUsing G images e codes sums = true ∧ pureTerm j.term = true
    then some (pureOutput G j.context k j.term) else none
  | .reading e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧
        checkTreeUsing G images e codes sums = true ∧ Purity.inspectTerm j.term = true
    then some (HeapKnowledge.shift k) else none
  | .created e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true then
      match j.term with
      | .makeFn (.graph _ _ _ _ _ _ _ _) .nul => some (HeapKnowledge.shift k)
      | _ => none
    else none
  | .typedRead i e =>
    match readSlot j.term with
    | some (fld, i') =>
      if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld)
      then some (readFrame k i fld)
      else if claim e = j ∧ checkTreeUsing G images e (sums := sums) = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => optionalOperand (expand G Ref) fld)
      then some (readFrame k i fld true) else none
    | none => none
  | .observedRead i R =>
    match readSlot j.term with
    | some (fld, i') =>
      if i' = i ∧ i < j.context.length ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) ∧ includes G j.type R = true
      then some (readOutput k i fld R (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
    | none => none
  | .slicedRead tag q i e p =>
    match readSlot j.term with
    | some (fld, i') =>
      if (claim e).context = j.context ∧ (claim e).term = j.term ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld || optionalOperand (expand G Ref) fld) ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.answers tag q) ∧
          BranchRefinement.checkObservedSubUsing G images (claim e).type j.type (.tag tag q) p = true
      then some (readFrame k i fld (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
    | none => none
  | .knownValue i R =>
    if j.term = .var i ∧ i < j.context.length ∧
        valuesAt G j.context k i = some R ∧ includes G j.type R = true
    then some (withResult (copy k i) R) else none
  | .linkedRead i y p =>
    match readSlot j.term, j.context[y]? with
    | some (fld, i'), some B =>
      if i' = i ∧ linksField k i y fld = true ∧ PositiveCertificates.checkUsing G images B j.type p = true
      then some (linkedOutput k y) else none
    | _, _ => none
  | .allocated e =>
    match allocationSlots j.term with
    | some slots =>
      if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true ∧
          (slots.map Prod.fst).Nodup ∧ ∀ p ∈ slots, p.2 < j.context.length
      then some (allocLinked k (allocationFacts G j.context k slots) j.context.length
        (contractFields G j.context) slots) else none
    | none =>
      match mergeSlots j.term with
      | some (d, a, b) =>
        if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ a < j.context.length ∧ b < j.context.length
        then some (match j.term with
          | .merge _ _ _ => mergeLinked G j.context k d a b
          | _ => allocOutput k [] j.context.length (contractFields G j.context)) else none
      | none =>
        match spineSlots j.term with
        | some slots =>
          if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ ∀ i ∈ slots, i < j.context.length
          then some (HeapKnowledge.shift k) else none
        | none => none
  | .written i v R e =>
    match writeSlots j.term with
    | some (fld, i', v') =>
      if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧ v' = v ∧
          i < j.context.length ∧ v < j.context.length ∧
          valuesAt G j.context k v = R
      then some (writeOutput k i v fld R
          (fieldChanges G (expand G (j.context.getD i [])) fld) (stableFirst G j.context)) else none
    | none => none
  | .boundedWrite .. | .boundedLengthWrite .. | .boundedRead .. | .ownIndexRead .. => none := by
  cases step <;> simp only [checkStepUsing, checkStepResult, checkedOutput_value,
    CheckResult.value_bind_const,
    CheckResult.accepted_ofBool,
    CheckResult.fromOption, checkTreeUsing, Bool.and_eq_true, decide_eq_true_eq]
  all_goals repeat' first
    | simp_all only [guard_conjunction, option_choice, CheckResult.value_failure,
        checkedOutput_value, CheckResult.value_bind_const, CheckResult.value_map_const,
        CheckResult.value_orElse, CheckResult.accepted_ofBool,
        BranchRefinement.checkObservedSubResult_accepted,
        ProgramCertificates.checkSubtypeUsing_accepted,
        checkTreeUsing, Bool.and_eq_true, decide_eq_true_eq, and_assoc, and_left_comm, and_comm]
    | split
  all_goals (try simp_all) <;> congr

theorem checkStep_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {j k e out}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} (hc : checkStepUsing G images j k e codes sums = some out)
    (hcodes : CodesSound G codes := by exact Verification.ProgramCertificates.codesSound_none _)
    (hsums : SummariesSound G images sums := by exact Verification.ProgramCertificates.summariesSound_none _ _)
    {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ j.term))
    (hρ : (∃ i v R q, e = .written i v R q) → RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h')
      n W h (instantiate 0 ρ j.term) := by
  cases e with
  | ordinary e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,_,ht⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact ordinary_sound typed he hk hw hh href
    · contradiction
  | pure e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,scope,ht,hpure⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact pure_sound typed hpure scope he hk hw hh href
    · contradiction
  | reading e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,scope,ht,hread⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact reading_sound typed hread scope he hk hw hh href
    · contradiction
  | created e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,_,ht⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      split at hc
      · rename_i arity E K start caps kind rest hb
        cases hc
        rw [hb] at typed href ⊢
        exact graphCreation_sound typed he hk hw hh href
      · contradiction
    · contradiction
  | typedRead i e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨hj,ht,rfl,hr⟩ := hp
        have term := readSlot_eq hslot
        cases hi : j.context[i']? with
        | none => simp [hi] at hr
        | some Ref =>
          have hrep : fieldOperand (expand G Ref) fld = true := by simpa [hi] using hr
          have typed := checkTreeUsing_sound e ht hcodes hsums
          rw [hj,term] at typed
          cases hc
          rw [term] at href ⊢
          simpa [instantiate] using typedRead_sound typed hi hrep he hk hw hh (by simpa [instantiate] using href)
      · split at hc
        · rename_i hp
          obtain ⟨hj,ht,rfl,hr⟩ := hp
          have term := readSlot_eq hslot
          cases hi : j.context[i']? with
          | none => simp [hi] at hr
          | some Ref =>
            have hrep : optionalOperand (expand G Ref) fld = true := by simpa [hi] using hr
            have typed := checkTreeUsing_sound e ht (hsums := hsums)
            rw [hj,term] at typed
            cases hc
            rw [term] at href ⊢
            simpa [instantiate] using optionalRead_sound typed hi hrep he hk hw hh (by simpa [instantiate] using href)
        · contradiction
    · contradiction
  | observedRead i R =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨rfl,_,hcell,hi⟩ := hp
        have hm := cellHolds hk hcell
        have term := readSlot_eq hslot
        cases hc
        rw [term] at href ⊢
        cases hr : j.context[i']? with
        | some Ref =>
          by_cases hfo : fieldOperand (expand G Ref) fld = true
          · simpa [instantiate, hr, hfo] using presentRead_sound hm hi hr hfo he hk hw hh (by simpa [instantiate] using href)
          · simpa [instantiate, hr, hfo] using read_sound hm hi he hk hw hh (by simpa [instantiate] using href)
        | none => simpa [instantiate, hr] using read_sound hm hi he hk hw hh (by simpa [instantiate] using href)
      · contradiction
    · contradiction
  | slicedRead tag q i e p =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨hctx,hterm,ht,rfl,hr,hf,hsub⟩ := hp
        have term := readSlot_eq hslot
        cases hi : j.context[i']? with
        | none => simp [hi] at hr
        | some Ref =>
          have hrep : fieldOperand (expand G Ref) fld = true ∨ optionalOperand (expand G Ref) fld = true := by
            simpa [hi] using hr
          obtain ⟨C, hC, hfc⟩ := HeapKnowledge.any_some hf
          have hm := HeapKnowledge.cellBy_holds hk (HeapKnowledge.aliases_class hk.2.2.1) hC
          have typed := checkTreeUsing_sound e ht hcodes hsums
          have hj : claim e = ⟨j.context,j.term,(claim e).type⟩ := by
            cases hce : claim e; simp_all
          rw [hj,term] at typed
          cases hc
          rw [term] at href ⊢
          simp only [hi, Option.any_some]
          by_cases hfo : fieldOperand (expand G Ref) fld = true
          · have hs := slicedRead_sound (typedRead_sound typed hi hfo he hk hw hh (by simpa [instantiate] using href)) hm hfc
              (BranchRefinement.checkObservedSub_sound hsub) hk
            simpa [instantiate, hfo] using hs
          · have hopt := hrep.resolve_left hfo
            have hs := slicedRead_sound (optionalRead_sound typed hi hopt he hk hw hh (by simpa [instantiate] using href)) hm hfc
              (BranchRefinement.checkObservedSub_sound hsub) hk
            simpa [instantiate, hfo] using hs
      · contradiction
    · contradiction
  | knownValue i R =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨ht,_,hr,hi⟩ := hp
      cases hc
      rw [ht] at href ⊢
      simpa [instantiate] using value_sound hr hi he hk (by simpa [instantiate] using href)
    · contradiction
  | linkedRead i y p =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' B hslot hB
      split at hc
      · rename_i hp
        obtain ⟨rfl,hl,hs⟩ := hp
        cases hc
        rw [readSlot_eq hslot] at href ⊢
        simpa [instantiate] using
          linkedRead_sound hl hB (PositiveCertificates.acceptedUsing hs) he hk hw hh (by simpa [instantiate] using href)
      · contradiction
    · contradiction
  | allocated e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i slots hslots
      split at hc
      · rename_i hp
        obtain ⟨hj,_,ht,hnd,hin⟩ := hp
        have typed := checkTreeUsing_sound e ht hcodes hsums
        rw [hj] at typed
        obtain ⟨code, term⟩ := allocationSlots_eq hslots
        cases hc
        rw [term] at typed href ⊢
        have hs := typed.sound n W h ρ he hw hh href
        cases code
        all_goals
          simp only [instantiate, instantiateArgs_eq_map, List.map_map,
            Function.comp_def] at hs ⊢
        all_goals exact alloc_sound hnd hin he hk hh hs
      · contradiction
    · split at hc
      · rename_i d a b hmerge
        split at hc
        · rename_i hp
          obtain ⟨hj,ht,ha,hb⟩ := hp
          have typed := checkTreeUsing_sound e ht hcodes hsums
          rw [hj] at typed
          have hva := (meaning_value (he.2 a _ (List.getElem?_eq_getElem ha))).1
          have hvb := (meaning_value (he.2 b _ (List.getElem?_eq_getElem hb))).1
          cases hc
          rcases mergeSlots_eq hmerge with term | term
          · rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate] at hs ⊢
            exact merge_alloc_sound ha hb he hk hh hs
          · rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate] at hs ⊢
            exact makeKey_alloc_sound hva hvb he hk hh hs
        · contradiction
      · split at hc
        · rename_i slots hspine
          split at hc
          · rename_i hp
            obtain ⟨hj,ht,hin⟩ := hp
            have typed := checkTreeUsing_sound e ht hcodes hsums
            rw [hj] at typed
            have term := spineSlots_eq hspine
            cases hc
            rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate, instantiateArgs_eq_map, List.map_map, Function.comp_def] at hs ⊢
            refine spine_alloc_sound ?_ hk hs
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
            exact (meaning_value (he.2 i _ (List.getElem?_eq_getElem (hin i hi)))).1
          · contradiction
        · contradiction
  | written i v R e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' v' hslots
      split at hc
      · rename_i hp
        obtain ⟨hj,ht,rfl,rfl,hi,hv,hr⟩ := hp
        have term := writeSlots_eq hslots
        have typed := checkTreeUsing_sound e ht hcodes hsums
        rw [hj] at typed
        rw [term] at typed
        cases hc
        rw [term] at href ⊢
        simpa [instantiate] using write_sound typed hi hv hr he hk hw hh (by simpa [instantiate] using href)
          (hρ ⟨_, _, _, _, rfl⟩)
      · contradiction
    · contradiction
  | boundedWrite | boundedLengthWrite | boundedRead | ownIndexRead =>
    simp only [checkStepUsing_eq] at hc
    cases hc


end Verification.HeapExpressionRules
