module

public import Verification.Semantics.Calculus.Purity
public import Verification.Semantics.Facts.HeapKnowledge
public import Verification.Semantics.Facts.LinkClasses
public import Verification.Semantics.Framing.IndexedStates
public import Verification.Semantics.Framing.Survival
public import Verification.Semantics.Framing.SurvivalSeparation

@[expose] public section

/-! Checked expression rules with primitive state postconditions. Ordinary evidence
retains only immutable-value facts; special rules justify stronger heap facts.
No fact is accepted as an ordinary reference type or captured as a permanent call contract. -/
namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-- Evidence names the particular observation used. The checker binds it to
an actual source sequent, so neither the slot nor the requested result type can
be changed by an untrusted producer. -/
inductive StepEvidence (ι : Type) where
  | ordinary (proof : ProgramCertificates.Evidence ι)
  | pure (proof : ProgramCertificates.Evidence ι)
  /-- Inspections (`Purity.inspectTerm`: reads, tests, arithmetic and
  allocations of evaluated operands): the ordinary derivation, and every
  fact of the heap kept, since an inspection only extends the heap. -/
  | reading (proof : ProgramCertificates.Evidence ι)
  | created (proof : ProgramCertificates.Evidence ι)
  | typedRead (slot : Nat) (proof : ProgramCertificates.Evidence ι)
  | observedRead (slot : Nat) (contents : ValueSets.ValueSet)
  /-- A read of a location whose contents answer `tag` with `answer`: the
  ordinary read at the location's contract (`proof`), whose slice by that
  answer is below the claim (`sub`, or a slice no subtype proof is needed
  for, `Array.isArray`'s). -/
  | slicedRead (tag : Tag) (answer : Bool) (slot : Nat) (proof : ProgramCertificates.Evidence ι) (sub : PositiveCertificates.SubtypeChoices ι)
  | knownValue (slot : Nat) (contents : ValueSets.ValueSet)
  /-- A read of `slot`'s field where a read link says the field holds the
  value of `value` (HOST-FAMILIES.md, "Linked reads"): the read gives that
  value, at its type, below the claim by `sub`. -/
  | linkedRead (slot value : Nat) (sub : PositiveCertificates.SubtypeChoices ι)
  /-- The fields, their slots and their contents are read off the term and the
  state, so this carries only the ordinary derivation it stands beside. -/
  | allocated (proof : ProgramCertificates.Evidence ι)
  | written (receiver value : Nat) (contents : Option ValueSets.ValueSet) (proof : ProgramCertificates.Evidence ι)
  /-- A write `x.[] := x.[]⟦k ↦ v⟧` of the value in `value` into the spine of
  the array in `receiver` at the index in `index`, where the knowledge bounds
  that index by the spine's length (`IndexWrites`, `setElem-bounded`); `sub`
  takes the value's type to the spine's element type. The base checker
  accepts none: a layer of `Checker.ordinary` checks it. -/
  | boundedWrite (receiver index value : Nat) (sub : PositiveCertificates.SubtypeChoices ι)
  /-- A write `x.[] := take(x.[], k)` that shortens the spine of the mutable array
  (or union of mutable arrays) in `receiver` to the length in `index`, where the
  knowledge proves both the old length's upper bound and every arm's required-prefix
  lower bound (`IndexWrites`, `lengthWrite-bounded`). The base checker accepts none:
  `Checker.boundedWrites` checks it. -/
  | boundedLengthWrite (receiver index : Nat)
  /-- A read `x.[][k]` of the spine of the non-sparse array in `receiver` at
  an index bounded strictly below the spine's length (`IndexWrites.boundedReadCheck`);
  `sub` takes the position's element type to the claimed type. The base checker
  accepts none: `Checker.boundedWrites` checks it. -/
  | boundedRead (receiver index : Nat) (sub : PositiveCertificates.SubtypeChoices ι)
  /-- A dynamic key read `o[k]` of a dictionary in `receiver` at a key in `key`
  that `IndexFact.ownKey receiver key` certifies to be an own property of `o`
  (`IndexWrites.ownIndexReadCheck`), so `Step.indexField` fires without consulting
  `Object.prototype`; `sub` takes the index value type to the claimed type.
  The base checker accepts none: `Checker.boundedWrites` checks it. -/
  | ownIndexRead (receiver key : Nat) (sub : PositiveCertificates.SubtypeChoices ι)

/-- An expression-step checker carries the safety theorem required by graph
composition, including its output heap knowledge. -/
structure Checker [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) where
  run : Sequent ι → Knowledge → StepEvidence ι →
    (CodeEntry ι → Bool) → List (ReadSummary ι) → CheckResult ι Knowledge
  /-- Search's choice of a step for a derivation search built itself: `run`,
  or a variant taking that derivation as given. Untrusted: the final check
  runs `run`. -/
  select : Sequent ι → Knowledge → StepEvidence ι →
    (CodeEntry ι → Bool) → List (ReadSummary ι) → CheckResult ι Knowledge := run
  sound : ∀ {j k e out codes sums}, (run j k e codes sums).value = some out →
    CodesSound G codes → SummariesSound G images sums → ∀ {ε ρ n W h},
    EnvOk G j.context ρ n W → HeapKnowledge.Holds k ε ρ h →
    WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ j.term) → RootsOk W ρ →
    SafePost (excOf G) (meaning G j.type)
      (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h')
      n W h (instantiate 0 ρ j.term)
  /-- **The step's normal effect** (the note, §5, Theorem "Tolerant frame":
  the effect a Frame reads): the effect of the rule that decides the step,
  `{values: any, spines: any}` where none states a narrower one. -/
  normal : Sequent ι → Knowledge → StepEvidence ι → (CodeEntry ι → Bool) → List (ReadSummary ι) →
    Footprints.Closed := fun _ _ _ _ _ => Footprints.Closed.top
  /-- Where the step's normal effect is empty, a step `run` accepts keeps
  every old location on its normal exit. -/
  normal_sound : ∀ {j k e out codes sums}, (run j k e codes sums).value = some out →
    CodesSound G codes → SummariesSound G images sums → ∀ {ε ρ n W h},
    EnvOk G j.context ρ n W → HeapKnowledge.Holds k ε ρ h →
    WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ j.term) →
    normal j k e codes sums = Footprints.Closed.empty →
    SafePost (excOf G) (meaning G j.type) (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True)
      n W h (instantiate 0 ρ j.term) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
    exact absurd hn Footprints.Closed.top_ne_empty

/-- Copy an immutable slot into the result while preserving the old slots. -/
def copyFacts (fs : Facts) (i : Nat) : Facts :=
  (fs.filter (fun f => f.slot == i)).map (fun f => {f with slot := 0}) ++ HeapFacts.shift fs

def copySlots (i j : Nat) : List Nat := if j = i then [0,j+1] else [j+1]

def copy (k : Knowledge) (i : Nat) : Knowledge :=
  ⟨copyFacts k.cells i,copyFacts k.values i,
    ⟨0,i+1,true,valueField,false⟩ :: HeapLinks.pull k.links (copySlots i),
    HeapSeparation.copy k.separation i, HeapKnowledge.shiftElems k.elems, HeapKnowledge.shiftIndices k.indices⟩

theorem copy_holds {k i ρ h} (hk : HeapKnowledge.Holds k ε ρ h) :
    HeapKnowledge.Holds (copy k i) ε (push (ρ i) ρ) h := by
  have shifted := HeapKnowledge.shift_holds (v := ρ i) hk
  refine ⟨?_,?_,?_,HeapSeparation.copy_holds hk.2.2.2.1,shifted.2.2.2.2.1,shifted.2.2.2.2.2⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg := List.mem_filter.mp hg
      simpa [push,of_decide_eq_true (show decide (g.slot = i) = true from hg.2)] using hk.1 g hg.1
    · exact shifted.1 f hf
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg := List.mem_filter.mp hg
      simpa [push,of_decide_eq_true (show decide (g.slot = i) = true from hg.2)] using hk.2.1 g hg.1
    · exact shifted.2.1 f hf

  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rfl
    · have hp := HeapLinks.pull_holds (pre := copySlots i) (τ := push (ρ i) ρ) hk.2.2.1 (by
        intro j v hv
        unfold copySlots at hv
        split at hv
        · rename_i hj
          rcases List.mem_cons.mp hv with rfl | hv
          · simp [push,hj]
          · have hv := List.mem_singleton.mp hv; subst v; rfl
        · have hv := List.mem_singleton.mp hv; subst v; rfl)
      exact hp g hg

/-- Every value is null, undefined, or neither. This observation alone
restricts no read; a guard can refine it through a live read link. -/
theorem nullish_partition {v : Tm} (hv : isVal v = true) :
    ∃ a ∈ [Atom.nul, .undef, .nonNullish], a.holds v := by
  by_cases hn : v = .nul
  · exact ⟨.nul, by simp, hn⟩
  by_cases hu : v = .undef
  · exact ⟨.undef, by simp, hu⟩
  exact ⟨.nonNullish, by simp, hv, hn, hu⟩

/-- The values a slot's type admits, as a value set; a type with no
primitive description still gives its nullish exclusions. -/
def typeValues (G : NormalGraph ι) (Γ : List (Ty ι)) (i : Nat) : Option ValueSets.ValueSet :=
  (Γ[i]?).map fun B => ValueSets.ofAtoms ((HeapKnowledge.typeAtoms G B).getD [.nul,.undef,.nonNullish])

theorem typeValues_sound {G : NormalGraph ι} {Γ i R ρ n W}
    (hr : typeValues G Γ i = some R) (he : EnvOk G Γ ρ n W) : R.mem (ρ i) = true := by
  unfold typeValues at hr
  cases hb : Γ[i]? with
  | none => simp [hb] at hr
  | some B =>
    simp only [hb,Option.map_some, Option.some.injEq] at hr
    cases ha : HeapKnowledge.typeAtoms G B with
    | some S =>
      simp only [ha, Option.getD_some] at hr
      subst R
      exact ValueSets.ofAtoms_holds (HeapKnowledge.typeAtoms_sound ha (he.2 i B hb))
    | none =>
      simp only [ha, Option.getD_none] at hr; subst R
      exact ValueSets.ofAtoms_holds (nullish_partition (meaning_value (he.2 i B hb)).1)

/-- What the knowledge states of a slot's value, gathered over its aliases
(`HeapKnowledge.valueBy`), met with what its type admits; the type alone
where the knowledge states nothing. -/
def valuesAt (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (i : Nat) : Option ValueSets.ValueSet :=
  match HeapKnowledge.valueBy k (HeapLinks.aliases k.links) i, typeValues G Γ i with
  | some V, some T => some (V.meet T)
  | some V, none => some V
  | none, T => T

theorem valuesAt_sound {G : NormalGraph ι} {Γ k i R ρ n W h}
    (hr : valuesAt G Γ k i = some R) (he : EnvOk G Γ ρ n W)
    (hk : HeapKnowledge.Holds k ε ρ h) : R.mem (ρ i) = true := by
  unfold valuesAt at hr
  split at hr
  · rename_i V T hV hT
    cases hr
    rw [ValueSets.ValueSet.mem_meet, HeapKnowledge.valueBy_mem hk (HeapKnowledge.aliases_class hk.2.2.1) hV,
      typeValues_sound hT he]; rfl
  · rename_i V hV _
    cases hr
    exact HeapKnowledge.valueBy_mem hk (HeapKnowledge.aliases_class hk.2.2.1) hV
  · exact typeValues_sound hr he

/-- A primitive type's predicate is a structural view, not semantic search. -/
def includes (G : NormalGraph ι) (A : Ty ι) (R : ValueSets.ValueSet) : Bool :=
  match atoms G A with
  | some S => R.le (ValueSets.ofAtoms S)
  | none => false

theorem includes_sound {G : NormalGraph ι} {A R v} (hc : includes G A R = true)
    (hv : R.mem v = true) (n W) : meaning G A n W v := by
  unfold includes at hc
  split at hc
  · rename_i S hs
    apply (atoms_sem hs n W v).mpr
    exact ValueSets.holds_ofAtoms (HeapKnowledge.atoms_noTag hs) (ValueSets.ValueSet.le_sound hc hv)
  · contradiction

def withResult (k : Knowledge) (R : ValueSets.ValueSet) : Knowledge :=
  ⟨k.cells,⟨0,R,valueField⟩::k.values,k.links,k.separation,k.elems,k.indices⟩

theorem result_holds {k R ρ h v} (hk : HeapKnowledge.Holds k ε (push v ρ) h)
    (hr : R.mem v = true) : HeapKnowledge.Holds (withResult k R) ε (push v ρ) h := by
  refine ⟨hk.1,?_,hk.2.2⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hr
  · exact hk.2.1 f hf

/-- An ordinary typed read preserves the heap and records which cell its result
came from. This does not claim the cell had any particular contents beforehand. -/
def readLinks (k : Knowledge) (i : Nat) (fld : PropKey) (optional : Bool := false) : Knowledge :=
  let out := HeapKnowledge.shift k
  let fresh := (HeapLinks.aliases k.links i).map fun j => (⟨j+1,0,false,fld,optional⟩ : HeapLinks.Link)
  {out with links := fresh ++ out.links}

/-- The read's frame, with what the knowledge states of paths through the
field restated of the result (`HeapKnowledge.readAtoms`, the read bridge). -/
def readFrame (k : Knowledge) (i : Nat) (fld : PropKey) (optional : Bool := false) : Knowledge :=
  HeapKnowledge.withReadAtoms (readLinks k i fld optional)

/-- Reading uses a current-cell fact; its result is also an immutable value fact.
This latter fact is what permits a subsequent result-contract check to retain
precision even when the producer supplied a wider expression type. The read
link is optional, a read of the field or the `undefined` of an absent one,
unless the receiver's type states the field (`presentRead_sound`). -/
def readOutput (k : Knowledge) (i : Nat) (fld : PropKey) (R : ValueSets.ValueSet) (optional : Bool := true) : Knowledge :=
  HeapKnowledge.withReadAtoms (withResult (readLinks k i fld optional) R)

/-- A cell the knowledge states of a slot and field, gathered over its
aliases, at least as narrow as `R`: the read gives a value in `R`. -/
theorem cellHolds {k : Knowledge} {i : Nat} {fld : PropKey} {R : ValueSets.ValueSet} {ρ h}
    (hk : HeapKnowledge.Holds k ε ρ h)
    (hc : (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) = true) :
    ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true := by
  obtain ⟨C, hC, hle⟩ := HeapKnowledge.any_some hc
  obtain ⟨flds, c, oid, v, he, hr, hm⟩ := HeapKnowledge.cellBy_holds hk (HeapKnowledge.aliases_class hk.2.2.1) hC
  exact ⟨flds, c, oid, v, he, hr, ValueSets.ValueSet.le_sound hle hm⟩

theorem read_sound {G : NormalGraph ι} {Γ k i fld R A ρ n W h}
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hc : includes G A R = true)
    (_he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readOutput k i fld R) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
  rw [hl] at href ⊢
  apply consequence _ _ (hrd.observed (ValueSets.ValueSet.mem_isVal hav) hw hh href)
  · intro j U u hu; subst u; exact includes_sound hc hav j U
  · intro h' u hp
    rw [hp.1]
    have hout := result_holds (HeapKnowledge.shift_holds (v := u) hk) (by simpa [hp.2] using hav)
    refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
    intro link hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      have he := HeapLinks.aliases_eq hk.2.2.1 hj
      exact ⟨flds,c,oid,he.trans hl,by simpa [push,hp.2] using hrd⟩
    · exact hout.2.2.1 link hm

/-- A clause's first invariant bag operand, independent of callability. -/
def clauseBagOperand : PositiveNormalization.Clause α → Option (List (Stored α))
  | .refs B _ _ _ _ _ _ | .callable B _ _ _ _ => some B
  | _ => none

/-- Whether a clause states the field `fld` of a location: in its first
invariant operand, or, for a record, as a readonly view other than `length`
(a view of `length` an array meets too, whose length is no field location). -/
def clauseField (c : PositiveNormalization.Clause α) (fld : PropKey) : Bool :=
  (match clauseBagOperand c with
    | some B => B.any fun p => decide (p.1 = fld)
    | none => false) ||
  (match c with
    | .refs _ _ vs _ _ _ _ => fld != lengthKey && vs.any fun p => decide (p.1 = fld)
    | _ => false)

/-- The keys a clause states as locations: its first invariant operand's,
and, for a record, its readonly views'. -/
def clauseKeys (c : PositiveNormalization.Clause α) : List PropKey :=
  (match clauseBagOperand c with
    | some B => B.map Prod.fst
    | none => []) ++
  (match c with
    | .refs _ _ vs _ _ _ _ => vs.map Prod.fst
    | _ => [])

/-- Whether every alternative is a record stating the field `fld`, an
invariant field or a readonly view, whatever its type in each: a read of it
is then of a location of the object. -/
def fieldOperand (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : Bool :=
  !cs.isEmpty && cs.all fun c => clauseField c fld

/-- The types the clauses `cs` state for the field `fld` of a location: in
each clause's first invariant operand, and, for a record, in its readonly
views other than `length` (`clauseField`). -/
@[nospecialize] def fieldTys (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : List α :=
  cs.flatMap fun c =>
    ((clauseBagOperand c).getD []).filterMap (fun p => if p.1 = fld then some p.2.2 else none) ++
    (match c with
      | .refs _ _ vs _ _ _ _ => if fld != lengthKey then vs.filterMap (fun p => if p.1 = fld then some p.2 else none) else []
      | _ => [])

/-- What a read of a field finds in a member of one alternative stating it
(`clauseField`): the object, its location at `fld`, and that location's
stored contract, which admits only members of a type the alternatives `cs`
state for the field. -/
theorem clauseField_typed [DecidableEq ι] {G : NormalGraph ι} {C} {cs : List (PositiveNormalization.Clause (Ty ι))}
    {c : PositiveNormalization.Clause (Ty ι)} {fld n W v}
    (hm : c ∈ cs) (hb : clauseField c fld = true)
    (hc : semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
      El ∈ fieldTys cs fld := by
  have inBag : ∀ {s : StorageRole} {El : Ty ι}, (fld, s, El) ∈ (clauseBagOperand c).getD [] →
      El ∈ fieldTys cs fld :=
    fun hmem => List.mem_flatMap.mpr ⟨c, hm, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)⟩
  have ofBag : ∀ {B : List (Stored (Ty ι))} {s : StorageRole} {El : Ty ι}, (fld, s, El) ∈ B →
      El ∈ fieldTys cs fld →
      bagT (ReferenceConjunctions.famsOf (meaning G) B) n W v →
      ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
        lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
        El ∈ fieldTys cs fld := by
    intro B s El hmem hin hbag
    obtain ⟨flds,code,oid,hl,_,hrec⟩ := hbag
    obtain ⟨flds',l,c',oid',hproj,hfd,hlookup,hagree⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩) hrec
    cases hproj
    exact ⟨El, flds, code, oid, l, c', hl, hfd, hlookup, fun j hj W' u hu => (hagree j hj W' u).mp hu, hin⟩
  cases c with
  | refs a bs vs os ms ks =>
    simp only [clauseField, clauseBagOperand, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨hlen, ⟨g, El⟩, hmem, rfl⟩
    · exact ofBag hmem (inBag (by simpa [clauseBagOperand] using hmem)) (recT_bag hc.1.1)
    · obtain ⟨flds,l,c',oid,hl,hfd,hlookup,himp⟩ :=
        viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hlen hc.2.1
      refine ⟨El, flds, .absent, oid, l, c', hl, hfd, hlookup, himp, ?_⟩
      exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_right _
        (by simp only [bne_iff_ne, ne_eq, hlen, not_false_eq_true, ite_true]; exact List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)⟩
  | callable a bs L S ms =>
    simp only [clauseField, clauseBagOperand, Bool.or_false, List.any_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨g, s, El⟩, hmem, rfl⟩ := hb
    exact ofBag hmem (inBag (by simpa [clauseBagOperand] using hmem)) hc.1.1.1.1
  | _ => simp [clauseField, clauseBagOperand] at hb

/-- What such a read finds: the object, its location at `fld`, and that
location's stored contract, which admits only members of one of the types the
clauses state for the field. -/
theorem fieldOperand_typed [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : fieldOperand (expand G Ref) fld = true) (hv : meaning G Ref n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
      El ∈ fieldTys (expand G Ref) fld := by
  simp only [fieldOperand, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hr
  have hp : G.plainTy Ref = true := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hr.1
    exact plain_of_mem_expand (c := c) hc
  obtain ⟨c,hm,hc,-⟩ := (expand_sem G Ref hp n W v).mp hv
  exact clauseField_typed hm (hr.2 c hm) hc

theorem fieldOperand_sound [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : fieldOperand (expand G Ref) fld = true) (hv : meaning G Ref n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ ∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u := by
  obtain ⟨El, flds, code, oid, l, c, h1, h2, h3, h4, -⟩ := fieldOperand_typed hr hv
  exact ⟨El, flds, code, oid, l, c, h1, h2, h3, h4⟩

/-- The value set every type in `Els` admits only members of, where each is of
finitely many primitive predicates. -/
@[nospecialize] def fieldSets (G : NormalGraph ι) : List (Ty ι) → Option ValueSets.ValueSet
  | [] => some ValueSets.ValueSet.bot
  | El :: rest => do
    let R ← HeapKnowledge.atoms G El
    let V ← fieldSets G rest
    pure ((ValueSets.ofAtoms R).join V)

theorem fieldSets_mem {G : NormalGraph ι} : ∀ {Els : List (Ty ι)} {V : ValueSets.ValueSet} {El : Ty ι} {n W v},
    fieldSets G Els = some V → El ∈ Els → meaning G El n W v → V.mem v = true
  | [], _, _, _, _, _, _, hEl, _ => by cases hEl
  | E :: rest, V, El, n, W, v, hs, hEl, hm => by
    simp only [fieldSets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨R, hR, V', hV', rfl⟩ := hs
    rcases List.mem_cons.mp hEl with rfl | hEl
    · exact ValueSets.ValueSet.mem_join_left (ValueSets.ofAtoms_holds ((HeapKnowledge.atoms_sem hR n W v).mp hm))
    · exact ValueSets.ValueSet.mem_join_right (fieldSets_mem hV' hEl hm)

/-- The value set every value stored at `fld` of an object of type `Ref` is
in, where every alternative of `Ref` states `fld` as a location and every type
stated for it is of finitely many primitive predicates. -/
@[nospecialize] def typedFieldSet (G : NormalGraph ι) (Ref : Ty ι) (fld : PropKey) : Option ValueSets.ValueSet :=
  if fieldOperand (expand G Ref) fld then fieldSets G (fieldTys (expand G Ref) fld) else none

/-- What the types of `Γ` state of the cells `wanted` names, by slot and
field (`typed-cell`, STATE-AND-REFINEMENT.md, "Facts a type states"): a read of the
field gives a value of the type its location's contract admits. -/
@[nospecialize] def typedCells (G : NormalGraph ι) (Γ : List (Ty ι)) (wanted : List (Nat × PropKey)) : Facts :=
  wanted.filterMap fun (s, fld) => do
    let Ref ← Γ[s]?
    let V ← typedFieldSet G Ref fld
    pure ⟨s, V, fld⟩

/-- A heap meeting the world at a positive level holds what the types state
of its cells: the location's contract admits only members of a type the
clause states for the field. -/
theorem typedCells_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {wanted : List (Nat × PropKey)}
    {ρ n W h} (he : EnvOk G Γ ρ (n+1) W) (hh : HeapOk (n+1) W h) :
    HeapFacts.Holds (typedCells G Γ wanted) ρ h := by
  intro f hf
  obtain ⟨⟨s, fld⟩, -, hf⟩ := List.mem_filterMap.mp hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hf
  obtain ⟨Ref, hRef, V, hV, rfl⟩ := hf
  unfold typedFieldSet at hV
  split at hV
  · rename_i hr
    obtain ⟨El, flds, code, oid, l, c, hl, hfd, hlookup, himp, hEl⟩ := fieldOperand_typed hr (he.2 s Ref hRef)
    obtain ⟨v, hv, hmm⟩ := hh.1.2 l c hlookup
    exact ⟨flds, code, oid, v, hl, by simpa [ReadGave, hfd] using hv,
      fieldSets_mem hV hEl (himp 0 (by omega) _ v (hmm 0 (by omega)))⟩
  · cases hV

/-- A read a cell fact answers, of a field the receiver's type states: the
object has the field's location, so the read link is present, as a typed
read's is. -/
theorem presentRead_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k i fld R Ref A ρ n W h}
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hc : includes G A R = true)
    (hi : Γ[i]? = some Ref) (hr : fieldOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readOutput k i fld R false) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨_,flds',_,_,l,_,hl',hfd,_,_⟩ := fieldOperand_sound hr (he.2 i Ref hi)
    obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
    have hflds : flds = flds' := by
      have := hl.symm.trans hl'
      simp only [Tm.objAt.injEq] at this
      exact this.1
    subst hflds
    have hlv : h[l]? = some v := by simpa [ReadGave, hfd] using hrd
    rw [hl] at href ⊢
    apply consequence _ _ (hrd.observed (ValueSets.ValueSet.mem_isVal hav) hw hh href)
    · intro j U u hu; subst u; exact includes_sound hc hav j U
    · intro h' u hp
      rw [hp.1]
      have hout := result_holds (HeapKnowledge.shift_holds (v := u) hk) (by simpa [hp.2] using hav)
      refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
      intro link hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        have he := HeapLinks.aliases_eq hk.2.2.1 hj
        exact ⟨flds,c,oid,l,he.trans hl,hfd,by simpa [push,hp.2] using hlv⟩
      · exact hout.2.2.1 link hm

theorem typedRead_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i fld Ref A ρ n W h}
    (ht : HasTyUsing G images Γ (.readAt fld (.var i)) A) (hi : Γ[i]? = some Ref)
    (hr : fieldOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readFrame k i fld) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨El,flds,code,oidb,l,c,hl,hfd,hlookup,himp⟩ := fieldOperand_sound hr (he.2 i Ref hi)
    obtain ⟨v,hv,hmm⟩ := hh.1.2 l c hlookup
    have hval := meaning_valOnly G El 0 _ v (himp 0 (by omega) _ v (hmm 0 (by omega)))
    have hs : Safe (excOf G) (meaning G A) (n+1) W h (.readAt fld (ρ i)) := by
      simpa [instantiate] using ht.sound (n+1) W h ρ he hw hh (by simpa [instantiate] using href)
    rw [hl] at hs ⊢
    apply one_step rfl hval (.readField hfd hv) _ hs
    have hout := HeapKnowledge.shift_holds (v := v) hk
    refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
    intro link hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      exact ⟨flds,code,oidb,l,(HeapLinks.aliases_eq hk.2.2.1 hj).trans hl,hfd,hv⟩
    · exact hout.2.2.1 link hm

/-- A completed read whose value meets an observation belongs to every type
the observation refines its type to, at every step count. -/
theorem slice_value {G : NormalGraph ι} {C B : Ty ι} {Q : Post} {n W h v o}
    (hs : SafePost (excOf G) (meaning G C) Q n W h v) (hv : isVal v = true)
    (hsub : BranchRefinement.ObservedSub G C B o) (hq : o.holds v) :
    SafePost (excOf G) (meaning G B) Q n W h v := by
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv',ht,hpost⟩ | hth) | ⟨_,_,_,_,_,step,_,_⟩
    · exact Or.inl (Or.inl ⟨hv',hsub _ _ _ ht hq,hpost⟩)
    · exact absurd hth (val_not_thrown hv)
    · exact False.elim (value_no_step hv step)

/-- A read of a location whose contents answer a tag, typed at its
contract `C` by the ordinary rule: its result is of every type that answer
refines `C` to. The fact is about the location the read finds, so the value
it returns is one the fact describes. -/
theorem slicedRead_sound {G : NormalGraph ι} {k i fld C B ρ n W h tag q} {R : ValueSets.ValueSet} {Q : Post}
    (base : SafePost (excOf G) (meaning G C) Q n W h (.readAt fld (ρ i)))
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hR : R.answers tag q = true)
    (hsub : BranchRefinement.ObservedSub G C B (.tag tag q))
    (hk : HeapKnowledge.Holds k ε ρ h) :
    SafePost (excOf G) (meaning G B) Q n W h (.readAt fld (ρ i)) := by
  obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
  have hq := ValueSets.ValueSet.answers_sound hR hav
  have hvv : isVal v = true := ValueSets.ValueSet.mem_isVal hav
  have step : Step h (.readAt fld (ρ i)) h v := by rw [hl]; exact hrd.step
  cases n with
  | zero => exact base
  | succ n =>
    obtain ⟨hrf, base⟩ := base
    refine ⟨hrf, ?_⟩
    rcases base with (⟨hval,_,_⟩ | hth) | ⟨U,h',t',hx,hu,step',hh',hs'⟩
    · rw [hl] at hval; simp [isVal] at hval
    · exact absurd step hth.no_step
    · obtain ⟨rfl,rfl⟩ := Step_det step' step
      exact Or.inr ⟨U,h',t',hx,hu,step',hh',slice_value hs' hvv hsub hq⟩

/-- Whether a string-keyed index reaches a key. -/
def stringIndex (d : IndexKeys × α) (fld : PropKey) : Bool :=
  d.1 == .strings && match fld with | .str _ => true | .sym _ => false

/-- Whether every alternative is a plain record naming the field `fld`,
required or optional, or a dictionary whose string index reaches it: a read
of it is then of a location of the object, or, where the key is absent,
`undefined`, since such an object has no prototype. -/
def optionalOperand (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : Bool :=
  !cs.isEmpty && cs.all fun c => match c with
    | .refs a _ vs os _ _ _ => a.any (fun p => decide (p.1 = fld)) ||
      vs.any (fun p => p.1 != lengthKey && decide (p.1 = fld)) || os.any (fun o => decide (o.key = fld))
    | .dict _ _ _ ds _ _ _ cs _ => (ds ++ cellViews cs).any (stringIndex · fld)
    | _ => false

/-- What such a read finds: the object, and, where it has the key, a
location whose contract admits only values, or else no prototype. -/
theorem optionalOperand_sound [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : optionalOperand (expand G Ref) fld = true) (hv : meaning G Ref (n+1) W v) :
    ∃ flds oid, v = .objAt flds .absent oid ∧
      (∀ l, flds.lookup fld = some l → ∃ c : Ctr (n+1), lookup W l = some c ∧
        ∀ (W' : WorldT 0) (u : Val), c 0 (by omega) W' u → isVal u = true) ∧
      (flds.lookup fld = none → flds.lookup CallArguments.protoField = none) := by
  simp only [optionalOperand, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hr
  have hp : G.plainTy Ref = true := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hr.1
    exact plain_of_mem_expand (c := c) hc
  obtain ⟨c,hm,hc,-⟩ := (expand_sem G Ref hp (n+1) W v).mp hv
  have hb := hr.2 c hm
  cases c with
  | refs a bs vs os ms ks =>
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at hb
    obtain ⟨⟨flds, oid, hvf, -, hrec⟩, _⟩ := hc.1
    subst hvf
    refine ⟨flds, oid, rfl, ?_, ?_⟩
    · intro l hl
      rcases hb with (⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨⟨g, El⟩, hmem, hne, rfl⟩) | ⟨o, hmem, rfl⟩
      · obtain ⟨l', c', hl', hw, -, hag⟩ := hrec g s (meaning G El)
          (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩)
        rw [hl] at hl'
        cases hl'
        exact ⟨c', hw, fun W' u hu => meaning_valOnly G El 0 W' u ((hag 0 (by omega) W' u).mp hu)⟩
      · obtain ⟨flds', loc, ctr, oid', obj, key, hw, imp⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hne hc.2.1
        cases obj
        rw [hl] at key
        cases key
        exact ⟨ctr, hw, fun W' u hu => meaning_valOnly G El 0 W' u (imp 0 (by omega) W' u hu)⟩
      · obtain ⟨c', hw, hsc⟩ := optT_present (List.mem_map.mpr ⟨o, hmem, rfl⟩) hc.2.2.1 hl
        exact ⟨c', hw, fun W' u hu => meaning_valOnly G o.type 0 W' u ((hsc 0 (by omega) W' u).1 hu)⟩
    · intro hl
      rcases hb with (⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨⟨g, El⟩, hmem, hne, rfl⟩) | ⟨o, hmem, rfl⟩
      · obtain ⟨l', c', hl', _⟩ := hrec g s (meaning G El)
          (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩)
        rw [hl] at hl'
        cases hl'
      · obtain ⟨flds', loc, ctr, oid', obj, key, _⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hne hc.2.1
        cases obj
        rw [hl] at key
        cases key
      · exact optT_no_proto (List.mem_map.mpr ⟨o, hmem, rfl⟩) hc.2.2.1 hl
  | dict a bs vs ds os ms ks cs =>
    obtain ⟨d, hd, hidx⟩ := List.any_eq_true.mp hb
    simp only [stringIndex, Bool.and_eq_true, beq_iff_eq] at hidx
    obtain ⟨hstr, hkey⟩ := hidx
    have hadm : d.1.Admits fld := by
      rw [hstr]; cases fld with
      | str _ => trivial
      | sym _ => simp at hkey
    obtain ⟨-, -, ⟨hds, hcs⟩, -⟩ := hc
    -- Each index the clause states is a view or a cell over the object:
    -- an object with no prototype whose string keys hold the index's values.
    have hview : dictViewT d.1 (meaning G d.2) (n+1) W v := by
      rcases List.mem_append.mp hd with hd | hd
      · exact hds d hd
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
        exact dictCellT_view (hcs y hy)
    obtain ⟨flds, oid, hvf, hproto, hkeys⟩ := hview
    subst hvf
    refine ⟨flds, oid, rfl, fun l hl => ?_, fun _ => hproto.1⟩
    obtain ⟨c', hw, hag⟩ := hkeys fld l hl hadm
    exact ⟨c', hw, fun W' u hu => meaning_valOnly G d.2 0 W' u (hag 0 (by omega) W' u hu)⟩
  | _ => simp at hb

/-- A read of a field that may be optional: it records a read link that also
covers the absent key, where it gave `undefined`. -/
theorem optionalRead_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i fld Ref A ρ n W h}
    (ht : HasTyUsing G images Γ (.readAt fld (.var i)) A) (hi : Γ[i]? = some Ref)
    (hr : optionalOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readFrame k i fld true) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨flds, oid, hl, hpres, habs⟩ := optionalOperand_sound hr (he.2 i Ref hi)
    have hs : Safe (excOf G) (meaning G A) (n+1) W h (.readAt fld (ρ i)) := by
      simpa [instantiate] using ht.sound (n+1) W h ρ he hw hh (by simpa [instantiate] using href)
    rw [hl] at hs ⊢
    have out : ∀ u, HeapLinks.ReadGave flds fld h u →
        HeapKnowledge.Holds (readFrame k i fld true) ε (push u ρ) h := by
      intro u hu
      have hout := HeapKnowledge.shift_holds (v := u) hk
      refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
      intro link hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact ⟨flds, .absent, oid, (HeapLinks.aliases_eq hk.2.2.1 hj).trans hl, hu⟩
      · exact hout.2.2.1 link hm
    cases hlk : flds.lookup fld with
    | some l =>
      obtain ⟨c, hc, hvals⟩ := hpres l hlk
      obtain ⟨u,hu,hmm⟩ := hh.1.2 l c hc
      have hval := hvals _ u (hmm 0 (by omega))
      apply one_step rfl hval (.readField hlk hu) _ hs
      exact out u (by simp [HeapLinks.ReadGave, hlk, hu])
    | none =>
      apply one_step rfl rfl (.readMissing hlk (habs hlk)) _ hs
      exact out .undef (by simp [HeapLinks.ReadGave, hlk, habs hlk])

theorem value_sound {G : NormalGraph ι} {Γ k i R A ρ n W h}
    (hr : valuesAt G Γ k i = some R) (hc : includes G A R = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (href : RefsOk W (ρ i)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (withResult (copy k i) R) ε (push v ρ) h') n W h (ρ i) := by
  have hv := valuesAt_sound hr he hk
  have hval : isVal (ρ i) = true := ValueSets.ValueSet.mem_isVal hv
  exact HeapObservations.value hval (includes_sound hc hv n W)
    (result_holds (copy_holds hk) hv) href

/-- A read link from `i`, or a slot an alias link equates with it, through
`fld` to `y`: the link a read records. -/
def linksField (k : Knowledge) (i y : Nat) (fld : PropKey) : Bool :=
  k.links.any fun g => (HeapLinks.aliases k.links i).contains g.cell && g.value == y &&
    !g.alias && g.field == fld

/-- A linked read's output: a copy of the linked value, whose links the copy
restates of the result, with what the knowledge states of paths through the
read field restated of the result (`HeapKnowledge.readAtoms`, the read
bridge), as a read the link does not give states. -/
def linkedOutput (k : Knowledge) (y : Nat) : Knowledge := HeapKnowledge.withReadAtoms (copy k y)

/-- **A linked read.** Where a read link says the object in `i` holds the
value of `y` at its field, the read gives that value, which has `y`'s type. -/
theorem linkedRead_sound {G : NormalGraph ι} {Γ k i y fld B A ρ n W h}
    (hl : linksField k i y fld = true) (hB : Γ[y]? = some B)
    (hsub : FamLe (meaning G B) (meaning G A))
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (linkedOutput k y) ε (push v ρ) h') n W h (.readAt fld (ρ i)) := by
  obtain ⟨g,hg,hm⟩ := List.any_eq_true.mp hl
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at hm
  obtain ⟨⟨⟨hal,hv⟩,ha⟩,hf⟩ := hm
  have hc : ρ g.cell = ρ i := HeapLinks.aliases_eq hk.2.2.1 hal
  have hgl := hk.2.2.1 g hg
  simp only [ha, Bool.false_eq_true, ite_false] at hgl
  have hread : ∃ flds c oid, ρ i = .objAt flds c oid ∧ ReadGave flds fld h (ρ y) := by
    split at hgl
    · obtain ⟨flds,c,oid,ho,hr⟩ := hgl
      exact ⟨flds,c,oid,hc ▸ ho,hf ▸ hv ▸ hr⟩
    · obtain ⟨flds,c,oid,l,ho,hlk,hl⟩ := hgl
      exact ⟨flds,c,oid,hc ▸ ho,ReadGave.present (hf ▸ hlk) (hv ▸ hl)⟩
  obtain ⟨flds,c,oid,ho,hr⟩ := hread
  have hty := he.2 y B hB
  have hval := (meaning_value hty).1
  cases n with
  | zero => exact href
  | succ n =>
    rw [ho] at href ⊢
    exact ⟨href, .inr ⟨trunc n (Nat.le_succ n) W, h, ρ y, WExt_refl _, WorldAdm_trunc _ hw, hr.step,
      HeapOk_trunc n W h hh,
      HeapObservations.value hval (hsub _ _ _ ((meaning_adm G B).down n W _ hty))
        (HeapKnowledge.withReadAtoms_holds (copy_holds hk)) (RefsOk_trunc _ (hr.refs hh))⟩⟩

/-- **What an arbitrary expression keeps** (a call included): the knowledge
of the empty support (`Knowledge.heapFree`), past the result slot. Its facts
are the note's assertions over variables alone, which are invariant (the
note, Derivations, "The modality"), and the separation facts, which the
note's language lacks and (T3) keeps (`Footprints.heapFree_supports`). -/
def ordinaryOutput (k : Knowledge) : Knowledge := (HeapKnowledge.shift k).heapFree

/-- **What an arbitrary expression keeps holds at every heap it ends in**:
the tolerant frame at the empty support, from the heap it starts in
(`Footprints.heapFree_frame`). -/
theorem ordinaryOutput_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) (v : Tm)
    (h' : Heap) : HeapKnowledge.Holds (ordinaryOutput k) ε (push v ρ) h' :=
  Footprints.heapFree_frame (HeapKnowledge.shift_holds hk) h'

theorem ordinary_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {subtyping : BodySubtyping G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images (subtyping := subtyping) Γ t A) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (ordinaryOutput k) ε (push v ρ) h') n W h (instantiate 0 ρ t) :=
  of_value_property (fun _ _ h' v _ => ordinaryOutput_holds hk v h') (ht.sound n W h ρ he hw hh href)

/-- The named fields, invariant fields and readonly views, of every
record-typed slot: the locations a fresh allocation is known to differ from,
read off the context's contracts. A slot of a union of records has the fields
every one of them names. -/
def contractFields [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) : List (Nat × PropKey) :=
  Γ.zipIdx.flatMap fun (A, s) => match (expand G A).head? with
    | some c => (clauseKeys c).eraseDups.filterMap fun f =>
        if fieldOperand (expand G A) f then some (s, f) else none
    | none => []

theorem contractFields_mem [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {s f}
    (hm : (s, f) ∈ contractFields G Γ) :
    ∃ Ref, Γ[s]? = some Ref ∧ fieldOperand (expand G Ref) f = true := by
  obtain ⟨⟨A,s'⟩,hA,hsel⟩ := List.mem_flatMap.mp hm
  simp only at hsel
  split at hsel
  · obtain ⟨g,_,hg⟩ := List.mem_filterMap.mp hsel
    split at hg
    · rename_i hf
      cases hg
      exact ⟨A, List.mem_zipIdx_iff_getElem?.mp hA, hf⟩
    · cases hg
  · simp at hsel

/-- Allocation retains facts about old cells and records the fresh object: one
assertion per field whose initializer is known to hold a supported primitive
predicate (`Rs`). Its locations are fresh, so every own location of it is
separated from every contract field (`others`) of the context's `n` slots,
whatever it holds: one separation fact (`HeapSeparation.allocate`). -/
def allocOutput (k : Knowledge) (Rs : List (PropKey × ValueSets.ValueSet)) (n : Nat)
    (others : List (Nat × PropKey)) : Knowledge :=
  ⟨(Rs.map fun p => (⟨0,p.2,p.1⟩ : Fact)) ++ HeapFacts.shift k.cells, HeapFacts.shift k.values,
    (HeapKnowledge.shift k).links, HeapSeparation.allocate k.separation n others, HeapKnowledge.shiftElems k.elems,
    HeapKnowledge.shiftIndices k.indices⟩

/-- The read links a literal's allocation gives: its field `f`, initialized
by slot `i`, holds what that slot held, one slot further. -/
def freshLinks (parts : List (PropKey × Nat)) : HeapLinks.Links :=
  parts.map fun p => ⟨0, p.2 + 1, false, p.1, false⟩

/-- A literal's allocation output, with the read links of its fields and, where
the literal allocates no prototype, its own-key upper bound. -/
def allocLinked (k : Knowledge) (Rs : List (PropKey × ValueSets.ValueSet)) (n : Nat)
    (others : List (Nat × PropKey)) (parts : List (PropKey × Nat)) : Knowledge :=
  let base := allocOutput k Rs n others
  let keys := parts.map Prod.fst
  let ownVal : Facts :=
    if keys.contains CallArguments.protoField then []
    else [⟨0, ValueSets.ValueSet.ofOwnKeys keys, valueField⟩]
  { base with values := ownVal ++ base.values, links := base.links ++ freshLinks parts }

private theorem lookup_slots_none : ∀ {base : Nat} {ns : List PropKey} {k : PropKey},
    k ∉ ns → (slots base ns).lookup k = none
  | _, [], _, _ => rfl
  | base, f :: fs, k, h => by
    have hne : (k == f) = false := beq_false_of_ne (fun heq => h (heq ▸ List.mem_cons_self ..))
    simp only [slots, List.lookup, hne]
    exact lookup_slots_none (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem slots_fst_mem : ∀ {base : Nat} {ns : List PropKey} {p : PropKey × Nat},
    p ∈ slots base ns → p.1 ∈ ns
  | _, [], _, h => by simp [slots] at h
  | base, f :: fs, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (slots_fst_mem h)

theorem slots_snd_ge : ∀ {base : Nat} {ns : List PropKey} {l : Nat},
    l ∈ (slots base ns).map Prod.snd → base ≤ l
  | _, [], _, h => by simp [slots] at h
  | base, f :: fs, l, h => by
    simp only [slots, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ base) (slots_snd_ge h)

/-- A fresh object's field locations lie past the old heap's end; a contract
field of a slot holds a heap value, so it lies below it. -/
theorem fresh_apart_from [DecidableEq ι] {G : NormalGraph ι} {Γ ρ n W h} {ns : List PropKey} {code : CallCode} {oid base : Nat}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hb : h.length ≤ base) :
    ∀ s g, (s, g) ∈ contractFields G Γ →
      HeapSeparation.Apart (push (.objAt (slots base ns) code oid) ρ) 0 none (s + 1) g := by
  intro s g hm l l' hl hl'
  obtain ⟨Ref,hidx,hfo⟩ := contractFields_mem hm
  obtain ⟨_,flds1,code0,oid0,l1,c1,hl0,hfd1,hlookup,_⟩ := fieldOperand_sound hfo (he.2 s Ref hidx)
  obtain ⟨u,hu,_⟩ := hh.1.2 l1 c1 hlookup
  have hlt : l1 < h.length := List.getElem?_eq_some_iff.mp hu |>.1
  have hge : base ≤ l := slots_snd_ge (by simpa [push, HeapSeparation.At] using hl)
  simp only [push, hl0, HeapSeparation.At, List.mem_singleton, exists_eq_left] at hl'
  have : l' = l1 := Option.some.inj (hl'.symm.trans hfd1)
  omega


theorem fresh_apart [DecidableEq ι] {G : NormalGraph ι} {Γ ρ n W h} {ns : List PropKey} {code : CallCode} {oid : Nat}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) :
    ∀ s g, (s, g) ∈ contractFields G Γ →
      HeapSeparation.Apart (push (.objAt (slots h.length ns) code oid) ρ) 0 none (s + 1) g := by
  exact fresh_apart_from he hh (Nat.le_refl _)

/-- The slots a fresh allocation's initializers stand in, with the field each
one fills. Nothing else can frame facts: every initializer must already be a
value this state knows about. -/
def allocationParts : List PropKey → List Tm → Option (List (PropKey × Nat))
  | [], [] => some []
  | f :: fs, .var i :: as => (allocationParts fs as).map ((f, i) :: ·)
  | _, _ => none

def allocationSlots : Tm → Option (List (PropKey × Nat))
  | .makeAt _ ns inits => allocationParts ns inits
  | _ => none

/-- What the initializers are known to hold, field by field, where that is a
supported primitive predicate; a field whose initializer is not has no fact. -/
def allocationFacts (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (slots : List (PropKey × Nat)) : List (PropKey × ValueSets.ValueSet) :=
  slots.filterMap fun p => (valuesAt G Γ k p.2).map (p.1, ·)

theorem allocationParts_eq : ∀ {ns inits parts}, allocationParts ns inits = some parts →
    ns = parts.map Prod.fst ∧ inits = parts.map fun p => Tm.var p.2 := by
  intro ns
  induction ns with
  | nil => intro inits parts h; cases inits <;> simp_all [allocationParts]
  | cons f fs ih =>
    intro inits parts h
    cases inits with
    | nil => simp [allocationParts] at h
    | cons a as =>
      cases a <;> simp only [allocationParts] at h
      all_goals try simp at h
      rename_i i
      cases hr : allocationParts fs as with
      | none => rw [hr] at h; simp at h
      | some rest =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        obtain ⟨a, ha, rfl⟩ := h
        subst ha
        obtain ⟨h1,h2⟩ := ih hr
        subst h1; subst h2
        simp

theorem allocationSlots_eq {t : Tm} {parts : List (PropKey × Nat)}
    (h : allocationSlots t = some parts) :
    ∃ code, t = .makeAt code (parts.map Prod.fst) (parts.map fun p => .var p.2) := by
  unfold allocationSlots at h
  split at h
  · rename_i code ns inits
    obtain ⟨h1,h2⟩ := allocationParts_eq h
    exact ⟨code, by rw [h1, h2]⟩
  · simp at h

theorem alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h} {code : CallCode}
    {parts : List (PropKey × Nat)}
    (hnd : (parts.map Prod.fst).Nodup)
    (hin : ∀ p ∈ parts, p.2 < Γ.length)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h
      (.makeAt code (parts.map Prod.fst) (parts.map fun p => ρ p.2))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds
        (allocLinked k (allocationFacts G Γ k parts) Γ.length (contractFields G Γ) parts)
        ε (push v ρ) h')
      n W h (.makeAt code (parts.map Prod.fst) (parts.map fun p => ρ p.2)) := by
  have hval : ∀ p ∈ parts, isVal (ρ p.2) = true := fun p hp =>
    (meaning_value (he.2 p.2 _ (List.getElem?_eq_getElem (hin p hp)))).1
  have hvals : ∀ v ∈ parts.map (fun p => ρ p.2), isVal v = true := by
    intro v hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact hval p hp
  apply one_step rfl rfl (.makeFields hvals (by simp)) _ hs
  have hshift := HeapKnowledge.shift_holds
    (v := Tm.objAt (slots h.length (parts.map Prod.fst)) code
      (h.length + (parts.map fun p => ρ p.2).length)) hk
  -- The allocation's effect is empty: the tolerant frame at `all` keeps
  -- every fact of the entry.
  have hkx : HeapKnowledge.Holds k ε ρ (h ++ (parts.map fun p => ρ p.2) ++ [.nul]) := by
    simpa only [List.append_assoc] using
      Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr (List.prefix_append h _))
  have hshiftx := HeapKnowledge.shift_holds
    (v := Tm.objAt (slots h.length (parts.map Prod.fst)) code
      (h.length + (parts.map fun p => ρ p.2).length)) hkx
  -- Field `p.1` of the fresh object is at its `i`-th location, which holds
  -- slot `p.2`'s value.
  have hfield : ∀ i (hi : i < parts.length),
      (slots h.length (parts.map Prod.fst)).lookup parts[i].1 = some (h.length + i) ∧
      (h ++ (parts.map fun p => ρ p.2) ++ [.nul])[h.length + i]? = some (ρ parts[i].2) := by
    intro i hi
    constructor
    · have hname : (parts.map Prod.fst)[i]'(by simpa using hi) = parts[i].1 := by simp
      rw [← hname]
      exact lookup_slots hnd (by simpa using hi)
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    simp only [allocLinked, allocOutput] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
      obtain ⟨p,hp,hpq⟩ := List.mem_filterMap.mp hq
      obtain ⟨R,hR,rfl⟩ := Option.map_eq_some_iff.mp hpq
      obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hp
      have hq := valuesAt_sound hR he hk
      refine ⟨slots h.length (parts.map Prod.fst), code, h.length + (parts.map fun p => ρ p.2).length,
        ρ p.2, rfl, ReadGave.present (l := h.length + i) ?_ ?_, hq⟩
      · have hname : (parts.map Prod.fst)[i]'(by simpa using hi) = p.1 := by simp [hpi]
        rw [← hname]
        exact lookup_slots hnd (by simpa using hi)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem (by simpa using hi)]
        simp [hpi]
    · exact hshiftx.1 f hf
  · intro f hf
    simp only [allocLinked, allocOutput] at hf
    rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · cases hf
      · rename_i hnp
        simp only [List.mem_singleton] at hf
        subst hf
        have hnot : CallArguments.protoField ∉ parts.map Prod.fst := by
          simpa [List.contains_iff_mem] using hnp
        simp only [push, ValueSets.ValueSet.ofOwnKeys, ValueSets.ValueSet.mem, ValueSets.Obj.mem,
          List.all_nil, Bool.true_and, ValueSets.OwnKeys.mem, Bool.and_eq_true,
          Option.isNone_iff_eq_none, List.all_eq_true, List.contains_iff_mem]
        exact ⟨lookup_slots_none hnot, fun p hp => slots_fst_mem hp⟩
    · exact hshift.2.1 f hf
  · simp only [allocLinked, allocOutput]
    refine ⟨fun g hg => ?_, HeapSeparation.allocate_holds hk.2.2.2.1 (fresh_apart he hh),
      hshiftx.2.2.2.2.1, hshiftx.2.2.2.2.2⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hshiftx.2.2.1 g hg
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨hl, hv⟩ := hfield i hi
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨_, _, _, h.length + i, rfl, hl, by simpa [push] using hv⟩

/-- An object allocated past the heap's end keeps what was known of the old
heap, and its field locations are separated from every contract field of the
context's record-typed slots. -/
theorem fresh_holds [DecidableEq ι] {G : NormalGraph ι} {Γ k ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (ns : List PropKey) (vs : List Val) (code : CallCode) :
    HeapKnowledge.Holds (allocOutput k [] Γ.length (contractFields G Γ))
      ε (push (.objAt (slots h.length ns) code oid) ρ) (h ++ vs ++ [.nul]) := by
  -- The allocation's effect is empty: the tolerant frame at `all` keeps
  -- every fact of the entry.
  have hkx : HeapKnowledge.Holds k ε ρ (h ++ vs ++ [.nul]) := by
    simpa only [List.append_assoc] using
      Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr (List.prefix_append h _))
  have hshift := HeapKnowledge.shift_holds (v := Tm.objAt (slots h.length ns) code oid) hkx
  refine ⟨?_, hshift.2.1, hshift.2.2.1, HeapSeparation.allocate_holds hk.2.2.2.1 (fresh_apart he hh),
    hshift.2.2.2.2.1, hshift.2.2.2.2.2⟩
  intro f hf
  simp only [allocOutput, List.map_nil, List.nil_append] at hf
  exact hshift.1 f hf

/-- A merge's output read links: non-optional string-field read links of `b`
(copied non-dropped keys) and of `a` (non-spine keys `b` never copies) carried
onto the freshly merged object at slot `0`. -/
@[nospecialize] def mergeLinks [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : HeapLinks.Links :=
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let B := Γ.getD b []
  k.links.filterMap fun l =>
    if l.alias || l.optional then none
    else match l.field with
      | .str f =>
        if (asB.contains l.cell && copiedKey (.str f) && !d.contains (.str f)) ||
           (asA.contains l.cell && f != "[]" && ObjectMerge.srcNever G B d (.str f))
        then some ⟨0, l.value + 1, false, .str f, false⟩
        else none
      | .sym _ => none

/-- Rewrites a path `(s, p)` across a merge into slot `0` when its first field
is preserved from `a` or `b`, otherwise shifts `s` by `1`. -/
def mergePath (asA asB : List Nat) (okA okB : String → Bool) (s : Nat) (p : List String) : Bool × Nat :=
  match p with
  | f :: _ =>
    if (asB.contains s && okB f) || (asA.contains s && okA f) then (true, 0) else (false, s + 1)
  | [] => (false, s + 1)

/-- Rewrites a linear term across a merge: field-rooted paths preserved from
`a` or `b` re-root at slot `0`; all other current terms shift by `1`. -/
def mergeTerm (asA asB : List Nat) (okA okB : String → Bool) (t : HeapKnowledge.Term) :
    Bool × HeapKnowledge.Term :=
  if t.atEntry then (false, t)
  else
    let (moved, s') := mergePath asA asB okA okB t.slot t.path
    (moved, HeapKnowledge.Term.now t.kind s' t.path)

/-- Rewrites an index shift across a merge. -/
def mergeShift (asA asB : List Nat) (okA okB : String → Bool) (sh : HeapKnowledge.IndexShift) :
    Bool × HeapKnowledge.IndexShift :=
  let pairs := sh.terms.map fun (t, c) =>
    let (m, t') := mergeTerm asA asB okA okB t
    (m, (t', c))
  (pairs.any Prod.fst, ⟨pairs.map Prod.snd, sh.offset⟩)

/-- Rewrites a quantified body guard target across a merge. -/
def mergeTarget (asA asB : List Nat) (okA okB : String → Bool) : HeapKnowledge.ElemTarget → Bool × HeapKnowledge.ElemTarget
  | .self ep => (false, .self ep)
  | .parallel s p sh ep =>
    let (m, s') := mergePath asA asB okA okB s p
    let (ms, sh') := mergeShift asA asB okA okB sh
    (m || ms, .parallel s' p sh' ep)

/-- Rewrites a quantified body variable across a merge. -/
def mergeBound (asA asB : List Nat) (okA okB : String → Bool) : HeapKnowledge.Bound → Bool × HeapKnowledge.Bound
  | .free t => let (m, t') := mergeTerm asA asB okA okB t; (m, .free t')
  | .parallel s p sh k ep =>
    let (m, s') := mergePath asA asB okA okB s p
    let (ms, sh') := mergeShift asA asB okA okB sh
    (m || ms, .parallel s' p sh' k ep)
  | b => (false, b)

/-- Rewrites a quantified body clause across a merge. -/
def mergeBodyClause (asA asB : List Nat) (okA okB : String → Bool) :
    HeapKnowledge.BodyClause → Option (Bool × HeapKnowledge.BodyClause)
  | .clause C =>
    let mb := C.vars.any fun b => (mergeBound asA asB okA okB b).1
    (C.mapVars fun b => some (mergeBound asA asB okA okB b).2).map fun C' => (mb, .clause C')
  | .guarded t g b => do
    let (mt, t') := mergeTarget asA asB okA okB t
    let (mb, b') ← mergeBodyClause asA asB okA okB b
    pure (mt || mb, .guarded t' g b')
  | .either a b => do
    let (ma, a') ← mergeBodyClause asA asB okA okB a
    let (mb, b') ← mergeBodyClause asA asB okA okB b
    pure (ma || mb, .either a' b')

/-- Rewrites a guard path root across a merge: field-rooted paths on `b` (when
`a` never holds the field or a prototype) or `a` (when `b` never copies the
field) re-root onto slot `0`, preserving both present values and absent
(`undefined`) fields; all other roots shift by `1`. -/
def mergeGuardPath (asA asB : List Nat) (okA okBGuard : String → Bool) (s : Nat) : List String → Bool × Nat
  | f :: _ =>
    if (asB.contains s && okBGuard f) || (asA.contains s && okA f) then (true, 0) else (false, s + 1)
  | [] => (false, s + 1)

def mergeIndexBound (asA asB : List Nat) (okA okB : String → Bool) (b : HeapKnowledge.IndexBound) :
    Bool × HeapKnowledge.IndexBound :=
  match b.base with
  | none => (false, b)
  | some t =>
    let (m, t') := mergeTerm asA asB okA okB t
    (m, { b with base := some t' })

/-- Rewrites an unconditional index fact across a merge, returning `(moved, F')`
where `moved` records whether at least one path moved onto slot `0`. -/
def mergeFact (asA asB : List Nat) (okA okB okBGuard : String → Bool) : IndexFact → Option (Bool × IndexFact)
  | .linear F =>
    let pairs := F.vars.map fun t => (t, mergeTerm asA asB okA okB t)
    (F.mapVars fun t => some (mergeTerm asA asB okA okB t).2).map fun F' => (pairs.any (·.2.1), .linear F')
  | .spineApart s p o q =>
    let (m1, s') := mergePath asA asB okA okB s p
    let (m2, o') := mergePath asA asB okA okB o q
    some (m1 || m2, .spineApart s' p o' q)
  | .every s p start stop body =>
    let (ms, s') := mergePath asA asB okA okB s p
    let (msta, start') := mergeIndexBound asA asB okA okB start
    let (mst, stop') := mergeIndexBound asA asB okA okB stop
    match body.mapM (mergeBodyClause asA asB okA okB) with
    | some pairs => some (ms || msta || mst || pairs.any (·.1), .every s' p start' stop' (pairs.map (·.2)))
    | none => none
  | .guarded s p tag inner =>
    let (mg, s') := mergeGuardPath asA asB okA okBGuard s p
    (mergeFact asA asB okA okB okBGuard inner).map fun (mi, inner') => (mg || mi, .guarded s' p tag inner')
  | _ => none

/-- The index atoms preserved onto the freshly merged object at slot `0`. -/
@[nospecialize] def mergeIndices [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : List IndexAtom :=
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let A := Γ.getD a []
  let B := Γ.getD b []
  let okB := fun f => copiedKey (.str f) && !d.contains (.str f)
  let okA := fun f => f != "[]" && ObjectMerge.srcNever G B d (.str f)
  let okBGuard := fun f => okB f && !ObjectMerge.indexKey (.str f) &&
    ObjectMerge.accNever G A (.str f) && ObjectMerge.accNever G A CallArguments.protoField
  k.indices.filterMap fun atom =>
    if atom.cond.isSome then none
    else match mergeFact asA asB okA okB okBGuard atom.fact with
      | some (true, F') => some { fact := F' }
      | _ => none

/-- A merge's output knowledge: the fresh allocation's knowledge plus read links
and field-rooted index facts preserved from `a` and `b`. -/
@[nospecialize] def mergeLinked [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : Knowledge :=
  let base := allocOutput k [] Γ.length (contractFields G Γ)
  { base with
    links := base.links ++ mergeLinks G Γ k d a b
    indices := base.indices ++ mergeIndices G Γ k d a b }

private theorem lookup_slots_of_lookup {base : Nat} {ps : List (PropKey × Tm)} {h : Heap} {k : PropKey} {v : Tm}
    (hnd : (ps.map Prod.fst).Nodup) (hlk : ps.lookup k = some v) (hbase : base = h.length) :
    ∃ l, (slots base (ps.map Prod.fst)).lookup k = some l ∧ (h ++ ps.map Prod.snd ++ [.nul])[l]? = some v := by
  subst hbase
  have hmem : (k, v) ∈ ps := HeapKnowledge.lookup_mem' hlk
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨h.length + i, ?_, ?_⟩
  · have hname : (ps.map Prod.fst)[i]'(by simpa using hi) = k := by simp [hpi]
    rw [← hname]
    exact lookup_slots hnd (by simpa using hi)
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp [hpi]

private theorem heap_val_isVal {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h) {l : Nat} {v : Tm}
    (hv : h[l]? = some v) : isVal v = true := by
  have hlt : l < (entries W).length := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    have hlen : h.length = (entries W).length := by simpa using hh.1.1
    omega
  obtain ⟨r, hr⟩ := roleAt_some hlt
  obtain ⟨u, hu, hsh⟩ := hh.2 l r hr
  rw [hv] at hu; cases hu
  cases r with
  | mk b o =>
    cases b with
    | field _ | cell _ | elem =>
      have hc := hsh.1
      cases v <;> simp_all [Cat, isSourceVal, isVal]
    | spine f => cases f with
      | array => obtain ⟨ls, rfl⟩ := hsh.1; rfl
      | view f N => obtain ⟨cs, rfl, _⟩ := hsh.1; rfl
    | identity => rw [hsh.1]; rfl

private theorem merge_readPath_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps)
    {s : Nat} {p : List String} {w : Val}
    (hr : HeapKnowledge.readPath h (ρ s) p = some w) :
    HeapKnowledge.readPath (h ++ ps.map Prod.snd ++ [.nul])
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
        (mergePath (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) s p).2) p = some w := by
  let r := Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  have hext : ∀ {u : Val} {q : List String} {z : Val},
      HeapKnowledge.readPath h u q = some z → HeapKnowledge.readPath h' u q = some z := fun hq => by
    have : h' = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [h', List.append_assoc]
    rw [this]; exact HeapKnowledge.readPath_extend _ hq
  cases p with
  | nil =>
    simp only [mergePath, push]
    exact hext hr
  | cons f q =>
    simp only [mergePath]
    split
    · rename_i hcond
      simp only [push]
      cases hs : ρ s with
      | objAt fs cd oid =>
        rw [hs] at hr
        simp only [HeapKnowledge.readPath] at hr
        cases hlk : fs.lookup (.str f) with
        | none => simp only [hlk] at hr; cases hr
        | some l =>
          simp only [hlk] at hr
          cases hvl : h[l]? with
          | none => simp only [hvl] at hr; cases hr
          | some v =>
            simp only [hvl] at hr
            have hval : isVal v = true := heap_val_isVal hh hvl
            have hps : ps.lookup (.str f) = some v := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcond
              rcases hcond with ⟨hmemB, hkB, hdB⟩ | ⟨hmemA, hspA, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB (by simpa using hdB) hlk hvl hval
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                have hsp : PropKey.str f ≠ arraySpineKey := by
                  intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
            obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
            simp only [HeapKnowledge.readPath, hl', hv']
            exact hext hr
      | _ => rw [hs] at hr; simp [HeapKnowledge.readPath] at hr
    · simp only [push]
      exact hext hr

private theorem merge_termValue_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) {t : HeapKnowledge.Term} {z : Int}
    (ht : HeapKnowledge.termValue ε ρ h t = some z) :
    HeapKnowledge.termValue ε
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
      (h ++ ps.map Prod.snd ++ [.nul])
      (mergeTerm (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2 = some z := by
  unfold mergeTerm
  cases hae : t.atEntry
  · simp only [Bool.false_eq_true, ite_false]
    rw [HeapKnowledge.termValue_now hae] at ht
    rw [HeapKnowledge.termValue_now rfl]
    simp only [HeapKnowledge.termAt, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨w, hw, hkv⟩ := ht
    refine ⟨w, merge_readPath_eq hb he hk hh hparts hw, ?_⟩
    have : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [List.append_assoc]
    rw [this]
    cases hknd : t.kind with
    | value | view | strLength | bitMask _ | floor | ceil | trunc => rw [hknd] at hkv; exact hkv
    | length => rw [hknd] at hkv; exact HeapKnowledge.lengthOf_extend _ hkv
  · simp only [ite_true]
    rw [HeapKnowledge.termValue_entry_invariant (ρ' := ρ) (h' := h) hae]
    exact ht

private theorem merge_shift_eval [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) {sh : HeapKnowledge.IndexShift} {i j : Nat}
    (hsh : sh.eval ε ρ h i = some j) :
    (mergeShift (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
      (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
      (fun f => copiedKey (.str f) && !d.contains (.str f)) sh).2.eval ε
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
      (h ++ ps.map Prod.snd ++ [.nul]) i = some j := by
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let okA := fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f)
  let okB := fun f => copiedKey (.str f) && !d.contains (.str f)
  let ρ' := push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  let f : HeapKnowledge.Term → HeapKnowledge.Term := fun t => (mergeTerm asA asB okA okB t).2
  have hterms : (mergeShift asA asB okA okB sh).2.terms = sh.terms.map fun p => (f p.1, p.2) := by
    simp [mergeShift, f, List.map_map, Function.comp_def]
  have hdef : ∀ (ts : Linear.Form HeapKnowledge.Term),
      (ts.all fun p => (HeapKnowledge.termValue ε ρ h p.1).isSome) = true →
      ((ts.map fun p => (f p.1, p.2)).all fun p => (HeapKnowledge.termValue ε ρ' h' p.1).isSome) = true ∧
      Linear.Form.eval (HeapKnowledge.termValuation ε ρ' h') (ts.map fun p => (f p.1, p.2)) =
        Linear.Form.eval (HeapKnowledge.termValuation ε ρ h) ts := by
    intro ts
    induction ts with
    | nil => intro _; simp [Linear.Form.eval]
    | cons p ts ih =>
      intro hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hall.1
      have hz' : HeapKnowledge.termValue ε ρ' h' (f p.1) = some z :=
        merge_termValue_eq hb he hk hh hparts hz
      obtain ⟨hd, hev⟩ := ih hall.2
      refine ⟨?_, ?_⟩
      · simp [hz', hd]
      · simp [Linear.Form.eval, HeapKnowledge.termValuation, hz, hz', hev]
  simp only [HeapKnowledge.IndexShift.eval] at hsh ⊢
  split at hsh
  · rename_i hall
    obtain ⟨hd, hev⟩ := hdef sh.terms hall
    have hoff : (mergeShift asA asB okA okB sh).2.offset = sh.offset := rfl
    change (if _ : _ then _ else _) = some j
    rw [hterms, hoff, dite_eq_left, hev]
    · exact hsh
    · exact hd
  · cases hsh

private theorem mapM_mem_rev {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y', hy', ys', hys, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hy'⟩
    · obtain ⟨x', hx', hfx'⟩ := mapM_mem_rev hys y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem linearClause_holdsAt_mapVars_mp {V W : Type} {f : V → Option W}
    {val : V → Option Int} {val' : W → Option Int}
    {F : LinearClause V} {G : LinearClause W} (hm : F.mapVars f = some G)
    (hf : ∀ x ∈ F.vars, ∀ y z, f x = some y → val x = some z → val' y = some z)
    (hF : F.HoldsAt val) : G.HoldsAt val' := by
  induction F generalizing G with
  | atom F =>
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hG fun x hx y hy => ?_).mpr hF.2⟩
    · obtain ⟨x, hx, hxy⟩ := Linear.Fact.mapVars_vars hG y hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      simp [hf x hx y z hxy hz]
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      simp [hz, hf x hx y z hy hz]
  | either A B ihA ihB =>
    simp only [LinearClause.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨A', hA, B', hB, rfl⟩ := hm
    rcases hF with hA' | hB'
    · exact Or.inl (ihA hA (fun x hx => hf x (List.mem_append_left _ hx)) hA')
    · exact Or.inr (ihB hB (fun x hx => hf x (List.mem_append_right _ hx)) hB')

private theorem mergeBodyClause_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    {ls : List (Option Nat)} {i : Nat}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) :
    ∀ {C C' : HeapKnowledge.BodyClause} {m : Bool},
      mergeBodyClause (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) C = some (m, C') →
      C.HoldsAt ε ρ h ls i →
      C'.HoldsAt ε
        (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
        (h ++ ps.map Prod.snd ++ [.nul]) ls i
  | .clause F, C', m, hm, hF => by
    obtain ⟨F', hF', hpair⟩ := Option.map_eq_some_iff.mp hm
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
      simp [List.append_assoc]
    refine linearClause_holdsAt_mapVars_mp hF' (fun x _ y z hy hz => ?_) hF
    cases x with
    | free t =>
      cases hy
      exact merge_termValue_eq hb he hk hh hparts hz
    | index => cases hy; exact hz
    | elem | offset _ =>
      cases hy
      rw [hext_eq]
      exact HeapKnowledge.boundValue_extend (ps.map Prod.snd ++ [.nul]) hz
    | project k q =>
      cases hy
      rw [hext_eq]
      exact HeapKnowledge.boundValue_extend (ps.map Prod.snd ++ [.nul]) hz
    | parallel s1 p1 sh1 k1 ep1 =>
      cases hy
      simp only [mergeBound, HeapKnowledge.boundValue] at hz ⊢
      cases hsh : sh1.eval ε ρ h i with
      | none => simp [hsh] at hz
      | some j =>
        simp only [hsh] at hz
        rw [merge_shift_eval hb he hk hh hparts hsh]
        cases hrp : HeapKnowledge.readPath h (ρ s1) p1 with
        | none => simp [hrp] at hz
        | some arr =>
          simp only [hrp] at hz
          rw [merge_readPath_eq hb he hk hh hparts hrp]
          cases hea : HeapKnowledge.elementsOf arr with
          | none => simp [hea] at hz
          | some st' =>
            simp only [hea] at hz
            cases hls' : h[st']?.bind spineEntries with
            | none => simp [hls'] at hz
            | some ls' =>
              simp only [hls'] at hz
              simp only [hea, hext_eq, HeapKnowledge.spineEntries_extend _ hls']
              cases hli : ls'[j]? with
              | none => simp [hli] at hz
              | some o =>
                cases o with
                | none => simp [hli] at hz
                | some l =>
                  simp only [hli] at hz
                  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp hz
                  exact Option.bind_eq_some_iff.mpr
                    ⟨v, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv,
                      HeapKnowledge.termValue_extend _ ht⟩
  | .guarded t g B, C', m, hm, hB => by
    simp only [mergeBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨mb, B'⟩, hB', -, rfl⟩ := hm
    have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
      simp [List.append_assoc]
    have hread : ∀ w, t.read ε ρ h ls i = some w →
        (mergeTarget (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2.read ε
          (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
          (h ++ ps.map Prod.snd ++ [.nul]) ls i = some w := by
      intro w hw
      cases t with
      | self ep =>
        rw [hext_eq]
        exact HeapKnowledge.ElemTarget.read_extend _ hw
      | parallel s1 p1 sh1 ep1 =>
        simp only [mergeTarget, HeapKnowledge.ElemTarget.read] at hw ⊢
        cases hsh : sh1.eval ε ρ h i with
        | none => simp [hsh] at hw
        | some j =>
          simp only [hsh] at hw
          rw [merge_shift_eval hb he hk hh hparts hsh]
          cases hrp : HeapKnowledge.readPath h (ρ s1) p1 with
          | none => simp [hrp] at hw
          | some arr =>
            simp only [hrp] at hw
            rw [merge_readPath_eq hb he hk hh hparts hrp]
            cases hea : HeapKnowledge.elementsOf arr with
            | none => simp [hea] at hw
            | some st' =>
              simp only [hea] at hw
              cases hls' : h[st']?.bind spineEntries with
              | none => simp [hls'] at hw
              | some ls' =>
                simp only [hls'] at hw
                simp only [hea, hext_eq, HeapKnowledge.spineEntries_extend _ hls']
                cases hli : ls'[j]? with
                | none => simp [hli] at hw
                | some o =>
                  cases o with
                  | none => simp [hli] at hw
                  | some l =>
                    simp only [hli] at hw
                    obtain ⟨v', hv', hrg⟩ := Option.bind_eq_some_iff.mp hw
                    exact Option.bind_eq_some_iff.mpr
                      ⟨v', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv').1]; exact hv',
                        HeapKnowledge.readGuard_extend _ hrg⟩
    have hep : (mergeTarget (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2.ownElement = t.ownElement := by
      cases t <;> rfl
    rcases hB with ⟨w, hw, hg⟩ | ⟨hp, hB⟩
    · exact .inl ⟨w, hread w hw, hg⟩
    · exact .inr ⟨fun hne => let ⟨w, hw⟩ := hp (hep ▸ hne); ⟨w, hread w hw⟩,
        mergeBodyClause_holds hb he hk hh hparts hB' hB⟩
  | .either A B, C', m, hm, hB => by
    simp only [mergeBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨ma, A'⟩, hA', ⟨mb, B'⟩, hB', -, rfl⟩ := hm
    exact hB.imp (mergeBodyClause_holds hb he hk hh hparts hA') (mergeBodyClause_holds hb he hk hh hparts hB')

private theorem merge_readGuard_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (ha : a < Γ.length) (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps)
    {s : Nat} {p : List String} {w : Val}
    (hr : HeapKnowledge.readGuard h (ρ s) p = some w) :
    HeapKnowledge.readGuard (h ++ ps.map Prod.snd ++ [.nul])
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
        (mergeGuardPath (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f) && !ObjectMerge.indexKey (.str f) &&
            ObjectMerge.accNever G (Γ.getD a []) (.str f) && ObjectMerge.accNever G (Γ.getD a []) CallArguments.protoField) s p).2) p = some w := by
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  have hext : ∀ {u : Val} {q : List String} {z : Val},
      HeapKnowledge.readGuard h u q = some z → HeapKnowledge.readGuard h' u q = some z := fun hq => by
    have : h' = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [h', List.append_assoc]
    rw [this]; exact HeapKnowledge.readGuard_extend _ hq
  cases p with
  | nil =>
    simp only [mergeGuardPath, push]
    exact hext hr
  | cons f q =>
    simp only [mergeGuardPath]
    split
    · rename_i hcond
      simp only [push]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
      cases hs : ρ s with
      | objAt fs cd oid =>
        rw [hs] at hr
        simp only [HeapKnowledge.readGuard] at hr
        cases hlk : fs.lookup (.str f) with
        | some l =>
          simp only [hlk] at hr
          cases hvl : h[l]? with
          | none => simp only [hvl] at hr; cases hr
          | some v =>
            simp only [hvl] at hr
            have hval : isVal v = true := heap_val_isVal hh hvl
            have hps : ps.lookup (.str f) = some v := by
              rcases hcond with ⟨hmemB, ⟨⟨⟨⟨hkB, hdB⟩, _⟩, _⟩, _⟩⟩ | ⟨hmemA, hspA, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB hdB hlk hvl hval
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                have hsp : PropKey.str f ≠ arraySpineKey := by
                  intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
            obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
            simp only [HeapKnowledge.readGuard, hl', hv']
            exact hext hr
        | none =>
          simp only [hlk] at hr
          split at hr
          · rename_i hproto
            have ⟨hps_none, hproto_none⟩ : ps.lookup (.str f) = none ∧ ps.lookup CallArguments.protoField = none := by
              rcases hcond with ⟨hmemB, ⟨⟨⟨⟨_, _⟩, hni⟩, hna⟩, hnp⟩⟩ | ⟨hmemA, _, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                have hAm : meaning G (Γ.getD a []) n W (ρ a) := by
                  have hg := List.getElem?_eq_getElem ha
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 a _ hg
                exact ⟨ObjectMerge.mergeParts_lookup_b_none hna hAm hparts hsb hni hlk,
                  ObjectMerge.mergeParts_proto_none_acc hnp hAm hparts⟩
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                exact ⟨ObjectMerge.mergeParts_lookup_a_none hnev hBm hparts hsa hlk,
                  ObjectMerge.mergeParts_proto_none hparts hsa hproto⟩
            have hnotin_f : PropKey.str f ∉ ps.map Prod.fst := by
              intro hmem; obtain ⟨_, hv⟩ := ObjectMerge.lookup_isSome hmem; rw [hps_none] at hv; cases hv
            have hnotin_p : CallArguments.protoField ∉ ps.map Prod.fst := by
              intro hmem; obtain ⟨_, hv⟩ := ObjectMerge.lookup_isSome hmem; rw [hproto_none] at hv; cases hv
            simp only [HeapKnowledge.readGuard, ObjectMerge.lookup_slots_none hnotin_f,
              ObjectMerge.lookup_slots_none hnotin_p, ite_true]
            exact hext hr
          · cases hr
      | _ => rw [hs] at hr; simp [HeapKnowledge.readGuard] at hr
    · simp only [push]
      exact hext hr

private theorem mergeFact_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (ha : a < Γ.length) (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) :
    ∀ {F F' : IndexFact} {m : Bool},
      mergeFact (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f) && !ObjectMerge.indexKey (.str f) &&
          ObjectMerge.accNever G (Γ.getD a []) (.str f) && ObjectMerge.accNever G (Γ.getD a []) CallArguments.protoField) F = some (m, F') →
      F.HoldsAt ε ρ h →
      F'.HoldsAt ε
        (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
        (h ++ ps.map Prod.snd ++ [.nul]) := by
  let r := Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  intro F
  induction F with
  | linear L =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    obtain ⟨L', hL', hpair⟩ := Option.map_eq_some_iff.mp hmf
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    have hval : ∀ x ∈ L.vars, ∀ y,
        some (mergeTerm (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) x).2 = some y →
        HeapKnowledge.termValuation ε (push r ρ) h' y = HeapKnowledge.termValuation ε ρ h x := by
      intro x hx y hy
      cases hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      have htv := merge_termValue_eq hb he hk hh hparts hz
      simp only [HeapKnowledge.termValuation, hz, htv, r, h']
    refine ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hL' hval).mpr hF.2⟩
    obtain ⟨x, hx, hxy⟩ := Linear.Fact.mapVars_vars hL' y hy
    cases hxy
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
    have htv := merge_termValue_eq hb he hk hh hparts hz
    simp only [htv, Option.isSome_some]
  | spineApart s1 p1 s2 p2 =>
    intro F' m hmf hF
    simp only [mergeFact, Option.some.injEq, Prod.mk.injEq] at hmf
    obtain ⟨-, rfl⟩ := hmf
    obtain ⟨u, w, hu, hw, hne⟩ := hF
    exact ⟨u, w, merge_readPath_eq hb he hk hh hparts hu, merge_readPath_eq hb he hk hh hparts hw, hne⟩
  | every s1 p1 start stop body =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    split at hmf
    · rename_i pairs hpairs
      simp only [Option.some.injEq, Prod.mk.injEq] at hmf
      obtain ⟨-, rfl⟩ := hmf
      obtain ⟨w, sto, ls, m0, m', hw, hsto, hls, hm0, hm', hall⟩ := hF
      have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
        simp [List.append_assoc]
      have hmb : ∀ (bd : HeapKnowledge.IndexBound) (z : Int), bd.eval ε ρ h = some z →
          (mergeIndexBound (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
            (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
            (fun f => copiedKey (.str f) && !d.contains (.str f)) bd).2.eval ε
              (push r ρ) h' = some z := by
        intro bd z hbd
        cases bd with
        | mk bs off =>
          cases bs with
          | none => exact hbd
          | some t =>
            simp only [mergeIndexBound, HeapKnowledge.IndexBound.eval, Option.map_eq_some_iff] at hbd ⊢
            obtain ⟨v, hv, rfl⟩ := hbd
            exact ⟨v, merge_termValue_eq hb he hk hh hparts hv, rfl⟩
      refine ⟨w, sto, ls, m0, m', merge_readPath_eq hb he hk hh hparts hw, hsto, ?_,
        hmb start m0 hm0, hmb stop m' hm', fun i hlo hi C' hC' => ?_⟩
      · rw [hext_eq]; exact HeapKnowledge.spineEntries_extend _ hls
      · obtain ⟨⟨mb, C''⟩, hp, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨C, hC, hCC'⟩ := mapM_mem_rev hpairs (mb, C'') hp
        exact mergeBodyClause_holds hb he hk hh hparts hCC' (hall i hlo hi C hC)
    · cases hmf
  | guarded s1 p1 tag inner ih =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    obtain ⟨⟨mi, inner'⟩, hinner, hpair⟩ := Option.map_eq_some_iff.mp hmf
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    obtain ⟨w, hw, hor⟩ := hF
    exact ⟨w, merge_readGuard_eq ha hb he hk hh hparts hw, hor.imp id (ih hinner)⟩
  | _ => intro F' m hmf _; simp [mergeFact] at hmf

/-- A merge of two values reads the heap and allocates a fresh object: what
was known of the heap stays known, the new object's fields are distinct from
the context's contract fields, and read links and field-rooted index facts from
`b` (for copied non-dropped keys) and `a` (for keys `b` never copies) carry onto
the merged object. -/
theorem merge_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h}
    {d : List PropKey} {a b : Nat}
    (ha : a < Γ.length) (hb : b < Γ.length)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h (.merge d (ρ a) (ρ b))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (mergeLinked G Γ k d a b) ε (push v ρ) h')
      n W h (.merge d (ρ a) (ρ b)) := by
  have hva := (meaning_value (he.2 a _ (List.getElem?_eq_getElem ha))).1
  have hvb := (meaning_value (he.2 b _ (List.getElem?_eq_getElem hb))).1
  cases n with
  | zero => exact hs
  | succ p =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h1,t1,hx,hu,step,hh1,hs1⟩
    · simp [isVal] at hval
    · obtain ⟨v, hr, _⟩ := hr
      cases hr with
      | mergeC1 hr => rw [raises_not_val hr] at hva; contradiction
      | mergeC2 _ hr => rw [raises_not_val hr] at hvb; contradiction
    · cases step with
      | mergeC1 s => exact absurd s (value_no_step hva)
      | mergeC2 _ s => exact absurd s (value_no_step hvb)
      | mergeV _ha _hb hparts =>
        rename_i ps
        refine Or.inr ⟨U, h, _, hx, hu, .mergeV hva hvb hparts, hh1, ?_⟩
        refine one_step rfl rfl (.makeFields ?vals (by simp)) ?post hs1
        case vals =>
          intro v hv
          obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hv
          rcases mergeParts_vals hparts e hm with h1 | ⟨-, h2⟩ | ⟨u, h3⟩
          · rw [h1]; rfl
          · exact h2
          · rw [h3]; rfl
        case post =>
          have hbase := fresh_holds (k := k) (oid := h.length + (ps.map Prod.snd).length) he hk hh (ps.map Prod.fst) (ps.map Prod.snd) .absent
          refine ⟨hbase.1, hbase.2.1, ?_, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_⟩
          · intro g hg
            simp only [mergeLinked, List.mem_append] at hg
            rcases hg with hg | hg
            · exact hbase.2.2.1 g hg
            · obtain ⟨l, hl, hgm⟩ := List.mem_filterMap.mp hg
              split at hgm
              · cases hgm
              · rename_i hflag
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hflag
                cases hlf : l.field with
                | sym _ => simp only [hlf] at hgm; cases hgm
                | str f =>
                  simp only [hlf] at hgm
                  split at hgm
                  · rename_i hcond
                    simp only [Option.some.injEq] at hgm
                    subst hgm
                    have hlg := hk.2.2.1 l hl
                    simp only [hflag.1, hflag.2, Bool.false_eq_true, ite_false] at hlg
                    obtain ⟨fs, cd, oid, loc, hcell, hlk, hvl⟩ := hlg
                    rw [hlf] at hlk
                    have hval : isVal (ρ l.value) = true := heap_val_isVal hh hvl
                    have hps : ps.lookup (.str f) = some (ρ l.value) := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcond
                      rcases hcond with ⟨⟨hmemB, hkB⟩, hdB⟩ | ⟨⟨hmemA, hspA⟩, hnev⟩
                      · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hcell
                        exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB (by simpa using hdB) hlk hvl hval
                      · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hcell
                        have hBm : meaning G (Γ.getD b []) (p + 1) W (ρ b) := by
                          have hg := List.getElem?_eq_getElem hb
                          rw [List.getD_eq_getElem?_getD, hg]
                          exact he.2 b _ hg
                        have hsp : PropKey.str f ≠ arraySpineKey := by
                          intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                        exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
                    obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
                    simp only [Bool.false_eq_true, ite_false]
                    exact ⟨_, _, _, l', rfl, hl', by simpa [push] using hv'⟩
                  · cases hgm
          · intro atom hatom hcond
            simp only [mergeLinked, List.mem_append] at hatom
            rcases hatom with hatom | hatom
            · exact hbase.2.2.2.2.2 atom hatom hcond
            · obtain ⟨orig, horig, hmap⟩ := List.mem_filterMap.mp hatom
              split at hmap
              · cases hmap
              · rename_i hnone
                have hnone' : orig.cond = none := by cases hc : orig.cond <;> simp_all
                split at hmap
                · rename_i F' hmf
                  simp only [Option.some.injEq] at hmap
                  subst hmap
                  have hF := hk.2.2.2.2.2 orig horig fun c hc => by rw [hnone'] at hc; cases hc
                  have hlen : (ps.map Prod.snd).length = ps.length := List.length_map ..
                  rw [hlen]
                  exact mergeFact_holds ha hb he hk hh hparts hmf hF
                · cases hmap

/-- An allocation at a computed key, of two values, allocates a fresh
object: what was known of the heap stays known, and the new object's field is
distinct from the context's contract fields, as a literal's are. -/
theorem makeKey_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h}
    {a b : Tm}
    (hva : isVal a = true) (hvb : isVal b = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h (.makeKey a b)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (allocOutput k [] Γ.length (contractFields G Γ)) ε (push v ρ) h')
      n W h (.makeKey a b) := by
  cases n with
  | zero => exact hs
  | succ p =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h1,t1,hx,hu,step,hh1,hs1⟩
    · simp [isVal] at hval
    · obtain ⟨v, hr, _⟩ := hr
      cases hr with
      | makeKeyC1 hr => rw [raises_not_val hr] at hva; contradiction
      | makeKeyC2 _ hr => rw [raises_not_val hr] at hvb; contradiction
    · cases step with
      | makeKeyC1 s => exact absurd s (value_no_step hva)
      | makeKeyC2 _ s => exact absurd s (value_no_step hvb)
      | makeKeyV _ hf =>
        refine Or.inr ⟨U, h, _, hx, hu, .makeKeyV hvb hf, hh1, ?_⟩
        exact one_step rfl rfl (.makeFields (by simpa using hvb) (by simp))
          (fresh_holds he hk hh _ _ _) hs1


end Verification.HeapExpressionRules
