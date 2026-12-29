module

public import Verification.Model.Denotational.Footprints.IndexFacts

@[expose] public section

/-! **Relational composition** (the note "Tolerant frames", rule Call;
ARITHMETIC.md, "Two-state postconditions"): the linear facts after a step,
from the linear facts before it and a relation between the two states.

A step relates the state before it, `ρ, h`, and the state after it,
`ρ', h'`, both read at one entry state `ε` (the run's own, fixed). A
relation's variables are terms read in either state (`StepVar`): a
`before` variable is a logical name of a value of the state before the
step, no slot of any environment. The facts after the step are the facts
before it with each term the step keeps read after it, and each term it
changes replaced by its value the relation defines (`b = k - rest`), or
eliminated by Fourier–Motzkin where the relation bounds it; what remains
names after-terms alone. -/
namespace Verification.HeapKnowledge

variable {ε : EntryState}

/-- A variable of a relation between the states before and after a step: a
term read before the step, or a term read after it. -/
inductive StepVar where
  | before (t : Term)
  | after (t : Term)
  deriving DecidableEq, Repr, Hashable

namespace StepVar

/-- An order on variables: every before-variable first, each class by the
order of terms. -/
def lt : StepVar → StepVar → Bool
  | .before a, .before b => a.before b
  | .before _, .after _ => true
  | .after _, .before _ => false
  | .after a, .after b => a.before b

instance : LT StepVar := ⟨fun a b => a.lt b = true⟩

instance : DecidableRel (α := StepVar) (· < ·) := fun a b => inferInstanceAs (Decidable (a.lt b = true))

/-- What a variable denotes: a before-term at `ρ, h`, an after-term at
`ρ', h'`, both at the entry state `ε`. -/
def value (ε : EntryState) (ρ : Env) (h : Heap) (ρ' : Env) (h' : Heap) : StepVar → Int
  | .before t => termValuation ε ρ h t
  | .after t => termValuation ε ρ' h' t

/-- Whether a variable is a before-variable. -/
def isBefore : StepVar → Bool
  | .before _ => true
  | .after _ => false

end StepVar

/-- **A step's relation**: linear facts over before- and after-terms,
after-terms the step states defined, and before-terms it states defined
before it (a callee's post that holds defines its terms,
`IndexFact.defines_holds`). -/
structure StepRelation where
  facts : List (Linear.Fact StepVar)
  defined : List Term := []
  definedBefore : List Term := []

/-- A relation holds of a step from `ρ, h` to `ρ', h'`: each fact holds
wherever its before-terms denote integers, each `defined` term denotes
one after the step wherever all its facts' before-terms do, and each
`definedBefore` term denotes one before it. -/
def StepRelation.Holds (R : StepRelation) (ε : EntryState) (ρ : Env) (h : Heap) (ρ' : Env) (h' : Heap) : Prop :=
  (∀ F ∈ R.facts, (∀ t, StepVar.before t ∈ F.vars → (termValue ε ρ h t).isSome) →
    F.Holds (StepVar.value ε ρ h ρ' h')) ∧
  ((∀ F ∈ R.facts, ∀ t, StepVar.before t ∈ F.vars → (termValue ε ρ h t).isSome) →
    ∀ t ∈ R.defined, (termValue ε ρ' h' t).isSome) ∧
  (∀ t ∈ R.definedBefore, (termValue ε ρ h t).isSome)


/-! ## Rule Entry

The note's rule Entry at a step: the facts known before it, `old(Σ)`, and
the step's exit specification `Q` with its transition, are the premises;
each fact put into the knowledge after the step is a consequence of them
by the composition's arithmetic (`compose`: substitution and
Fourier–Motzkin elimination of the before-variables), each of its terms
defined after the step. The transition enters as the terms it keeps, read
after the step, and the relation of the terms it grows (`growth`); `Q` as
a relation between the two states. -/

/-- **Rule Entry's premises at a step**: the linear facts before it
(`old(Σ)`), the terms the step keeps, each read after it, and the relation
the exit specification and the transition state between the two states. -/
structure Entry where
  kept : Term → Option Term
  before : List (Linear.Fact Term)
  rel : StepRelation

/-- Rule Entry's premises hold of a step from `ρ, h` to `ρ', h'`: the facts
before hold before it, each kept term denotes after the step what it
denoted before, and the relation holds of the step. -/
structure Entry.Holds (E : Entry) (ε : EntryState) (ρ : Env) (h : Heap) (ρ' : Env) (h' : Heap) : Prop where
  before : ∀ F ∈ E.before, (IndexFact.linear F).HoldsAt ε ρ h
  kept : ∀ t t' n, E.kept t = some t' → termValue ε ρ h t = some n → termValue ε ρ' h' t' = some n
  rel : E.rel.Holds ε ρ h ρ' h'

def beforeTerms (before : List (Linear.Fact Term)) : List Term := before.flatMap (·.vars)

/-! ## The change's own relation

A step's effect relates each term's value before it and after it by the
change it makes to the locations the term reads (`Changes`): equal where it
keeps them (`Term.keptBy`, read by `compose`'s `kept`), at most where it
grows the spine a length term reads and keeps its path (`Term.grownBy`),
nothing otherwise. The relational context of a composition is the post's
relation, the facts before, and this one (`R.join (growth grown before)`). -/

/-- Two relations of one step, both stated. -/
def StepRelation.join (R S : StepRelation) : StepRelation :=
  { facts := R.facts ++ S.facts, defined := R.defined ++ S.defined,
    definedBefore := R.definedBefore ++ S.definedBefore }

theorem StepRelation.join_holds {R S : StepRelation} {ρ ρ' : Env} {h h' : Heap}
    (hR : R.Holds ε ρ h ρ' h') (hS : S.Holds ε ρ h ρ' h') : (R.join S).Holds ε ρ h ρ' h' := by
  refine ⟨fun F hF hd => ?_, fun hall t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.mp hF with hF | hF
    · exact hR.1 F hF hd
    · exact hS.1 F hF hd
  · rcases List.mem_append.mp ht with ht | ht
    · exact hR.2.1 (fun F hF => hall F (List.mem_append_left _ hF)) t ht
    · exact hS.2.1 (fun F hF => hall F (List.mem_append_right _ hF)) t ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact hR.2.2 t ht
    · exact hS.2.2 t ht

/-- **The relation a step's growth states**: for each term the facts before
name that the step grows (`grown t = some t'`, `t'` the term read after the
step), `before(t) ≤ after(t')`, with `t'` defined after the step. -/
def growth (grown : Term → Option Term) (before : List (Linear.Fact Term)) : StepRelation :=
  let ts := (beforeTerms before).eraseDups.filterMap fun t => (grown t).map (t, ·)
  { facts := ts.map fun (t, t') => .le [(.before t, 1), (.after t', -1)] 0,
    defined := ts.map (·.2) }

/-- **The growth relation holds of a step** (proved) where each grown term
denotes after the step at least what it denoted before. -/
theorem growth_holds {grown : Term → Option Term} {before : List (Linear.Fact Term)} {ρ ρ' : Env} {h h' : Heap}
    (hg : ∀ t t' n, grown t = some t' → termValue ε ρ h t = some n →
      ∃ n', termValue ε ρ' h' t' = some n' ∧ n ≤ n') :
    (growth grown before).Holds ε ρ h ρ' h' := by
  -- Each pair is a term before and its grown image.
  have hpair : ∀ p ∈ (beforeTerms before).eraseDups.filterMap (fun t => (grown t).map (t, ·)),
      grown p.1 = some p.2 := by
    intro p hp
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
    obtain ⟨t', h1, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact h1
  refine ⟨fun F hF hd => ?_, fun hall u hu => ?_, fun _ hu => by simp [growth] at hu⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hd p.1 (by simp [Linear.Fact.vars]))
    obtain ⟨n', hn', hle⟩ := hg _ _ _ (hpair p hp) hn
    simp only [Linear.Fact.Holds, Linear.Form.eval, StepVar.value, termValuation, hn, hn',
      Option.getD_some]
    omega
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    have hd := hall _ (List.mem_map.mpr ⟨p, hp, rfl⟩) p.1 (by simp [Linear.Fact.vars])
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨n', hn', -⟩ := hg _ _ _ (hpair p hp) hn
    simp [hn']

/-- What a step variable denotes, where it denotes an integer. -/
def StepVar.val (ε : EntryState) (ρ : Env) (h : Heap) (ρ' : Env) (h' : Heap) : StepVar → Option Int
  | .before t => termValue ε ρ h t
  | .after t => termValue ε ρ' h' t

theorem StepVar.value_eq {ρ ρ' : Env} {h h' : Heap} (x : StepVar) :
    StepVar.value ε ρ h ρ' h' x = (StepVar.val ε ρ h ρ' h' x).getD 0 := by
  cases x <;> rfl

/-- A relation with one more fact, its after-terms stated defined. -/
def StepRelation.with (R : StepRelation) (G : Linear.Fact StepVar) : StepRelation :=
  { facts := R.facts ++ [G], defined := R.defined ++ G.vars.filterMap (fun
      | .after u => some u
      | .before _ => none),
    definedBefore := R.definedBefore ++ G.vars.filterMap fun
      | .before u => some u
      | .after _ => none }


end Verification.HeapKnowledge
