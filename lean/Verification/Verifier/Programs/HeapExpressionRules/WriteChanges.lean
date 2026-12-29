module

public import Verification.Verifier.Programs.HeapExpressionRules.Defs

@[expose] public section

namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-! ### What a write may change (ARITHMETIC.md, "Linear facts")

A write's location held, before it, a member of the field's type, so it
holds no value of a class the type excludes: a location holding such a value
is another location, and keeps its contents (`Changes`). -/

/-- Whether a clause admits an object, a number, an array spine, by its
members' shape (`semWithArgs_shape`); `top` admits each, `source` each but a
spine. -/
def clauseObj (c : PositiveNormalization.Clause α) : Bool := ![0, 1, 4, 5, 6, 8, 9, 10, 12].contains (shape c)
def clauseNum (c : PositiveNormalization.Clause α) : Bool := [5, 7].contains (shape c)
def clauseArr : PositiveNormalization.Clause α → Bool
  | .top => true
  | c => shape c == 8

/-- The change a write of a member of a clause may make, by what the
location held. -/
def clauseChanges (c : PositiveNormalization.Clause α) : Changes :=
  ⟨clauseObj c, clauseNum c, if clauseArr c then .any else .keep⟩

theorem valueShape_objAt (fs : List (PropKey × Nat)) (cd : CallCode) (o : Nat) :
    valueShape (.objAt fs cd o) ∈ [2, 3, 7, 11, 13] := by
  simp only [valueShape]
  split <;> simp_all

/-- A member of a clause is altered by the clause's change. -/
theorem clauseChanges_alters {Ξ : Fam} {X : α → Fam} {P : α → ArgFam} {C} {c : PositiveNormalization.Clause α} {n W v}
    (h : semWithArgsWith Ξ X P C c n W v) : (clauseChanges c).alters v = true := by
  by_cases ht : c = .top
  · subst ht; cases v <;> simp [clauseChanges, clauseObj, clauseNum, clauseArr, shape, Changes.alters]
  by_cases hs : c = .source
  · subst hs
    have hsv : isSourceVal v = true := h.1
    cases v <;> simp_all [clauseChanges, clauseObj, clauseNum, clauseArr, shape, Changes.alters, isSourceVal]
  have hsh := semWithArgs_shape ht hs h
  cases v
  case objAt fs cd o =>
    have hm := valueShape_objAt fs cd o
    rw [hsh] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [clauseChanges, Changes.alters, clauseObj]
    rcases hm with hm | hm | hm | hm | hm <;> simp [hm]
  case num b =>
    simp only [valueShape] at hsh
    simp [clauseChanges, Changes.alters, clauseNum, ← hsh]
  case arr ls =>
    simp only [valueShape] at hsh
    cases c <;> simp_all [clauseChanges, Changes.alters, clauseArr, shape]
  case viewSpine f b cs =>
    simp only [valueShape] at hsh
    cases c <;> simp_all [shape]
  all_goals simp [Changes.alters]

/-- The change a write of a member of a type may make. -/
def typeChanges [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Changes :=
  if G.plainTy A then ((expand G A).map clauseChanges).foldr Changes.join ⟨false, false, .keep⟩ else Changes.top

theorem foldr_join_alters {cs : List Changes} {c : Changes} {v : Val} (hc : c ∈ cs) (h : c.alters v = true) :
    (cs.foldr Changes.join ⟨false, false, .keep⟩).alters v = true := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · exact Changes.join_alters_left h
    · exact Changes.join_alters_right (ih hm)

theorem typeChanges_alters [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W v} (hv : meaning G A n W v) :
    (typeChanges G A).alters v = true := by
  unfold typeChanges
  split
  · rename_i hp
    obtain ⟨c, hc, hcv⟩ := (expand_sem G A hp n W v).mp hv
    exact foldr_join_alters (List.mem_map_of_mem hc) (clauseChanges_alters hcv.1)
  · exact Changes.top_alters v

/-- The change a write of the field `fld` of an object of a type with the
clauses `cs` may make: what each type they state for it may (`fieldTys`). -/
def fieldChanges [DecidableEq ι] (G : NormalGraph ι) (cs : List (PositiveNormalization.Clause (Ty ι))) (fld : PropKey) : Changes :=
  if fieldOperand cs fld then ((fieldTys cs fld).map (typeChanges G)).foldr Changes.join ⟨false, false, .keep⟩
  else Changes.top

/-- **A written field's location held a value the write's change alters**:
where its object meets `Ref`, its location's contract is a field type's. -/
theorem fieldChanges_alters [DecidableEq ι] {G : NormalGraph ι} {Ref : Ty ι} {fld : PropKey} {n W h v}
    {flds : List (PropKey × Nat)} {cd : CallCode} {o l : Nat} {u : Val}
    (hv : meaning G Ref (n + 1) W v) (hh : HeapOk (n + 1) W h) (ho : v = .objAt flds cd o)
    (hl : flds.lookup fld = some l) (hu : h[l]? = some u) :
    (fieldChanges G (expand G Ref) fld).alters u = true := by
  unfold fieldChanges
  split
  · rename_i hr
    obtain ⟨El, flds', cd', o', l', c, hv', hl', hW, himp, hEl⟩ := fieldOperand_typed hr hv
    rw [ho] at hv'; cases hv'
    rw [hl] at hl'; cases hl'
    obtain ⟨u', hu', hm⟩ := hh.1.2 l c hW
    rw [hu] at hu'; cases hu'
    exact foldr_join_alters (List.mem_map_of_mem hEl) (typeChanges_alters (himp 0 (by omega) _ u (hm 0 (by omega))))
  · exact Changes.top_alters u

/-- A write of one location meets a change altering what it held, where the
change keeps no spine's length alone and grows none. -/
theorem set_changes {c : Changes} {h : Heap} {l : Nat} {u b : Val} (hu : h[l]? = some u) (ha : c.alters u = true)
    (hs : c.spine ≠ .length ∧ c.spine ≠ .grow) : c.Holds h (h.set l b) := by
  refine ⟨fun l' v hv hna => ?_, fun hl => absurd hl hs.1, fun hl => absurd hl hs.2⟩
  have hne : l ≠ l' := by
    rintro rfl; rw [hu] at hv; cases hv; rw [ha] at hna; cases hna
  rw [List.getElem?_set_ne hne]; exact hv

theorem foldr_join_spine (cs : List Changes) :
    (cs.foldr Changes.join ⟨false, false, .keep⟩).spine ≠ .length ∧
      (cs.foldr Changes.join ⟨false, false, .keep⟩).spine ≠ .grow := by
  cases cs with
  | nil => simp
  | cons d ds => simp only [List.foldr_cons, Changes.join]; split <;> simp

theorem fieldChanges_spine [DecidableEq ι] (G : NormalGraph ι) (cs : List (PositiveNormalization.Clause (Ty ι)))
    (fld : PropKey) : (fieldChanges G cs fld).spine ≠ .length ∧ (fieldChanges G cs fld).spine ≠ .grow := by
  unfold fieldChanges
  split
  · exact foldr_join_spine _
  · simp [Changes.top]

/-- Every clause of `A` states `fld` a stable key. -/
def stableField (G : NormalGraph ι) (A : Ty ι) (fld : PropKey) : Bool :=
  G.plainTy A && !(expand G A).isEmpty && (expand G A).all fun c => c.stableKeys.contains fld

theorem stableField_at {G : NormalGraph ι} {A : Ty ι} {fld : PropKey} {n W v}
    (hs : stableField G A fld = true) (hv : meaning G A n W v) :
    ∃ (flds : List (PropKey × Nat)) (oid : Nat),
      v = .objAt flds .absent oid ∧ StableAt W flds fld := by
  simp only [stableField, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hplain, -⟩, hall⟩ := hs
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A hplain n W v).mp hv
  exact semWithArgs_stable hsem (List.contains_iff_mem.mp (hall c hc))

/-- Whether some clause of `A` states `fld` stable and every other is `null`
or `undefined`, which owns no field: a value of `A` that is an object owns
`fld` stably. -/
def stableFieldPresent (G : NormalGraph ι) (A : Ty ι) (fld : PropKey) : Bool :=
  G.plainTy A && (expand G A).any (fun c => c.stableKeys.contains fld) &&
    (expand G A).all fun c => c.stableKeys.contains fld || c matches .nul || c matches .undef

theorem stableFieldPresent_at {G : NormalGraph ι} {A : Ty ι} {fld : PropKey} {n W v}
    (hs : stableFieldPresent G A fld = true) (hv : meaning G A n W v) :
    v = .nul ∨ v = .undef ∨ ∃ (flds : List (PropKey × Nat)) (oid : Nat),
      v = .objAt flds .absent oid ∧ StableAt W flds fld := by
  simp only [stableFieldPresent, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hplain, -⟩, hall⟩ := hs
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A hplain n W v).mp hv
  have hk := hall c hc
  cases c <;> simp only [Bool.or_eq_true, Bool.or_false] at hk
  all_goals first
    | exact .inl hsem
    | exact .inr (.inl hsem)
    | exact .inr (.inr (semWithArgs_stable hsem (List.contains_iff_mem.mp hk)))
    | simp [Clause.stableKeys] at hk

/-- The slots and fields of a context whose field's location a step keeps:
some clause of the slot's type states the field stable, and each other
clause states it stable or is `null` or `undefined` (`stableFieldPresent`). -/
def stableFirst (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Nat) (g : String) : Bool :=
  match Γ[s]? with
  | some A => stableFieldPresent G A (.str g)
  | none => false

/-- Concrete per-slot lazy expansion table for `stableFirst`: bind `let tbl :=
stableFirstTable G Γ` once and pass `stableFirstOf tbl` so Lean's arity
flattening cannot rebuild the array on every `(s, g)` query. -/
def stableFirstTable (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Array (Thunk (Bool × List (PositiveNormalization.Clause (Ty ι)))) :=
  Γ.toArray.map fun A => Thunk.mk fun _ =>
    if G.plainTy A then (true, expand G A) else (false, [])

def stableFirstOf (tbl : Array (Thunk (Bool × List (PositiveNormalization.Clause (Ty ι)))))
    (s : Nat) (g : String) : Bool :=
  match tbl[s]? with
  | some th =>
    let (plain, cs) := th.get
    let fld := PropKey.str g
    plain && cs.any (fun c => c.stableKeys.contains fld) &&
      cs.all (fun c => c.stableKeys.contains fld || c matches .nul || c matches .undef)
  | none => false

theorem stableFirstOf_table_eq (G : NormalGraph ι) (Γ : List (Ty ι)) :
    stableFirstOf (stableFirstTable G Γ) = stableFirst G Γ := by
  funext s g
  simp only [stableFirst, stableFirstOf, stableFirstTable, Array.getElem?_map, List.getElem?_toArray]
  cases h : Γ[s]? with
  | none => rfl
  | some A =>
    simp only [Option.map_some, Thunk.get, stableFieldPresent]
    by_cases hp : G.plainTy A <;> simp [hp] <;> rfl

/-- **The keys a step keeps** (the note, (T4) "Immutable locations"): of a
slot's object, those some clause of the slot's type states stable, every
other clause being `null` or `undefined` (`stableFieldPresent`). The first
fields `stableFirst` names are its string keys. -/
def stableContext (G : NormalGraph ι) (Γ : List (Ty ι)) : Footprints.ReadContext where
  stable x k := match Γ[x]? with
    | some A => stableFieldPresent G A k
    | none => false

/-- **An admissible transition keeps the stable keys** (the note, (T4)): a
present stable key's location holds its contract's one value in both
states. -/
theorem stableContext_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} (he : EnvOk G Γ ρ s.n s.W) (ha : TolerantFrames.Admissible s s') :
    (stableContext G Γ).Holds ρ s.h s'.h := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k fs cd o l v hst hx hl hv
    simp only [stableContext] at hst
    split at hst
    · rename_i A hA
      obtain hx' | hx' | ⟨flds, oid, hx', hS⟩ := stableFieldPresent_at hst (he.2 x A hA)
      · rw [hx] at hx'; cases hx'
      · rw [hx] at hx'; cases hx'
      rw [hx] at hx'
      cases hx'
      obtain ⟨c, value, hw, hc⟩ := hS.present hl
      rw [s.stable_value hw hc] at hv
      rw [← Option.some.inj hv]
      exact ha.stable_value hw hc
    · cases hst
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ h; cases h

/-- Whether a clause admits no typed-array view without an array spine: every
member `w` with `elementsOf w = some st` holds `spineOf w = some st`. -/
def clauseArrayOrNonObj {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ => true
  | c => clauseField c arraySpineKey

theorem clauseArrayOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {C} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w st} (hc : clauseArrayOrNonObj c = true)
    (hsem : PositiveNormalization.semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W w)
    (he : HeapKnowledge.elementsOf w = some st) : Footprints.spineOf w = some st := by
  cases c with
  | nul => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | undef => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bool => rcases hsem with rfl | rfl <;> simp [HeapKnowledge.elementsOf] at he
  | boolLit b => rw [hsem] at he; cases b <;> simp [HeapKnowledge.elementsOf] at he
  | num => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | numLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | str => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bigint => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | bigintLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | symbol => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | symbolLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | numIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | int => obtain ⟨_, rfl, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | list _ _ =>
    obtain ⟨⟨_, rfl, -⟩, -⟩ := hsem
    simp [HeapKnowledge.elementsOf] at he
  | pack _ _ => exact hsem.elim
  | _ =>
    simp only [clauseArrayOrNonObj] at hc
    obtain ⟨_, flds, code, oid, l, _, hw, hfd, -⟩ :=
      clauseField_typed (cs := [_]) (List.mem_singleton_self _) hc hsem
    subst hw
    simp only [HeapKnowledge.elementsOf] at he
    rw [hfd] at he
    cases he
    simp [Footprints.spineOf, Footprints.fieldsOf, hfd]

/-- Whether a type's every member with `elementsOf w = some st` holds an array
spine (`spineOf w = some st`). -/
@[nospecialize] def tyArrayOrNonObj [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseArrayOrNonObj

theorem tyArrayOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W w st}
    (ht : tyArrayOrNonObj G A = true) (hm : meaning G A n W w)
    (he : HeapKnowledge.elementsOf w = some st) : Footprints.spineOf w = some st := by
  simp only [tyArrayOrNonObj, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A ht.1 n W w).mp hm
  exact clauseArrayOrNonObj_sound (ht.2 c hc) hsem he

/-- Whether a clause admits no array spine: every well-formed member `w` with
`elementsOf w = some st` holds a typed-array view spine (`roleAt W st = some (.spine (.view ..))`). -/
def clauseViewOrNonObj {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ | .view _ _ => true
  | _ => false

theorem clauseViewOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {C} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w st} (hc : clauseViewOrNonObj c = true)
    (hsem : PositiveNormalization.semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W w)
    (hr : RefsOk W w) (he : HeapKnowledge.elementsOf w = some st) :
    ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  cases c with
  | nul => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | undef => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bool => rcases hsem with rfl | rfl <;> simp [HeapKnowledge.elementsOf] at he
  | boolLit b => rw [hsem] at he; cases b <;> simp [HeapKnowledge.elementsOf] at he
  | num => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | numLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | str => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bigint => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | bigintLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | symbol => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | symbolLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | numIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | int => obtain ⟨_, rfl, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | list _ _ => obtain ⟨⟨_, rfl, -⟩, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | pack _ _ => exact hsem.elim
  | view f ms =>
    obtain ⟨⟨fs, oid, s, m, rfl⟩, _⟩ := hsem
    have hv : RefOk W (.view s f m (fs.lookup arraySpineKey).isNone) :=
      hr (.view s f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
    have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hv.1
    simp only [HeapKnowledge.elementsOf, hnone, Option.some.injEq] at he
    subst he
    obtain ⟨buf, o, ho⟩ := hv.2
    exact ⟨f, m, buf, o, ho⟩
  | _ => simp [clauseViewOrNonObj] at hc

/-- Whether a type's every well-formed member with `elementsOf w = some st` holds
a typed-array view spine. -/
@[nospecialize] def tyViewOrNonObj [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseViewOrNonObj

theorem tyViewOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W w st}
    (ht : tyViewOrNonObj G A = true) (hm : meaning G A n W w)
    (hr : RefsOk W w) (he : HeapKnowledge.elementsOf w = some st) :
    ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  simp only [tyViewOrNonObj, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A ht.1 n W w).mp hm
  exact clauseViewOrNonObj_sound (ht.2 c hc) hsem hr he


end Verification.HeapExpressionRules
