module

public import Verification.Verifier.Programs.EffectSpecCheck.Preservation

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

/-! ## Semantic invariant and per-node checker -/

/-- The semantic invariant maintained at `(l, ρ, h)` relative to `(W₀, entry, initial)`:
the accumulated effect satisfies `spec.Holds (WorldPreds.ofWorld W₀) entry initial h`,
the heap only grows, and every fact in `tbl.at l` holds. -/
structure SpecAt (spec : CallEffects.EffectSpec) {n₀ : Nat} (W₀ : WorldT n₀) (tbl : Table)
    (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop where
  holds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h
  len : initial.length ≤ h.length
  links : ∀ p ∈ (tbl.at l).links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)
  freshSpines : ∀ j ∈ (tbl.at l).freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c
  freshArr : ∀ j ∈ (tbl.at l).freshArr, FreshRegionAt initial.length h (ρ j)
  freshArrNull : ∀ j ∈ (tbl.at l).freshArrNull, FreshArrOrInert initial.length h (ρ j)
  freshObj : ∀ j ∈ (tbl.at l).freshObj, FreshObjOrInert initial.length (ρ j)
  freshObjExact : ∀ j ∈ (tbl.at l).freshObjExact, FreshObjectAt initial.length (ρ j)
  freshArrFields : ∀ j ∈ (tbl.at l).freshArrFields, FreshArrFieldsAt initial.length h (ρ j)
  freshObjArr : ∀ j ∈ (tbl.at l).freshObjArr, FreshObjArrAt initial.length h (ρ j)
  freshView : ∀ p ∈ (tbl.at l).freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u →
    FreshViewOrInert initial.length h u
  freshViewCells : ∀ p ∈ (tbl.at l).freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u →
    FreshCells initial.length h u
  orFresh : ∀ p ∈ (tbl.at l).orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)
  orFreshCell : ∀ p ∈ (tbl.at l).orFreshCell,
    FreshObjectAt initial.length (ρ p.1) ∧
    ∃ loc v, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
      h[loc]? = some v ∧ OrFreshPath initial h (entry p.2.1) p.2.2 v
  modOwned : ∀ j ∈ (tbl.at l).modOwned, ConfinedOrFresh initial.length W₀ (ρ j)
  modOwnedArr : ∀ j ∈ (tbl.at l).modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)
  modOwnedView : ∀ j ∈ (tbl.at l).modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j)
  modNested : ∀ j ∈ (tbl.at l).modNested, ConfinedNested initial.length W₀ (ρ j)
  modLazy : ∀ j ∈ (tbl.at l).modLazy,
    ConfinedOrFresh initial.length W₀ (ρ j) ∧
    ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
      ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
        ConfinedOrFreshBuffer initial.length W₀ h u
  modClosure : ∀ j ∈ (tbl.at l).modClosure, ConfinedClosure initial.length W₀ (ρ j)
  modGetFn : ∀ p ∈ (tbl.at l).modGetFn, ConfinedGetPair initial.length W₀ (ρ p.1) (ρ p.2)
  purePrefix : (tbl.at l).purePrefix = true → ∀ loc < initial.length, ∀ role,
    roleAt W₀ loc = some role → (role.kind = .field ∨ role.kind = .cell) → h[loc]? = initial[loc]?
  spinesExtendPrefix : (tbl.at l).spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true
  linkOrInert : ∀ p ∈ (tbl.at l).linkOrInert, ρ p.1 = entry p.2 ∨ (fieldsOf (ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (ρ p.1) = none)
  freshFields : ∀ p ∈ (tbl.at l).freshFields, FieldFresh initial.length h (ρ p.1) p.2

/-- World-monotone `owner = none` (`isConfined W = false`) companion to `SpecAt`
on fresh arrays, fresh objects, fresh array fields, and fresh buffer spines. -/
structure PlainFreshAt {n : Nat} (W : WorldT n) (tbl : Table) (l : Nat) (ρ : Env) (h : Heap) : Prop where
  freshArr : ∀ j ∈ (tbl.at l).freshArr, ∀ sp, Footprints.spineOf (ρ j) = some sp → isConfined W sp = false
  freshArrNull : ∀ j ∈ (tbl.at l).freshArrNull, ∀ sp, Footprints.spineOf (ρ j) = some sp → isConfined W sp = false
  freshObjExact : ∀ j ∈ (tbl.at l).freshObjExact, ∀ loc ∈ Footprints.ownOf (ρ j), isConfined W loc = false
  freshArrFields : ∀ j ∈ (tbl.at l).freshArrFields, ∀ kf loc, (kf, loc) ∈ fieldsOf (ρ j) →
    ∀ u, h[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined W sp = false
  freshViewCells : ∀ p ∈ (tbl.at l).freshViewCells, ∀ u,
    HeapKnowledge.readPath h (ρ p.1) p.2 = some u →
    ∀ sp, HeapKnowledge.elementsOf u = some sp → isConfined W sp = false

/-- Post-step `owner = none` invariant on `post : SpecNode` at `push v ρ`. -/
structure PlainFreshPost {n : Nat} (W : WorldT n) (ρ : Env) (v : Val) (h' : Heap) (post : SpecNode) : Prop where
  freshArr : ∀ j ∈ post.freshArr, ∀ sp, Footprints.spineOf (push v ρ j) = some sp → isConfined W sp = false
  freshArrNull : ∀ j ∈ post.freshArrNull, ∀ sp, Footprints.spineOf (push v ρ j) = some sp → isConfined W sp = false
  freshObjExact : ∀ j ∈ post.freshObjExact, ∀ loc ∈ Footprints.ownOf (push v ρ j), isConfined W loc = false
  freshArrFields : ∀ j ∈ post.freshArrFields, ∀ kf loc, (kf, loc) ∈ fieldsOf (push v ρ j) →
    ∀ u, h'[loc]? = some u → ∀ sp, Footprints.spineOf u = some sp → isConfined W sp = false
  freshViewCells : ∀ p ∈ post.freshViewCells, ∀ u,
    HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
    ∀ sp, HeapKnowledge.elementsOf u = some sp → isConfined W sp = false

private theorem readPath_refsOk {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    ∀ {q : List String} {v u : Val}, RefsOk W v → HeapKnowledge.readPath h v q = some u → RefsOk W u
  | [], _, _, hv, hr => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | f :: fs, v, u, hv, hr => by
    cases v with
    | objAt flds c oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : flds.lookup (.str f) with
      | none => rw [hlk] at hr; cases hr
      | some loc =>
        rw [hlk] at hr; dsimp only at hr
        cases hg : h[loc]? with
        | none => rw [hg] at hr; cases hr
        | some w =>
          rw [hg] at hr; dsimp only at hr
          exact readPath_refsOk hok (hok.refs_at hg) hr
    | _ => simp only [HeapKnowledge.readPath] at hr; cases hr

private theorem slotRole_lt {n : Nat} {W : WorldT n} {k : PropKey} {loc : Nat}
    (hs : SlotRole k (roleAt W loc)) : loc < (entries W).length := by
  cases hr : roleAt W loc with
  | none => rw [hr] at hs; exact False.elim hs
  | some r => exact roleAt_lt hr

private theorem objAt_field_lt {n : Nat} {W : WorldT n} {fs : List (PropKey × Nat)} {c : CallCode} {oid : Nat}
    (hu : RefsOk W (.objAt fs c oid)) {k : PropKey} {loc : Nat} (hmem : (k, loc) ∈ fs) :
    loc < (entries W).length := by
  have hslot : Ref.slot k loc ∈ refs (.objAt fs c oid) := by
    have hobj : Ref.slot k loc ∈ objRefs fs oid :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(k, loc), hmem, rfl⟩)
    cases c <;> simp only [refs, List.mem_append]
    · exact hobj
    · exact .inl hobj
    · exact .inl hobj
    · exact .inl hobj
  exact slotRole_lt (hu (.slot k loc) hslot)

theorem PlainFreshAt.mono {n₁ n₂ : Nat} (hle : n₂ ≤ n₁) {W₁ : WorldT n₁} {W₂ : WorldT n₂}
    (hx : WExt (trunc n₂ hle W₁) W₂) {tbl : Table} {l : Nat} {ρ : Env} {h : Heap}
    (hok : HeapOk n₁ W₁ h) (hρ : RootsOk W₁ ρ)
    (hp : PlainFreshAt W₁ tbl l ρ h) : PlainFreshAt W₂ tbl l ρ h := by
  have hlt_own : ∀ {u : Val}, RefsOk W₁ u → ∀ loc, loc ∈ Footprints.ownOf u → loc < (entries W₁).length := by
    intro u hu loc hmem
    cases u with
    | objAt fs c oid =>
      simp only [Footprints.ownOf, fieldsOf, List.mem_map] at hmem
      obtain ⟨⟨k, loc'⟩, hmem', rfl⟩ := hmem
      exact objAt_field_lt hu hmem'
    | _ => simp [Footprints.ownOf, fieldsOf] at hmem
  have hlt_sp : ∀ {u : Val}, RefsOk W₁ u → ∀ sp, Footprints.spineOf u = some sp → sp < (entries W₁).length := by
    intro u hu sp hsp
    cases u with
    | objAt fs c oid =>
      simp only [Footprints.spineOf, fieldsOf] at hsp
      exact objAt_field_lt hu (HeapKnowledge.lookup_mem' hsp)
    | _ => simp [Footprints.spineOf, fieldsOf] at hsp
  have hlt_el : ∀ {u : Val}, RefsOk W₁ u → ∀ sp, HeapKnowledge.elementsOf u = some sp → sp < (entries W₁).length := by
    intro u hu sp hel
    cases u with
    | objAt fs c oid =>
      simp only [HeapKnowledge.elementsOf] at hel
      cases hlk : fs.lookup arraySpineKey with
      | some sp' =>
        rw [hlk] at hel; simp only [Option.some.injEq] at hel; subst hel
        exact objAt_field_lt hu (HeapKnowledge.lookup_mem' hlk)
      | none =>
        rw [hlk] at hel
        cases c with
        | view s f m =>
          simp only [Option.some.injEq] at hel; subst hel
          have hmem : Ref.view s f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s f m) oid) := by
            simp [refs]
          obtain ⟨_, _, _, hr⟩ := hu _ hmem
          exact roleAt_lt hr
        | _ => cases hel
    | _ => simp [HeapKnowledge.elementsOf] at hel
  exact ⟨fun j hj sp hsp => isConfined_false_of_wext hle hx (hlt_sp (hρ j) sp hsp) (hp.freshArr j hj sp hsp),
    fun j hj sp hsp => isConfined_false_of_wext hle hx (hlt_sp (hρ j) sp hsp) (hp.freshArrNull j hj sp hsp),
    fun j hj loc hloc => isConfined_false_of_wext hle hx (hlt_own (hρ j) loc hloc) (hp.freshObjExact j hj loc hloc),
    fun j hj kf loc hmem u hu sp hsp =>
      isConfined_false_of_wext hle hx (hlt_sp (hok.refs_at hu) sp hsp)
        (hp.freshArrFields j hj kf loc hmem u hu sp hsp),
    fun p hp' u hu sp hel =>
      isConfined_false_of_wext hle hx (hlt_el (readPath_refsOk hok (hρ p.1) hu) sp hel)
        (hp.freshViewCells p hp' u hu sp hel)⟩

/-- Check that `tbl.at start` holds on function entry given confinement seed `ce`:
every link is an identity link `(j, j, [])`, all fresh / orFresh / inert lists are empty,
and every confined slot list is contained in `ce`. -/
def checkStartEntry (tbl : Table) (start : Nat) (ce : ConfinedEntry := {}) : Bool :=
  let st := tbl.at start
  st.links.all (fun p => p.1 == p.2.1 && p.2.2.isEmpty) &&
  st.freshSpines.isEmpty &&
  st.freshArr.isEmpty &&
  st.freshArrNull.isEmpty &&
  st.freshObj.isEmpty &&
  st.freshObjExact.isEmpty &&
  st.freshArrFields.isEmpty &&
  st.freshObjArr.isEmpty &&
  st.freshView.isEmpty &&
  st.freshViewCells.isEmpty &&
  st.orFresh.isEmpty &&
  st.orFreshCell.isEmpty &&
  st.modOwned.all ce.modOwned.contains &&
  st.modOwnedArr.all ce.modOwnedArr.contains &&
  st.modOwnedView.all ce.modOwnedArr.contains &&
  st.modNested.all ce.modNested.contains &&
  st.modLazy.all ce.modLazy.contains &&
  st.modClosure.all ce.modClosure.contains &&
  st.modGetFn.isEmpty &&
  st.linkOrInert.isEmpty &&
  st.freshFields.isEmpty &&
  st.freshClosures.isEmpty &&
  !st.throwOnly

theorem PlainFreshAt.start {n : Nat} {W : WorldT n} {tbl : Table} {start : Nat} {ce : ConfinedEntry}
    {entry : Env} {initial : Heap} (hstart : checkStartEntry tbl start ce = true) :
    PlainFreshAt W tbl start entry initial := by
  simp only [checkStartEntry, Bool.and_eq_true, List.isEmpty_iff] at hstart
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hfa⟩, hfan⟩, _⟩, hfoe⟩, hfaf⟩, _⟩, _⟩, hfvc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hstart
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ hj; rw [hfa] at hj; cases hj
  · intro _ hj; rw [hfan] at hj; cases hj
  · intro _ hj; rw [hfoe] at hj; cases hj
  · intro _ hj; rw [hfaf] at hj; cases hj
  · intro _ hj; rw [hfvc] at hj; cases hj

theorem specAt_start {spec : CallEffects.EffectSpec} {n₀ : Nat} {W₀ : WorldT n₀}
    {tbl : Table} {start : Nat} {ce : ConfinedEntry}
    {entry : Env} {initial : Heap}
    (hstart : checkStartEntry tbl start ce = true)
    (hce : ce.HoldsAlways initial W₀ entry) :
    SpecAt spec W₀ tbl entry initial start entry initial := by
  have hce0 := hce.1
  simp only [checkStartEntry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.isEmpty_iff, List.contains_iff_mem] at hstart
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlinks, hfs⟩, hfa⟩, hfan⟩, hfo⟩, hfoe⟩, hfaf⟩, hfoa⟩, hfv⟩, hfvc⟩, hof⟩, hofc⟩, hmo⟩, hma⟩, hmv⟩, hmn⟩, hml⟩, hmc⟩, hmg⟩, hli⟩, hff⟩, _⟩, _⟩ := hstart
  refine ⟨EffectSpec.holds_refl spec (WorldPreds.ofWorld W₀) entry initial, Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ _ _ _ _ _ => rfl), (fun _ _ _ h => h), ?_, ?_⟩
  · intro ⟨j, x, q⟩ hm
    have h1 := hlinks (j, x, q) hm
    simp only at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · intro j hm; rw [hfs] at hm; cases hm
  · intro j hm; rw [hfa] at hm; cases hm
  · intro j hm; rw [hfan] at hm; cases hm
  · intro j hm; rw [hfo] at hm; cases hm
  · intro j hm; rw [hfoe] at hm; cases hm
  · intro j hm; rw [hfaf] at hm; cases hm
  · intro j hm; rw [hfoa] at hm; cases hm
  · intro p hm; rw [hfv] at hm; cases hm
  · intro p hm; rw [hfvc] at hm; cases hm
  · intro p hm; rw [hof] at hm; cases hm
  · intro p hm; rw [hofc] at hm; cases hm
  · intro j hm; exact hce0.1 j (hmo j hm)
  · intro j hm; exact (hce0.2.1 j (hma j hm)).1
  · intro j hm; exact (hce0.2.1 j (hmv j hm)).2
  · intro j hm; exact hce0.2.2.1 j (hmn j hm)
  · intro j hm; exact hce0.2.2.2.1 j (hml j hm)
  · intro j hm; exact hce0.2.2.2.2.1 j (hmc j hm)
  · intro p hm; rw [hmg] at hm; cases hm
  · intro p hm; rw [hli] at hm; cases hm
  · intro p hm; rw [hff] at hm; cases hm

/-- Semantic invariant for tracked fresh-capture local closures (`freshClosures`)
at label `l`: `(j, idx, optCapSlots)` guarantees `ρ j` is a closure matching
`fcs[idx]` with runtime captures `caps` where each `some u` equals `ρ u`, each
`none` holds its capture type at every world extending `W₀`, and every mutated
capture is a fresh object (`FreshObjectAt m₀`) or inert. -/
def FreshClosuresAt {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) (tbl : Table)
    {n₀ : Nat} (W₀ : WorldT n₀) (m₀ : Nat) (l : Nat) (ρ : Env) : Prop :=
  ∀ p ∈ (tbl.at l).freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
    ∃ fs oid comp caps,
      ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
      caps.length = ce.captures.length ∧
      p.2.2.length = ce.captures.length ∧
      (∀ c' ∈ caps, isVal c' = true) ∧
      (∀ ci (hci : ci < caps.length),
        match p.2.2[ci]? with
        | some (some u) => caps[ci] = ρ u
        | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
            meaning G (ce.captures.getD ci []) m V caps[ci]
        | none => False) ∧
      (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
        ∀ hci : ci < caps.length,
          FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))

theorem freshClosuresAt_empty {ι : Type} (G : NormalGraph ι) (tbl : Table) {n₀ : Nat} (W₀ : WorldT n₀) (m₀ l : Nat) (ρ : Env) :
    FreshClosuresAt G ([] : List (CodeEntry ι)) tbl W₀ m₀ l ρ :=
  fun _ _ _ h => by cases h

theorem freshClosuresAt_start {ι : Type} {G : NormalGraph ι} {fcs : List (CodeEntry ι)}
    {tbl : Table} {n₀ : Nat} {W₀ : WorldT n₀} {start : Nat} {ce : ConfinedEntry} {m₀ : Nat} {ρ : Env}
    (hstart : checkStartEntry tbl start ce = true) :
    FreshClosuresAt G fcs tbl W₀ m₀ start ρ := by
  simp only [checkStartEntry, Bool.and_eq_true, List.isEmpty_iff] at hstart
  intro p hp
  rw [hstart.1.2] at hp; cases hp

/-- `SpecAt` augmented with `FreshClosuresAt` and `throwOnly` dead-to-return tracking. -/
def SpecAtFull {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι))
    (spec : CallEffects.EffectSpec) (onThrow useThrowOnly : Bool) {n₀ : Nat} (W₀ : WorldT n₀)
    (tbl : Table) (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop :=
  (useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
  (SpecAt spec W₀ tbl entry initial l ρ h ∧ FreshClosuresAt G fcs tbl W₀ initial.length l ρ)

/-! ### Edge transfer -/

def SpecNode.shift (sn : SpecNode) : SpecNode :=
  { links := sn.links.map fun (j, x, q) => (j + 1, x, q)
    freshSpines := sn.freshSpines.map (· + 1)
    freshArr := sn.freshArr.map (· + 1)
    freshArrNull := sn.freshArrNull.map (· + 1)
    freshObj := sn.freshObj.map (· + 1)
    freshObjExact := sn.freshObjExact.map (· + 1)
    freshArrFields := sn.freshArrFields.map (· + 1)
    freshObjArr := sn.freshObjArr.map (· + 1)
    freshView := sn.freshView.map fun (j, q) => (j + 1, q)
    freshViewCells := sn.freshViewCells.map fun (j, q) => (j + 1, q)
    orFresh := sn.orFresh.map fun (j, x, q) => (j + 1, x, q)
    orFreshCell := sn.orFreshCell.map fun (j, x, q) => (j + 1, x, q)
    modOwned := sn.modOwned.map (· + 1)
    modOwnedArr := sn.modOwnedArr.map (· + 1)
    modOwnedView := sn.modOwnedView.map (· + 1)
    modNested := sn.modNested.map (· + 1)
    modLazy := sn.modLazy.map (· + 1)
    modClosure := sn.modClosure.map (· + 1)
    modGetFn := sn.modGetFn.map fun (f, r) => (f + 1, r + 1)
    freshClosures := sn.freshClosures.map fun (j, idx, cs) => (j + 1, idx, cs.map (Option.map (· + 1)))
    purePrefix := sn.purePrefix
    spinesExtendPrefix := sn.spinesExtendPrefix
    linkOrInert := sn.linkOrInert.map fun (j, x) => (j + 1, x)
    freshFields := sn.freshFields.map fun (j, f) => (j + 1, f) }

/-- Whether destination `dst` is entailed by post-step state `post` (indexed in
`push v ρ`, slot `0` = result `v`, slot `j + 1` = pre-step slot `j`) and
post-step inertness predicate `isInert` along an edge with `pushed` and slot
mapping `m`. -/
def edgeOk (spec : CallEffects.EffectSpec) (post : SpecNode) (isInert : Nat → Bool)
    (pushed : Bool) (m : Mapping) (dst : SpecNode) : Bool :=
  let srcSlot := fun j =>
    let k := PointClaims.slot m j
    if pushed then k else k + 1
  dst.links.all (fun p => post.links.contains (srcSlot p.1, p.2)) &&
  dst.freshSpines.all (fun j => post.freshSpines.contains (srcSlot j)) &&
  dst.freshArr.all (fun j => post.freshArr.contains (srcSlot j)) &&
  dst.freshArrNull.all (fun j =>
    post.freshArrNull.contains (srcSlot j) ||
    post.freshArr.contains (srcSlot j) ||
    isInert (srcSlot j)) &&
  dst.freshObj.all (fun j => post.freshObj.contains (srcSlot j) || isInert (srcSlot j)) &&
  dst.freshObjExact.all (fun j => post.freshObjExact.contains (srcSlot j)) &&
  dst.freshArrFields.all (fun j => post.freshArrFields.contains (srcSlot j)) &&
  dst.freshObjArr.all (fun j => post.freshObjArr.contains (srcSlot j)) &&
  dst.freshView.all (fun p =>
    post.freshView.contains (srcSlot p.1, p.2) ||
    (p.2.isEmpty && isInert (srcSlot p.1))) &&
  dst.freshViewCells.all (fun p => post.freshViewCells.contains (srcSlot p.1, p.2)) &&
  dst.orFresh.all (fun p =>
    post.orFresh.contains (srcSlot p.1, p.2) ||
    post.freshArr.contains (srcSlot p.1) ||
    (specSpinesGrow spec && post.links.contains (srcSlot p.1, p.2))) &&
  dst.orFreshCell.all (fun p => post.orFreshCell.contains (srcSlot p.1, p.2)) &&
  dst.modOwned.all (fun j => post.modOwned.contains (srcSlot j)) &&
  dst.modOwnedArr.all (fun j => post.modOwnedArr.contains (srcSlot j)) &&
  dst.modOwnedView.all (fun j => post.modOwnedView.contains (srcSlot j)) &&
  dst.modNested.all (fun j => post.modNested.contains (srcSlot j)) &&
  dst.modLazy.all (fun j => post.modLazy.contains (srcSlot j)) &&
  dst.modClosure.all (fun j => post.modClosure.contains (srcSlot j)) &&
  dst.modGetFn.all (fun p => post.modGetFn.contains (srcSlot p.1, srcSlot p.2)) &&
  dst.freshClosures.all (fun p => post.freshClosures.contains (srcSlot p.1, p.2.1, p.2.2.map (Option.map srcSlot))) &&
  (!dst.purePrefix || post.purePrefix) &&
  (!dst.spinesExtendPrefix || post.spinesExtendPrefix) &&
  dst.linkOrInert.all (fun p =>
    post.linkOrInert.contains (srcSlot p.1, p.2) ||
    post.links.contains (srcSlot p.1, p.2, []) ||
    isInert (srcSlot p.1)) &&
  dst.freshFields.all (fun p =>
    post.freshFields.contains (srcSlot p.1, p.2) ||
    isInert (srcSlot p.1))

theorem safe_steps_val {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t → isVal t' = true →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t' ∧ T m U t'
  | 0, 0, _, _, _, _, _, hlt, _, _, _, _, _ => by omega
  | 0, n + 1, W, _, _, _, _, _, hadm, hok, .refl, hs, hv => by
    obtain ⟨href, hstep⟩ := hs
    rcases hstep with (⟨_, hT⟩ | hth) | ⟨_, _, _, _, _, step', _, _⟩
    · exact ⟨n + 1, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, href, hT⟩
    · exact absurd hv (by simp [hth.not_val])
    · exact absurd step' (value_no_step hv)
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs, hv => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv0)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, hadmU, hokU, htr, hT⟩ := safe_steps_val (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs' hv
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr, hT⟩

theorem safe_steps_world {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t'
  | 0, n, W, _, _, _, _, _, hadm, hok, .refl, hs => ⟨n, Nat.le_refl n, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, hs.refs⟩
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, hadmU, hokU, htr⟩ := safe_steps_world (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs'
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr⟩

theorem specAt_edge {n₀ nU : Nat} {W₀ : WorldT n₀} {U : WorldT nU}
    {spec : CallEffects.EffectSpec} {tbl : Table} {post : SpecNode} {isInert : Nat → Bool}
    {pushed : Bool} {m : Mapping} {t : Nat} {entry ρ : Env} {v : Val} {initial h : Heap}
    (he : edgeOk spec post isInert pushed m (tbl.at t) = true)
    (hwf : spec.wf = true) (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hroots : RootsOk U (push v ρ))
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h) (hlen : initial.length ≤ h.length)
    (hlinks : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1))
    (hfs : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c)
    (hfa : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h (push v ρ j))
    (hfan : ∀ j ∈ post.freshArrNull, FreshArrOrInert initial.length h (push v ρ j))
    (hfo : ∀ j ∈ post.freshObj, FreshObjOrInert initial.length (push v ρ j))
    (hfoe : ∀ j ∈ post.freshObjExact, FreshObjectAt initial.length (push v ρ j))
    (hfaf : ∀ j ∈ post.freshArrFields, FreshArrFieldsAt initial.length h (push v ρ j))
    (hfoa : ∀ j ∈ post.freshObjArr, FreshObjArrAt initial.length h (push v ρ j))
    (hfv : ∀ p ∈ post.freshView, ∀ u, HeapKnowledge.readPath h (push v ρ p.1) p.2 = some u →
      FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ post.freshViewCells, ∀ u, HeapKnowledge.readPath h (push v ρ p.1) p.2 = some u →
      FreshCells initial.length h u)
    (hof : ∀ p ∈ post.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (push v ρ p.1))
    (hofc : ∀ p ∈ post.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u)
    (hmo : ∀ j ∈ post.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j))
    (hma : ∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (push v ρ j))
    (hmv : ∀ j ∈ post.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (push v ρ j))
    (hmn : ∀ j ∈ post.modNested, ConfinedNested initial.length W₀ (push v ρ j))
    (hml : ∀ j ∈ post.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u)
    (hmc : ∀ j ∈ post.modClosure, ConfinedClosure initial.length W₀ (push v ρ j))
    (hmg : ∀ p ∈ post.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2))
    (hin : ∀ j, isInert j = true → fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none)
    (hpp : post.purePrefix = true → ∀ loc < initial.length, ∀ role,
      roleAt W₀ loc = some role → (role.kind = .field ∨ role.kind = .cell) → h[loc]? = initial[loc]?)
    (hsep : post.spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true)
    (hli : ∀ p ∈ post.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none))
    (hff : ∀ p ∈ post.freshFields, FieldFresh initial.length h (push v ρ p.1) p.2) :
    SpecAt spec W₀ tbl entry initial t (mapEnv m (if pushed then push v ρ else ρ)) h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hs⟩, ha⟩, han⟩, hfoE⟩, hfoeE⟩, hfafE⟩, hfoaE⟩, hfvE⟩, hfvcE⟩, ho⟩, hc⟩, hmoE⟩, hmaE⟩, hmvE⟩, hmnE⟩, hmlE⟩, hmcE⟩, hmgE⟩, _⟩, hppE⟩, hsepE⟩, hliE⟩, hffE⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hholds, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simpa [mapEnv, hpush] using hlinks _ (hl p hp)
  · intro j hj; simpa [mapEnv, hpush] using hfs _ (hs j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfa _ (ha j hj)
  · intro j hj
    simp only [mapEnv, hpush]
    rcases han j hj with (h1 | h2) | h3
    · exact hfan _ h1
    · exact .inl (hfa _ h2)
    · exact .inr (hin _ h3)
  · intro j hj
    simp only [mapEnv, hpush]
    rcases hfoE j hj with h1 | h2
    · exact hfo _ h1
    · exact .inr (hin _ h2)
  · intro j hj; simpa [mapEnv, hpush] using hfoe _ (hfoeE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfaf _ (hfafE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfoa _ (hfoaE j hj)
  · intro p hp u hu
    rcases hfvE p hp with h1 | ⟨hpnil, h2⟩
    · exact hfv _ h1 u (by simpa [mapEnv, hpush] using hu)
    · have hp_eq : p.2 = [] := List.isEmpty_iff.mp hpnil
      simp only [hp_eq, HeapKnowledge.readPath, Option.some.injEq, mapEnv, hpush] at hu
      subst hu
      exact .inr (hin _ h2)
  · intro p hp u hu; simpa [mapEnv, hpush] using hfvc _ (hfvcE p hp) u (by simpa [mapEnv, hpush] using hu)
  · intro p hp
    simp only [mapEnv, hpush]
    rcases ho p hp with (h1 | h2) | ⟨hsg, h3⟩
    · exact hof _ h1
    · have hfr := hfa _ h2
      exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr.noDescriptorSpine (hroots _))⟩
    · have hrp := hlinks _ h3
      exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds
        (readPath_refsOk_local hok₀ (hρ₀ p.2.1) hrp)⟩
  · intro p hp; simpa [mapEnv, hpush] using hofc _ (hc p hp)
  · intro j hj; simpa [mapEnv, hpush] using hmo _ (hmoE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hma _ (hmaE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmv _ (hmvE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmn _ (hmnE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hml _ (hmlE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmc _ (hmcE j hj)
  · intro p hp; simpa [mapEnv, hpush] using hmg _ (hmgE p hp)
  · intro hdst loc hlt role hrl hk
    rcases hppE with hnf | hp
    · simp [hdst] at hnf
    · exact hpp hp loc hlt role hrl hk
  · intro hdst loc hlt hisp
    rcases hsepE with hnf | hs'
    · simp [hdst] at hnf
    · exact hsep hs' loc hlt hisp
  · intro p hp
    simp only [mapEnv, hpush]
    rcases hliE p hp with (h1 | h2) | h3
    · exact hli _ h1
    · have hrp := hlinks _ h2
      simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
      exact .inl hrp.symm
    · exact .inr (hin _ h3)
  · intro p hp
    simp only [mapEnv, hpush]
    rcases hffE p hp with h1 | h2
    · exact hff _ h1
    · exact fieldFresh_of_fields (hin _ h2).1

/-! ### Step-position slot extraction and rebasing evidence -/

/-- Whether `t` is a literal primitive with no own fields and no descriptor spine. -/
def isInertLit : Tm → Bool
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | _ => false

/-- Whether slot `j` is guaranteed inert (no own fields, no descriptor spine)
directly from `SinglePass`'s typing context `Γ`, entry-state value facts
`extraInert`, or step value-set knowledge `stepK.values`. -/
def isInertSlot {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (stepK : HeapKnowledge.Knowledge) (extraInert : Nat → Bool := fun _ => false) (j : Nat) : Bool :=
  j < Γ.length &&
  ((Γ[j]?.any (LocalConfinement.inertTy G)) ||
   extraInert j ||
   stepK.values.any (fun f => f.slot == j && !f.contents.arr && f.contents.obj.isNone))

/-- Whether post-step slot `k` (in `push v ρ`: `0` = result `v`, `j + 1` = pre-step `j`)
is guaranteed inert from `SinglePass` (`c`, `stepK`, `extraInert`) and `t = node.expression`. -/
def isInertPost {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (t : Tm)
    (extraInert : Nat → Bool := fun _ => false) : Nat → Bool
  | 0 => LocalConfinement.inertTy G c.type || isInertLit t ||
         match t with | .var j => isInertSlot G c.context stepK extraInert j | _ => false
  | j + 1 => isInertSlot G c.context stepK extraInert j

theorem isInertSlot_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (Γ : List (Ty ι)) (stepK : HeapKnowledge.Knowledge) (extraInert : Nat → Bool := fun _ => false) :
    isInertSlot (reassign G η) Γ stepK extraInert = isInertSlot G Γ stepK extraInert := by
  funext j
  unfold isInertSlot
  cases Γ[j]? <;> simp [LocalConfinement.inertTy_reassign]

theorem isInertPost_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge) (t : Tm)
    (extraInert : Nat → Bool := fun _ => false) :
    isInertPost (reassign G η) c stepK t extraInert = isInertPost G c stepK t extraInert := by
  funext k
  cases k with
  | zero => simp only [isInertPost, LocalConfinement.inertTy_reassign, isInertSlot_reassign]
  | succ j => simp only [isInertPost, isInertSlot_reassign]

theorem valueSet_inert_sound {V : ValueSets.ValueSet} {v : Val}
    (harr : V.arr = false) (hobj : V.obj = none) (hmem : V.mem v = true) :
    fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := by
  cases v <;> simp [ValueSets.ValueSet.mem, ValueSets.Obj.mem, harr, hobj] at hmem ⊢ <;> exact ⟨rfl, rfl⟩

theorem isInertSlot_sound {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {Γ : List (Ty ι)} {stepK : HeapKnowledge.Knowledge} {extraInert : Nat → Bool}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hkS : HeapKnowledge.Holds stepK ε ρ h)
    (hextra : ∀ j, j < Γ.length → extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none) :
    ∀ j, isInertSlot G Γ stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none := by
  intro j hj
  simp only [isInertSlot, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hj
  obtain ⟨hlt, (hty | hex) | hvs⟩ := hj
  · rw [List.getElem?_eq_getElem hlt] at hty
    simp only [Option.any_some] at hty
    exact inert_fields_view (LocalConfinement.inertTy_sound hty (he.2 j Γ[j] (List.getElem?_eq_getElem hlt)))
  · exact hextra j hlt hex
  · obtain ⟨f, hfm, hpred⟩ := List.any_eq_true.mp hvs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hpred
    obtain ⟨⟨rfl, harr⟩, hobj⟩ := hpred
    exact valueSet_inert_sound harr hobj (hkS.2.1 f hfm)

theorem isInertPost_sound {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge} {extraInert : Nat → Bool} {t : Tm}
    {ρ : Env} {h h' : Heap} {v : Val} {k : Nat}
    (hin : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hT_v : LocalConfinement.inertTy G c.type = true →
      fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none)
    (hsteps : Steps k h (instantiate 0 ρ t) h' v) :
    ∀ j, isInertPost G c stepK t extraInert j = true →
      fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none := by
  intro j hj
  cases j with
  | succ j₀ => exact hin j₀ hj
  | zero =>
    simp only [isInertPost, Bool.or_eq_true] at hj
    rcases hj with (hty | hlit) | hvar
    · exact hT_v hty
    · cases t <;> simp only [isInertLit, reduceCtorEq] at hlit <;>
        (cases hsteps with
        | refl => exact ⟨rfl, rfl⟩
        | next st _ => exact absurd st (value_no_step rfl))
    · cases t with
      | var j₀ =>
        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
        have hlt : j₀ < c.context.length := by
          simp only [isInertSlot, Bool.and_eq_true, decide_eq_true_eq] at hvar; exact hvar.1
        cases hsteps with
        | refl => exact hin j₀ hvar
        | next st _ => exact absurd st (value_no_step (hval_lt j₀ hlt))
      | _ => cases hvar

/-- Slot holding call position `p` in an `.invoke` or `.construct` term (matching
`CallEffects.callEnv`: `0` = receiver, `i + 1` = `i`-th actual). -/
def callPosSlot : Tm → Nat → Option Nat
  | .invoke _ (.var r) _, 0 => some r
  | .invoke _ _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | .construct _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | _, _ => none

/-- Whether call position `p` is syntactically an inert literal (or an omitted
trailing argument, which `callEnv` binds to `undefined`). -/
def callPosInertLit : Tm → Nat → Bool
  | .invoke _ r _, 0 => isInertLit r
  | .invoke _ _ args, p + 1 => match args[p]? with
    | some a => isInertLit a
    | none => true
  | .construct _ args, p + 1 => match args[p]? with
    | some a => isInertLit a
    | none => true
  | _, _ => false

/-- Build `RebaseEvidence` from `pre : SpecNode` and a position-to-slot map `slotOf`. -/
def mkRebaseEv (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (pre : SpecNode) (slotOf : Nat → Option Nat) : RebaseEvidence :=
  let lnk := fun p => (slotOf p).bind fun s => (pre.links.find? (·.1 == s)).map (·.2)
  let isFresh := fun p => (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s)
  { link := lnk
    agree := fun _ _ => false
    fresh := fun p q => q.isEmpty && isFresh p
    freshCells := fun p q => q.isEmpty && isFresh p
    cellsFrom := fun p q => q.isEmpty && match lnk p with
      | some (x, _) => specSpinesGrowFor spec pub inWidth x
      | none => false
    orFreshPath := fun p => (slotOf p).bind fun s => (pre.orFresh.find? (·.1 == s)).map (·.2)
    allFieldsOk := true
    spinesExtendOnly := pre.spinesExtendPrefix }

theorem mkRebaseEv_ok {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat}
    {tbl : Table} {l : Nat} {slotOf : Nat → Option Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hsat : SpecAt spec W₀ tbl entry initial l ρ h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s) :
    RebaseOk (mkRebaseEv spec pub inWidth (tbl.at l) slotOf) σ entry initial h := by
  have hlink : ∀ p x q, (mkRebaseEv spec pub inWidth (tbl.at l) slotOf).link p = some (x, q) →
      HeapKnowledge.readPath initial (entry x) q = some (σ p) := by
    intro p x q hl
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hl
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.links (s', x', q') (List.mem_of_find?_eq_some hfind)
  refine ⟨hlink, (fun _ _ hf => by cases hf), ?_, ?_, ?_, ?_, intrinsicClasses_ok hok hσ,
    ?_, (fun hsep l hlt hisp => hsat.spinesExtendPrefix hsep l hlt hisp)⟩
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rw [hslot p s hs]
    rcases hmem with hfa | hfan
    · exact (hsat.freshArr s hfa).freshAt.ifSpine
    · exact (hsat.freshArrNull s hfan).freshIfSpine
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rcases hmem with hfa | hfan
    · have hfr := hsat.freshArr s hfa
      rw [← hslot p s hs] at hfr
      exact hfr.freshCells (hfr.noDescriptorSpine (hσ p))
    · have hfn := hsat.freshArrNull s hfan
      rw [← hslot p s hs] at hfn
      exact hfn.freshCells (hσ p)
  · intro p q hcf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff] at hcf
    obtain ⟨rfl, hcf'⟩ := hcf
    cases hl : (slotOf p).bind (fun s => ((tbl.at l).links.find? (·.1 == s)).map (·.2)) with
    | none => rw [hl] at hcf'; cases hcf'
    | some xq =>
      obtain ⟨x, q'⟩ := xq
      rw [hl] at hcf'
      simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
      subst hv
      have hrp := hlink p x q' hl
      exact cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hsat.holds hcf' hrp
  · intro p x q hof
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hof
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hof
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.orFresh (s', x', q') (List.mem_of_find?_eq_some hfind)
  · intro _ r loc hnf hm hlt₀
    cases hsp : isSpineCell initial loc with
    | false => rfl
    | true =>
      have hlh : loc < h.length := Nat.lt_of_lt_of_le hlt₀ hsat.holds.1
      obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok hσ r hlh hm
      obtain ⟨o, helem⟩ := Footprints.HeapOk.isSpineCell_role hok₀ hsp
      have hrole' := hroles loc _ helem
      rw [hrole'] at hrole; cases hrole
      have hne : r.bound.contains (Role.owned o .elem).kind = false := by
        cases r with
        | field _ k | path _ _ k =>
          have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
          simp [Region.bound, Footprints.slotBound, hk, Role.kind, Role.owned, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        | fields _ | pathFields _ _ => rfl
        | _ => simp [Region.isNonSpineField] at hnf
      rw [hne] at hbound; cases hbound

/-- Build the entry-position substitution for renaming an `EffectSpec` indexed
by positions mapped through `slotOf` using `pre.links`. -/
def slotSub (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option Nat :=
  (slotOf p).bind fun s =>
    (pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1

/-- Like `slotSub`, falling back to `pre.linkOrInert` (sound when `csp.dflt == .keep`). -/
def slotSubOrInert (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option Nat :=
  (slotOf p).bind fun s =>
    ((pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1).orElse fun _ =>
      (pre.linkOrInert.find? fun e => e.1 == s).map fun e => e.2

/-- Build the entry-position substitution for renaming a callee `EffectSpec` at
a call term `t` using `pre.links`. -/
def calleeSub (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  slotSub pre (callPosSlot t) p

def calleeSubOrInert (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  slotSubOrInert pre (callPosSlot t) p

/-- Whether `spec` or `purePref` guarantees `readPath h (entry x) p = readPath initial (entry x) p`. -/
def specStablePath (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (purePref : Bool) (x : Nat) (p : List String) : Bool :=
  (purePref && p.all (fun f => PropKey.str f != arraySpineKey)) || specKeepsPath spec pub inWidth x p

/-- Path-aware substitution mapping callee position `p` to `(x, q)` using `pre.links`
(direct entry links first, then stable field-path links `(s, x, q)` where `specStablePath` holds,
then `pre.linkOrInert` when `dflt == .keep`). -/
def slotPathSub (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option (Nat × List String) :=
  (slotOf p).bind fun s =>
    ((pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => (e.2.1, [])).orElse fun _ =>
    ((pre.links.find? fun e => e.1 == s && specStablePath spec pub inWidth pre.purePrefix e.2.1 e.2.2).map
      fun e => (e.2.1, e.2.2)).orElse fun _ =>
    (pre.linkOrInert.find? fun e => e.1 == s).map fun e => (e.2, [])

def calleePathSub (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (pre : SpecNode) (t : Tm) (p : Nat) : Option (Nat × List String) :=
  slotPathSub spec pub inWidth pre (callPosSlot t) p

/-- Rebase a base `Region` along a path-aware substitution `sub : Nat → Option (Nat × List String)`. -/
def rebaseBaseRegionPath (sub : Nat → Option (Nat × List String)) : Region → Option Region
  | .field x k => (sub x).map fun (y, q) => if q.isEmpty then .field y k else .path y q k
  | .fields x => (sub x).map fun (y, q) => if q.isEmpty then .fields y else .pathFields y q
  | .cells x => (sub x).map fun (y, q) => if q.isEmpty then .cells y else .pathCells y q
  | .path x p k => (sub x).map fun (y, q) => .path y (q ++ p) k
  | .pathFields x p => (sub x).map fun (y, q) => .pathFields y (q ++ p)
  | .pathCells x p => (sub x).map fun (y, q) => .pathCells y (q ++ p)
  | .spine x p => (sub x).map fun (y, q) => .spine y (q ++ p)
  | .viewBuffer x p => (sub x).map fun (y, q) => .viewBuffer y (q ++ p)
  | .elemSpines x p => (sub x).map fun (y, q) => .elemSpines y (q ++ p)
  | .cls c => some (.cls c)
  | .all => some .all
  | .allFields => some .allFields

/-- Rebase an `EffectRegion` along a path-aware substitution. -/
def rebaseRegionPath (sub : Nat → Option (Nat × List String)) : CallEffects.EffectRegion → Option CallEffects.EffectRegion
  | .base r => (rebaseBaseRegionPath sub r).map .base
  | .reach x acc => match sub x with | some (y, []) => some (.reach y acc) | _ => none
  | .modState => some .modState
  | .fields => some .fields

/-- Rebase a `.keep`-default `EffectSpec` to entry slots along path links. -/
def rebaseSpecPath (sub : Nat → Option (Nat × List String)) (sp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  let droppedMax := sp.entries.foldr (fun e acc =>
    match rebaseRegionPath sub e.1 with | some _ => acc | none => e.2.max acc) .keep
  ⟨sp.entries.filterMap fun e => (rebaseRegionPath sub e.1).map fun r' => (r', e.2.max droppedMax),
   sp.dflt.max droppedMax⟩

/-! ### Per-node checker -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check if `t` is a fresh cell write `.writeAt cellKey (.var c) (.var u)`
where `c` is in `pre.orFreshCell` and `u` satisfies `OrFreshPath` for every
`(c', x', q') ∈ pre.orFreshCell` (ensuring soundness even without cell
aliasing proofs). -/
def isFreshCellWrite (width : Nat) (spec : CallEffects.EffectSpec) (pre : SpecNode) : Tm → Bool
  | .writeAt k (.var c) (.var u) =>
      k == cellKey && c < width && u < width &&
      pre.orFreshCell.any (·.1 == c) &&
      pre.orFreshCell.all fun (_, x', q') =>
        pre.freshArr.contains u ||
        pre.orFresh.contains (u, x', q') ||
        (specSpinesGrow spec && pre.links.contains (u, x', q'))
  | _ => false

/-- Whether `spec` keeps every region in `rsp.entries` unchanged at `initial`
(so `rsp.entries` select the exact same locations at step heap `h` as at
`initial`, allowing `rsp.Holds entry h h'` to compose with `spec.Holds entry initial h`).
For now we require every entry of `rsp` to be `.keep` and syntactically present
as a `.keep` entry in `spec` whose `reach` tree is kept by `spec` (no other entry
in `spec` can widen any location of it). -/
def specKeepsEntry (spec : CallEffects.EffectSpec) (r : EffectRegion) : Bool :=
  let heapStable : Bool := match r with
    | .reach _ _ | .base (.field _ _) | .base (.fields _) | .base .all => true
    | _ => false
  heapStable &&
  spec.entries.any (fun e => e.1 == r && e.2 == .keep) &&
  spec.entries.all (fun e => e.2 == .keep || e.1.disjoint r)

/-- Whether a renamed callee entry `r` has invariant (or shrinking, for `.keep`-default
specs) membership between `initial` and `h` for all `l < initial.length`, allowing
`rsp.Holds` to compose with `spec.Holds`. -/
def specStableEntry (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (rspDflt : Change) (spinesExt : Bool := false) (purePref : Bool := false) : EffectRegion → Bool
  | .modState | .fields => true
  | .base (.field _ _) | .base (.fields _) | .base .all | .base (.cls _) => true
  | .base .allFields => rspDflt == .keep && spinesExt
  | .base (.spine x p) | .base (.viewBuffer x p) | .base (.path x p _) | .base (.pathFields x p) =>
    specStablePath spec pub inWidth purePref x p
  | .base (.cells x) =>
    rspDflt == .keep && specSpinesGrowFor spec pub inWidth x
  | .base (.pathCells x p) =>
    rspDflt == .keep && specStablePath spec pub inWidth purePref x p && specSpinesGrowFor spec pub inWidth x
  | r => specKeepsEntry spec r

/-- Whether `q` is a single-segment path `[f]` tracked in `pre.freshFields` for slot `s`. -/
def hasFreshFieldPath (pre : SpecNode) (s : Nat) : List String → Bool
  | [f] => pre.freshFields.contains (s, f)
  | _ => false

/-- Rewrite an `EffectSpec` entry rooted at an inert, fresh-array, fresh-view,
or module-confined caller slot (mapped through `slotOf`) before renaming to entry slots. -/
def rewriteSpecEntry (dflt : Change) (pre : SpecNode) (slotOf : Nat → Option Nat)
    (isInertPos : Nat → Bool := fun _ => false) :
    EffectRegion × Change → Option (EffectRegion × Change)
  | (.base r, δ) =>
    if (ModuleOwnership.rootOf r).any isInertPos then none
    else match r with
    | .spine p q =>
      if (slotOf p).any (fun s => pre.freshView.contains (s, q) ||
          (q.isEmpty && (pre.freshArr.contains s || pre.freshArrNull.contains s))) then none
      else if q.isEmpty && dflt.le δ &&
          (slotOf p).any (fun s => pre.modOwnedArr.contains s) then
        some (.modState, δ)
      else some (.base (.spine p q), δ)
    | .viewBuffer p q =>
      if isInertPos p || (slotOf p).any (fun s => pre.freshView.contains (s, q)) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwnedView.contains then some (.modState, δ)
      else some (.base (.viewBuffer p q), δ)
    | .cells p =>
      if (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s ||
          pre.freshView.contains (s, []) || pre.freshViewCells.contains (s, [])) then none
      else if dflt.le δ && (slotOf p).any pre.modOwnedArr.contains then some (.modState, δ)
      else some (.base (.cells p), δ)
    | .pathCells p q =>
      if (slotOf p).any (fun s => (q.isEmpty && (pre.freshArr.contains s || pre.freshArrNull.contains s)) ||
          pre.freshView.contains (s, q) || pre.freshViewCells.contains (s, q)) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwnedArr.contains then some (.modState, δ)
      else some (.base (.pathCells p q), δ)
    | .field p k =>
      if (slotOf p).any pre.freshObj.contains ||
          (k == arraySpineKey && (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s || pre.freshView.contains (s, []))) then none
      else if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | .path p q k =>
      if k == arraySpineKey && (slotOf p).any (fun s => pre.freshView.contains (s, q) || hasFreshFieldPath pre s q) then none
      else if q.isEmpty && ((slotOf p).any pre.freshObj.contains ||
          (k == arraySpineKey && (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s))) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | .fields p | .pathFields p [] =>
      if (slotOf p).any pre.freshObj.contains then none
      else if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | _ => some (.base r, δ)
  | (.reach p acc, δ) =>
    if isInertPos p then none
    else some (.reach p acc, δ)
  | e => some e

def rewriteSpecWith (pre : SpecNode) (slotOf : Nat → Option Nat) (csp : CallEffects.EffectSpec)
    (isInertPos : Nat → Bool := fun _ => false) : CallEffects.EffectSpec :=
  ⟨csp.entries.filterMap (rewriteSpecEntry csp.dflt pre slotOf isInertPos), csp.dflt⟩

def rewriteCalleeEntry (dflt : Change) (pre : SpecNode) (isInert : Nat → Bool) (t : Tm) :
    EffectRegion × Change → Option (EffectRegion × Change) :=
  rewriteSpecEntry dflt pre (callPosSlot t) (fun p => callPosInertLit t p || (callPosSlot t p).any isInert)

def rewriteCalleeSpec (pre : SpecNode) (isInert : Nat → Bool) (t : Tm) (csp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  rewriteSpecWith pre (callPosSlot t) csp (fun p => callPosInertLit t p || (callPosSlot t p).any isInert)

/-- Whether `spec` allows modifying all typed-array view spines (`.cls .views`) at change `δ`. -/
def specAllowsViews (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun e => e.1 == .base (.cls .views) && δ.le e.2

/-- Widen a non-spine field entry `(base r, δ)` to `(.fields, δ)` (when the
enclosing spec permits `.fields` at `δ`) or `(.base .allFields, δ)` (when the
enclosing spec permits `.allFields` at `δ` and prior steps keep spines within
`extend`), and a typed-array view-buffer entry `(.base (.viewBuffer _ _), δ)`
to `(.base (.cls .views), δ)` when the enclosing spec permits `.cls .views` at `δ`. -/
def widenNonSpineEntry (dflt : Change) (allowAllFields allowFields allowViews : Change → Bool) :
    EffectRegion × Change → EffectRegion × Change
  | (.base (.viewBuffer x p), δ) =>
    if dflt.le δ && allowViews δ then (.base (.cls .views), δ)
    else (.base (.viewBuffer x p), δ)
  | (.base r, δ) =>
    if dflt.le δ && r.isNonSpineField then
      if allowFields δ then (.fields, δ)
      else if allowAllFields δ then (.base .allFields, δ)
      else (.base r, δ)
    else (.base r, δ)
  | e => e

def widenNonSpineSpec (allowAllFields allowFields allowViews : Change → Bool) (csp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  ⟨csp.entries.map (widenNonSpineEntry csp.dflt allowAllFields allowFields allowViews), csp.dflt⟩

/-- Check if an externally verified caller-slot `EffectSpec` `csp` (e.g. a
polymorphic call instantiation's `resultSpec`) fits `spec` (when `!needExc`). -/
def extraFitsSpec (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (needExc : Bool) (pre : SpecNode) (isInert : Nat → Bool) (csp : CallEffects.EffectSpec) : Bool :=
  let allowAllF : Change → Bool := fun δ =>
    pre.spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2
  let rw := widenNonSpineSpec allowAllF (specAllowsFields spec) (specAllowsViews spec) (rewriteSpecWith pre some csp isInert)
  let sub := if csp.dflt == .keep then slotSubOrInert pre some else slotSub pre some
  let rsp := rw.renameM sub
  !needExc && csp.wf && spec.wf && rsp.wf && specCoversHeap rsp spec &&
  rsp.entries.all fun (r, _) => specStableEntry spec pub inWidth rsp.dflt pre.spinesExtendPrefix false r

/-- Check if a call term `t` with checked derivation `d` and selected effect
`eff` satisfies `spec` (via `eff.spec` or `stepFrameFitsSpecMod`),
and on throw when `onThrow`. -/
def callFitsSpec (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (onThrow : Bool) (pre : SpecNode) (isInert : Nat → Bool) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  let ev := mkRebaseEv spec pub inWidth pre (callPosSlot t)
  let specMatch := match eff.spec with
    | some csp =>
      let allowAllF : Change → Bool := fun δ =>
        pre.spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2
      let rw := widenNonSpineSpec allowAllF (specAllowsFields spec) (specAllowsViews spec) (rewriteCalleeSpec pre isInert t csp)
      let rsp := if csp.dflt == .keep then
          rebaseSpecPath (calleePathSub spec pub inWidth pre t) rw
        else
          rw.renameM (calleeSub pre t)
      csp.wf && spec.wf && rsp.wf && specCoversHeap rsp spec &&
      rsp.entries.all fun (r, _) => specStableEntry spec pub inWidth rsp.dflt pre.spinesExtendPrefix pre.purePrefix r
    | none => false
  let normalOk := specMatch || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.normal.frame
  let throwOk := !onThrow || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.exceptional.frame
  normalOk && throwOk

/-- Whether `t` is a pure/allocating `throw e` (preserves old locations on throw
and never returns normally). -/
def isPureThrow (width : Nat) : Tm → Bool
  | .throw a => Purity.inspectTerm a && ProgramCertificates.checkScope width a
  | _ => false

/-- Whether `t` is an already-evaluated argument expression (slot `< width` or primitive literal). -/
def isPureValArg (width : Nat) : Tm → Bool
  | .var j => decide (j < width)
  | t => isInertLit t

/-- Whether `t` is a direct call to a `ConfinedClosure` slot with pure-value
operands, when `!onThrow` and `spec` permits `@state: any`. -/
def isModClosureCall (width : Nat) (spec : CallEffects.EffectSpec) (onThrow : Bool) (pre : SpecNode) : Tm → Bool
  | .invoke (.var fi) recv args =>
    !onThrow && fi < width && pre.modClosure.contains fi &&
    isPureValArg width recv && args.all (isPureValArg width) &&
    specAllowsModState spec .any
  | _ => false

/-- Whether `ks` has no duplicate keys. -/
def noDupKeys : List PropKey → Bool
  | [] => true
  | k :: rest => !rest.contains k && noDupKeys rest

/-- Extract fresh-view / fresh-view-cell paths for an object allocation
`.makeAt .absent ks es` whose keys are duplicate-free and values are slots `< width`. -/
def extractFreshObjPaths (width : Nat) (prePairs : List (Nat × List String))
    (ks : List PropKey) (es : List Tm) : List (Nat × List String) :=
  if ks.length == es.length && noDupKeys ks &&
     es.all (fun e => match e with | .var u => decide (u < width) | _ => false) then
    (ks.zip es).flatMap fun (k, e) =>
      match k, e with
      | .str f, .var u =>
        (prePairs.filter (·.1 == u)).map fun (_, q) => (0, f :: q)
      | _, _ => []
  else []

/-- Extract fresh-array / inert field names `(0, f)` for an object allocation
`.makeAt .absent ks es` whose keys are duplicate-free and arguments are pure values. -/
def extractFreshFields (width : Nat) (pre : SpecNode) (isInert : Nat → Bool)
    (ks : List PropKey) (es : List Tm) : List (Nat × String) :=
  if ks.length == es.length && noDupKeys ks && es.all (isPureValArg width) then
    (ks.zip es).filterMap fun (k, e) =>
      match k with
      | .str f =>
        if isInertLit e || (match e with
          | .var u => u < width && (pre.freshArr.contains u || pre.freshArrNull.contains u || isInert u)
          | _ => false)
        then some (0, f) else none
      | _ => none
  else []

/-- Whether a pure-value argument term `a` has known type `A` in `(G, ctx)`. -/
def argMatchesTy {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι)) : Tm → Ty ι → Bool
  | .var u, A => match ctx[u]? with | some B => B == A | none => false
  | .undef, A => PromiseCalls.admitsUndef G A
  | _, _ => false

/-- Find a matching verified `(idx, optCapSlots)` for `.makeAt (.graph ...) ns inits`
whose mutated captures (`mutatedCapIndices`) are all in `pre.freshObj` or `isInert`.
Captures that are entry-linked at their capture type or inert are recorded as
`none` so they survive frame compaction when dropped from outer statements. -/
def matchFreshCode {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (inTys ctx : List (Ty ι))
    (pre : SpecNode) (isInert : Nat → Bool) (fcs : List (CodeEntry ι)) : Tm → Option (Nat × List (Option Nat))
  | .makeAt (.graph ar E K st caps .call false _) _ _ =>
    let width := ctx.length
    match caps.mapM (fun ct => match ct with
      | .var u => if u < width then some u else none
      | _ => none) with
    | none => none
    | some capSlots =>
      fcs.zipIdx.findSome? fun (ce, idx) =>
        if ce.spine.isNone && ce.arity == ar && ce.exprs == E && ce.conts == K &&
           ce.start == st && capSlots.length == ce.captures.length &&
           (mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length).all
             (fun ci => match capSlots[ci]? with
               | some u => pre.freshObj.contains u || isInert u
               | none => false)
        then
          let optSlots := (capSlots.zip ce.captures).map fun (u, capTy) =>
            if (pre.links.any fun (j', x, q) => j' == u && q.isEmpty && inTys[x]? == some capTy) ||
               (LocalConfinement.inertTy G capTy && ctx[u]? == some capTy)
            then none else some u
          some (idx, optSlots)
        else none
  | _ => none

/-- Check whether `t` is a direct call `.invoke (.var fi) recv args` to a tracked
fresh-capture closure `(fi, idx, optCapSlots) ∈ pre.freshClosures` with `!onThrow`,
matching live capture types in `ctx`, and matching pure-value receiver and arguments. -/
def matchFreshClosureCall {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (onThrow : Bool) (pre : SpecNode) (fcs : List (CodeEntry ι)) : Tm → Option (Nat × List (Option Nat))
  | .invoke (.var fi) recv args =>
    if onThrow || !(fi < ctx.length) then none
    else
      pre.freshClosures.findSome? fun (j, idx, capSlots) =>
        if j == fi then
          match fcs[idx]? with
          | some ce =>
            if ce.spine.isNone && ce.arity ≤ ce.row.arguments.length &&
               ce.row.effect.pre.isEmpty &&
               capSlots.length == ce.captures.length &&
               (capSlots.zip ce.captures).all (fun (ou, capTy) => match ou with | some u => ctx[u]? == some capTy | none => true) &&
               args.length == ce.row.arguments.length &&
               isPureValArg ctx.length recv && args.all (isPureValArg ctx.length) &&
               argMatchesTy G ctx recv ce.row.receiver &&
               (args.zip ce.row.arguments).all (fun (a, A) => argMatchesTy G ctx a A)
            then some (idx, capSlots) else none
          | none => none
        else none
  | _ => none

/-- Whether `e` is a value argument (variable in `freshObj ∪ isInert` or inert literal)
whose runtime value satisfies `FreshObjOrInert`. -/
def isFreshObjArg (width : Nat) (freshObj : List Nat) (isInert : Nat → Bool) : Tm → Bool
  | .var j => j < width && (freshObj.contains j || isInert j)
  | t => isInertLit t

/-- Whether `t` is a fresh array-literal allocation whose elements all satisfy `isFreshObjArg`. -/
def isFreshObjArrLitTerm (width : Nat) (freshObj : List Nat) (isInert : Nat → Bool) : Tm → Bool
  | .letE (.arrLit args) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width &&
      args.all (isFreshObjArg width freshObj isInert)
  | _ => false

/-- Whether `t` reads an element from a tracked `freshObjArr` slot (`arr[idx]`). -/
def isFreshObjElemRead (width : Nat) (freshObjArr : List Nat) : Tm → Bool
  | .elemAt (.readAt k (.var j)) _ => k == arraySpineKey && j < width && freshObjArr.contains j
  | _ => false

/-- Whether an invocation `t` with effect `eff` is a pure array-append (`push`)
whose pushed arguments are all `freshObj ∪ isInert` (preserving `FreshObjArrAt`). -/
def isFreshObjAppendCall (width : Nat) (freshObj : List Nat) (isInert : Nat → Bool) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  PromiseCalls.statesExtension eff && PromiseCalls.statesAppend eff &&
  match t with
  | .invoke _ _ args => args.all (isFreshObjArg width freshObj isInert)
  | _ => false

/-- Whether a call `t` with effect `eff` states an element-read postcondition
`result = arr[idx]` from a tracked `freshObjArr` slot (e.g. `%ElementAt%`, `.at`). -/
def isFreshObjElemReadCall (width : Nat) (freshObjArr : List Nat) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  eff.schema.normal.facts.any fun F =>
    match F with
    | .element 0 pos _ =>
      if pos == 0 then false
      else match callPosSlot t (pos - 1) with
        | some a => a < width && freshObjArr.contains a
        | none => false
    | _ => false

/-- Copy all post-step facts on slot `r + 1` to result slot `0` (for calls
satisfying `ExitSchema.returnsReceiver`). -/
def copyReceiverToResult (r : Nat) (post : SpecNode) : SpecNode :=
  let src := r + 1
  { links := ((post.links.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.links
    freshSpines := (if post.freshSpines.contains src then [0] else []) ++ post.freshSpines
    freshArr := (if post.freshArr.contains src then [0] else []) ++ post.freshArr
    freshArrNull := (if post.freshArrNull.contains src then [0] else []) ++ post.freshArrNull
    freshObj := (if post.freshObj.contains src then [0] else []) ++ post.freshObj
    freshObjExact := (if post.freshObjExact.contains src then [0] else []) ++ post.freshObjExact
    freshArrFields := (if post.freshArrFields.contains src then [0] else []) ++ post.freshArrFields
    freshObjArr := (if post.freshObjArr.contains src then [0] else []) ++ post.freshObjArr
    freshView := ((post.freshView.filter (·.1 == src)).map fun (_, q) => (0, q)) ++ post.freshView
    freshViewCells := ((post.freshViewCells.filter (·.1 == src)).map fun (_, q) => (0, q)) ++ post.freshViewCells
    orFresh := ((post.orFresh.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.orFresh
    orFreshCell := ((post.orFreshCell.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.orFreshCell
    modOwned := (if post.modOwned.contains src then [0] else []) ++ post.modOwned
    modOwnedArr := (if post.modOwnedArr.contains src then [0] else []) ++ post.modOwnedArr
    modOwnedView := (if post.modOwnedView.contains src then [0] else []) ++ post.modOwnedView
    modNested := (if post.modNested.contains src then [0] else []) ++ post.modNested
    modLazy := (if post.modLazy.contains src then [0] else []) ++ post.modLazy
    modClosure := (if post.modClosure.contains src then [0] else []) ++ post.modClosure
    modGetFn := ((post.modGetFn.filter (·.1 == src)).map fun (_, recSlot) => (0, recSlot)) ++ post.modGetFn
    freshClosures := ((post.freshClosures.filter (·.1 == src)).map fun (_, idx, cs) => (0, idx, cs)) ++ post.freshClosures
    purePrefix := post.purePrefix
    spinesExtendPrefix := post.spinesExtendPrefix
    linkOrInert := ((post.linkOrInert.filter (·.1 == src)).map fun (_, x) => (0, x)) ++ post.linkOrInert
    freshFields := ((post.freshFields.filter (·.1 == src)).map fun (_, f) => (0, f)) ++ post.freshFields }

/-- Compute the post-step `SpecNode` (indexed in `push v ρ`, slot `0` = result `v`)
and whether the step's effect fits `spec` (and `onThrow`). Returns `none` if
the step does not fit `spec`. -/
def stepCheck (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : SpecNode)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := [])
    (inTys : List (Ty ι) := [])
    (usePlainFresh : Bool := false)
    (extraInert : Nat → Bool := fun _ => false) : Option SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  let isInert := isInertSlot G c.context stepK extraInert
  let keptFF : List (Nat × String) :=
    (pre.freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
  -- 1. Pure / allocating expression (`Purity.inspectTerm`): leaves all old locations unchanged.
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks : List (Nat × Nat × List String) := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            (pre.links.filter fun (j', x, q) =>
              j' == j && ((pre.purePrefix && PropKey.str f != arraySpineKey) ||
                specKeepsBaseRegion spec pub inWidth (.path x q (.str f)) ||
                HeapExpressionRules.stableFirst G c.context j f)).map
              fun (_, x, q) => (0, x, q ++ [f])
          else []
        | none => []
      | _ => []
    let outFreshSpines : List Nat := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr : List Nat := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrNull : List Nat := match t with
      | .var j => if pre.freshArrNull.contains j then [0] else []
      | .readAt (.str f) (.var j) =>
        if j < width && pre.freshArrFields.contains j then
          match c.context[j]? with
          | some A =>
            if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then [0] else []
          | none => []
        else []
      | _ => []
    let outFreshObj : List Nat := match t with
      | .var j => if pre.freshObj.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ =>
        if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t ||
           isFreshObjElemRead width pre.freshObjArr t then [0] else []
    let outFreshObjExact : List Nat := match t with
      | .var j => if pre.freshObjExact.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrFields : List Nat := match t with
      | .var j => if pre.freshArrFields.contains j then [0] else []
      | .makeAt .absent _ es =>
        if es.all (fun e => isInertLit e || match e with
          | .var u => u < width && (pre.freshArr.contains u || pre.freshArrNull.contains u || isInert u)
          | _ => false) then [0] else []
      | _ => []
    let outFreshObjArr : List Nat := match t with
      | .var j => if pre.freshObjArr.contains j then [0] else []
      | _ => if isFreshObjArrLitTerm width pre.freshObj isInert t then [0] else []
    let outFreshView : List (Nat × List String) := match t with
      | .var j => (pre.freshView.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshView ks es
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            pre.freshView.filterMap fun (j', q) =>
              if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
              else none
          else []
        | none => []
      | _ => []
    let outFreshViewCells : List (Nat × List String) := match t with
      | .var j => (pre.freshViewCells.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshViewCells ks es
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            pre.freshViewCells.filterMap fun (j', q) =>
              if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
              else none
          else []
        | none => []
      | _ => []
    let outOrFresh : List (Nat × Nat × List String) := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell : List (Nat × Nat × List String) := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    let outModOwned : List Nat := match t with
      | .var j => if pre.modOwned.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedArr : List Nat := match t with
      | .var j => if pre.modOwnedArr.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedView : List Nat := match t with
      | .var j => if pre.modOwnedView.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModNested : List Nat := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy : List Nat := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModClosure : List Nat := match t with
      | .var j => if pre.modClosure.contains j then [0] else []
      | _ => []
    let outModGetFn : List (Nat × Nat) := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    let outFreshClosures : List (Nat × Nat × List (Option Nat)) := match t with
      | .var j => (pre.freshClosures.filter (·.1 == j)).map fun (_, idx, cs) => (0, idx, cs.map (Option.map (· + 1)))
      | _ => match matchFreshCode G inTys c.context pre isInert freshCodes t with
        | some (idx, cs) => [(0, idx, cs.map (Option.map (· + 1)))]
        | none => []
    let outLinkOrInert : List (Nat × Nat) := match t with
      | .var j => (pre.linkOrInert.filter (·.1 == j)).map fun (_, x) => (0, x)
      | _ => []
    let outFreshFields : List (Nat × String) := match t with
      | .var j => (pre.freshFields.filter (·.1 == j)).map fun (_, f) => (0, f)
      | .makeAt .absent ks es => extractFreshFields width pre isInert ks es
      | _ => []
    some {
      links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      freshArrNull := outFreshArrNull ++ sh.freshArrNull
      freshObj := outFreshObj ++ sh.freshObj
      freshObjExact := outFreshObjExact ++ sh.freshObjExact
      freshArrFields := outFreshArrFields ++ sh.freshArrFields
      freshObjArr := outFreshObjArr ++ sh.freshObjArr
      freshView := outFreshView ++ sh.freshView
      freshViewCells := outFreshViewCells ++ sh.freshViewCells
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modOwnedView := outModOwnedView ++ sh.modOwnedView
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modClosure := outModClosure ++ sh.modClosure
      modGetFn := outModGetFn ++ sh.modGetFn
      freshClosures := outFreshClosures ++ sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := outLinkOrInert ++ sh.linkOrInert
      freshFields := outFreshFields ++ sh.freshFields
    }
  -- 1b. Pure throw (`throw e` where `e` is pure/allocating): never returns normally,
  -- preserves all old locations on throw.
  else if isPureThrow width t then
    some sh
  -- 2. Write to a fresh local cell `c.value = u` where `c ∈ orFreshCell`.
  else if isFreshCellWrite width spec pre t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := sh.orFreshCell
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    }
  -- 3. Dense in-bounds array element write (`ExpressionEffects.denseWriteSlot`).
  else if let some i := ExpressionEffects.denseWriteSlot G c.context stepK t then
    let frame := ExpressionEffects.elemWriteFrame i .keep
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      some { sh with freshObjArr := [], purePrefix := false, freshFields := keptFF }
    else none
  -- 4. Direct field write (`ExpressionEffects.fieldWriteStep`).
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame : Footprints.Footprint :=
      if ExpressionEffects.scalarWrite G c.context t then [(.field i f, .scalar)]
      else ExpressionEffects.fieldWriteFrame i f
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      let keepsF := stepKeepsFields frame
      let keepsFAF := extOk && (keepsF || match t with
        | .writeAt _ (.var _) (.var u) => u < width && (pre.freshArr.contains u || pre.freshArrNull.contains u || isInert u)
        | .writeAt _ (.var _) rhs => isInertLit rhs
        | _ => false)
      let keepsLazy := keepsC || (extOk && match t with
        | .writeAt k (.var _) (.var u) => k == cellKey && u < width && pre.modOwnedArr.contains u && pre.modOwnedView.contains u
        | _ => false)
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        freshArrNull := if extOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshArrFields := if keepsFAF then sh.freshArrFields else []
        freshObjArr := if extOk then sh.freshObjArr else []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if extOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if extOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert
        freshFields := keptFF
      }
    else none
  -- 5. General element write (`ExpressionEffects.elemWriteStep`).
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let frame := ExpressionEffects.elemWriteFrame i δ
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let withinOk := stepSpinesWithin frame
      let keepsF := stepKeepsFields frame
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if withinOk then sh.freshArr else []
        freshArrNull := if withinOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshArrFields := if withinOk then sh.freshArrFields else []
        freshObjArr := []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if withinOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if withinOk then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert
        freshFields := keptFF
      }
    else none
  -- 5b. Direct call to a `ConfinedClosure` factory (e.g. `lazyRegExp`).
  else if isModClosureCall width spec onThrow pre t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshArrFields := sh.freshArrFields
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := []
      orFresh := []
      orFreshCell := []
      modOwned := 0 :: sh.modOwned
      modOwnedArr := []
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    }
  -- 5c. Direct call to a verified fresh-capture local closure (e.g. `varint()`).
  else if (matchFreshClosureCall G c.context onThrow pre freshCodes t).isSome then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    }
  -- 6. Call with checked derivation `deriv`.
  else match deriv with
  | some d =>
    if LocalConfinement.derivChecked G images codes sums c node stepK d &&
       ExpressionEffects.selectedOperands d && (ProgramCertificates.claim d).type == c.type then
      match ExpressionEffects.selectedEffect d with
      | some eff =>
        if callFitsSpec spec pub inWidth onThrow pre isInert t eff then
          let extOk := stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend
          let withinOk := stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin
          let keepNonConf := usePlainFresh && eff.spec.any specStepSpinesKeepNonConfined
          let withinNonConf := withinOk || keepNonConf
          let keepsCK := stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey
          let keepsLazy := withinOk && keepsCK
          let keepsF := stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields
          let keepsOwnF := stepKeepsOwnFields eff.schema.normal.frame || eff.spec.any specStepKeepsOwnFields
          let keepsAll := eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll
          let keepsObjArr := keepsAll || isFreshObjAppendCall width pre.freshObj isInert t eff
          let isFreshView := eff.poly.isNone && eff.schema.normal.freshBufferResult
          let outFA := if eff.poly.isNone && eff.schema.normal.freshRegionResult then [0] else []
          let outFOExact := if eff.poly.isNone && eff.schema.normal.freshObjectResult then [0] else []
          let outFAF := if eff.poly.isNone && eff.schema.normal.freshArrFieldsResult then [0] else []
          let outFO := if eff.schema.normal.freshObjectResult || (keepsAll && isFreshObjElemReadCall width pre.freshObjArr t eff) then [0] else []
          let outFV := if isFreshView then [(0, [])] else []
          let outFVC := if isFreshView then [(0, [])] else []
          let isNestedGet := match t with
            | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
            | _ => false
          let outMO := if eff.schema.normal.freshObjectResult || isNestedGet then [0] else []
          let outMA := if isFreshView && eff.schema.normal.freshObjectResult then [0] else []
          let outMV := if isFreshView then [0] else []
          let keptOFC := if withinOk then
              if (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) then sh.orFreshCell
              else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
            else []
          let keptMA := if withinOk then sh.modOwnedArr
            else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
          let basePost : SpecNode := {
            links := sh.links
            freshSpines := sh.freshSpines
            freshArr := outFA ++ (if withinNonConf then sh.freshArr else [])
            freshArrNull := if withinNonConf then sh.freshArrNull else []
            freshObj := outFO ++ sh.freshObj
            freshObjExact := outFOExact ++ sh.freshObjExact
            freshArrFields := outFAF ++ (if withinOk && keepsOwnF then sh.freshArrFields else [])
            freshObjArr := if keepsObjArr then sh.freshObjArr else []
            freshView := outFV ++ (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
            freshViewCells := outFVC ++ (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
              else if keepNonConf then sh.freshViewCells.filter (·.2.isEmpty) else [])
            orFresh := if withinOk then sh.orFresh else []
            orFreshCell := keptOFC
            modOwned := outMO ++ sh.modOwned
            modOwnedArr := outMA ++ keptMA
            modOwnedView := outMV ++ sh.modOwnedView
            modNested := sh.modNested
            modLazy := if keepsLazy then sh.modLazy else []
            modClosure := sh.modClosure
            modGetFn := sh.modGetFn
            freshClosures := sh.freshClosures
            purePrefix := pre.purePrefix && keepsOwnF
            spinesExtendPrefix := pre.spinesExtendPrefix && extOk
            linkOrInert := sh.linkOrInert
            freshFields := keptFF
          }
          let post := if eff.schema.normal.returnsReceiver then
              match callPosSlot t 0 with
              | some r => copyReceiverToResult r basePost
              | none => basePost
            else basePost
          some post
        else none
      | none => none
    else none
  | none => none

/-- Check whether `node` at label `l` passes the effect-spec check (and
`freshRegion` return check when `node.continuation = .ret`). When `skipNodes l`
is `true` (e.g. a bounded-callback call node inside a polymorphic HOF), the step
effect check is delegated to the caller and only heap-independent provenance
is propagated across normal and handler exits. -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := [])
    (freshObj : Bool := false) (freshArrFields : Bool := false)
    (extraInert : Nat → Bool := fun _ => false) : Bool :=
  let pre := tbl.at l
  if useThrowOnly && !onThrow && pre.throwOnly then
    (match node.expression with
      | .throw _ => true
      | _ =>
        (match node.continuation with | .ret => false | _ => true) &&
        (LocalConfinement.normalExits node).all (fun (t, _) => (tbl.at t.label).throwOnly)) &&
    (match node.handler with | none => true | some t => (tbl.at t.label).throwOnly)
  else
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let isInert := isInertSlot G c.context stepK extraInert
  let keptFF : List (Nat × String) :=
    (pre.freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
  let postOpt : Option SpecNode :=
    if skipNodes l then
      let sh := pre.shift
      some { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
             freshObjExact := sh.freshObjExact,
             freshView := sh.freshView.filter (·.2.isEmpty),
             modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
             modNested := sh.modNested, modClosure := sh.modClosure,
             modGetFn := sh.modGetFn, freshClosures := sh.freshClosures,
             linkOrInert := sh.linkOrInert, freshFields := keptFF }
    else
      let needExc := onThrow || (node.handler.isSome && !handDead)
      match extraSpec with
      | some csp =>
        if extraFitsSpec spec pub inWidth needExc pre isInert csp then
          let sh := pre.shift
          some { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
                 freshObjExact := sh.freshObjExact,
                 freshView := sh.freshView.filter (·.2.isEmpty),
                 modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
                 modNested := sh.modNested, modClosure := sh.modClosure,
                 modGetFn := sh.modGetFn, freshClosures := sh.freshClosures,
                 linkOrInert := sh.linkOrInert, freshFields := keptFF }
        else none
      | none =>
        stepCheck G images codes sums spec needExc c node stepK deriv pre pub inWidth ce owned freshCodes inTys useThrowOnly extraInert
  match postOpt with
  | none => false
  | some post =>
    let retOk := match node.continuation with
      | .ret => (!freshRegion || post.freshArr.contains 0) && (!freshObj || post.freshObjExact.contains 0) && (!freshArrFields || post.freshArrFields.contains 0)
      | _ => true
    let normOk := (LocalConfinement.normalExits node).all fun (t, pushed) =>
      edgeOk spec post (isInertPost G c stepK node.expression extraInert) pushed t.mapping (tbl.at t.label)
    let width := c.context.length
    let t0 := node.expression
    let needExc := onThrow || (node.handler.isSome && !handDead)
    let excSpinesOk : Bool :=
      !skipNodes l && extraSpec.isNone &&
      ((Purity.inspectTerm t0 && ProgramCertificates.checkScope width t0) ||
       isPureThrow width t0 ||
       isFreshCellWrite width spec pre t0 ||
       (ExpressionEffects.denseWriteSlot G c.context stepK t0).isSome ||
       (ExpressionEffects.fieldWriteStep G c.context t0).isSome ||
       (ExpressionEffects.elemWriteStep G c.context t0).isSome ||
       (!isModClosureCall width spec needExc pre t0 &&
        (matchFreshClosureCall G c.context needExc pre freshCodes t0).isNone &&
        match deriv with
        | some d =>
          match ExpressionEffects.selectedEffect d with
          | some eff => stepSpinesWithin eff.schema.exceptional.frame []
          | none => false
        | none => false))
    let handOk := match node.handler with
      | none => true
      | some t =>
        if handDead then true
        else
        let dst := tbl.at t.label
        dst.freshSpines.isEmpty &&
        (if excSpinesOk then
          dst.freshArr.all (fun j => match PointClaims.slot t.mapping j with | 0 => false | k + 1 => pre.freshArr.contains k) &&
          dst.freshArrNull.all (fun j => match PointClaims.slot t.mapping j with | 0 => false | k + 1 => pre.freshArrNull.contains k || pre.freshArr.contains k)
         else dst.freshArr.isEmpty && dst.freshArrNull.isEmpty) &&
        dst.freshArrFields.isEmpty && dst.freshObjArr.isEmpty && dst.freshViewCells.isEmpty &&
        dst.orFresh.isEmpty && dst.orFreshCell.isEmpty &&
        dst.modOwnedArr.isEmpty && dst.modLazy.isEmpty &&
        dst.links.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.links.contains (j, p.2)) &&
        dst.freshObj.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.freshObj.contains k || isInert k) &&
        dst.freshObjExact.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.freshObjExact.contains k) &&
        dst.freshView.all (fun p =>
          p.2.isEmpty &&
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.freshView.contains (j, []) || isInert j) &&
        dst.modOwned.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modOwned.contains k) &&
        dst.modOwnedView.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modOwnedView.contains k) &&
        dst.modNested.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modNested.contains k) &&
        dst.modClosure.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modClosure.contains k) &&
        dst.modGetFn.all (fun p =>
          match PointClaims.slot t.mapping p.1, PointClaims.slot t.mapping p.2 with
          | k₁ + 1, k₂ + 1 => pre.modGetFn.contains (k₁, k₂)
          | _, _ => false) &&
        dst.freshClosures.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | k + 1 =>
            match p.2.2.mapM (fun ou => match ou with
              | none => some none
              | some u => match PointClaims.slot t.mapping u with | 0 => none | u' + 1 => some (some u')) with
            | some cs' => pre.freshClosures.contains (k, p.2.1, cs')
            | none => false) &&
        !dst.purePrefix &&
        !dst.spinesExtendPrefix &&
        dst.linkOrInert.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.linkOrInert.contains (j, p.2) || pre.links.contains (j, p.2, []) || isInert j) &&
        dst.freshFields.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | k + 1 =>
            (pre.freshFields.contains (k, p.2) &&
              (HeapExpressionRules.stableFirst G c.context k p.2 || ArgumentRegionFresh.nullishSlot G c.context k)) ||
            isInert k)
    retOk && normOk && handOk

theorem stepCheck_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : SpecNode) (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (inTys : List (Ty ι) := []) (usePlainFresh : Bool := false)
    (extraInert : Nat → Bool := fun _ => false) :
    stepCheck (reassign G η) (images.reassign η) codes sums spec onThrow c node stepK deriv pre pub inWidth ce owned freshCodes inTys usePlainFresh extraInert =
      stepCheck G images codes sums spec onThrow c node stepK deriv pre pub inWidth ce owned freshCodes inTys usePlainFresh extraInert := by
  have hd : ∀ d, LocalConfinement.derivChecked (reassign G η) (images.reassign η) codes sums c node stepK d =
      LocalConfinement.derivChecked G images codes sums c node stepK d :=
    fun d => LocalConfinement.derivChecked_reassign G η images codes sums c node stepK d
  have h1 : ExpressionEffects.denseWriteSlot (reassign G η) c.context stepK node.expression =
      ExpressionEffects.denseWriteSlot G c.context stepK node.expression := rfl
  have h2 : ExpressionEffects.fieldWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.fieldWriteStep G c.context node.expression := rfl
  have h2s : ExpressionEffects.scalarWrite (reassign G η) c.context node.expression =
      ExpressionEffects.scalarWrite G c.context node.expression := rfl
  have h3 : ExpressionEffects.elemWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.elemWriteStep G c.context node.expression := rfl
  have h4 : matchFreshClosureCall (reassign G η) c.context onThrow pre freshCodes node.expression =
      matchFreshClosureCall G c.context onThrow pre freshCodes node.expression := rfl
  have hsf : ∀ j f, HeapExpressionRules.stableFirst (reassign G η) c.context j f =
      HeapExpressionRules.stableFirst G c.context j f := fun _ _ => rfl
  have hnl : ∀ j, ArgumentRegionFresh.nullishSlot (reassign G η) c.context j =
      ArgumentRegionFresh.nullishSlot G c.context j := fun _ => rfl
  unfold stepCheck
  simp only [h1, h2, h2s, h3, h4, hd, hsf, hnl, isInertSlot_reassign]
  rfl

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := []) (freshObj : Bool := false) (freshArrFields : Bool := false)
    (extraInert : Nat → Bool := fun _ => false) :
    checkNode (reassign G η) (images.reassign η) codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert =
      checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert := by
  have h1 : ExpressionEffects.denseWriteSlot (reassign G η) c.context stepK node.expression =
      ExpressionEffects.denseWriteSlot G c.context stepK node.expression := rfl
  have h2 : ExpressionEffects.fieldWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.fieldWriteStep G c.context node.expression := rfl
  have h3 : ExpressionEffects.elemWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.elemWriteStep G c.context node.expression := rfl
  have h4 : ∀ ot, matchFreshClosureCall (reassign G η) c.context ot (tbl.at l) freshCodes node.expression =
      matchFreshClosureCall G c.context ot (tbl.at l) freshCodes node.expression := fun _ => rfl
  have hsf : ∀ j f, HeapExpressionRules.stableFirst (reassign G η) c.context j f =
      HeapExpressionRules.stableFirst G c.context j f := fun _ _ => rfl
  have hnl : ∀ j, ArgumentRegionFresh.nullishSlot (reassign G η) c.context j =
      ArgumentRegionFresh.nullishSlot G c.context j := fun _ => rfl
  simp only [checkNode, stepCheck_reassign, h1, h2, h3, h4, hsf, hnl, isInertSlot_reassign, isInertPost_reassign]


end Check

end Verification.EffectSpecCheck
