module

public import Verification.Model.Denotational.Reach.ModuleOwnership

@[expose] public section

namespace Verification.ModuleConfinement
open Verification Footprints Confinement ModuleOwnership

/-- Module-confinement layout of a unit's entry slots `0 .. width - 1`. -/
structure EntryConfined where
  /-- Whether this unit relies on the global `ConfinedClosed` boundary invariant. -/
  active : Bool := false
  /-- Module ownership tag `o` for this unit's own module-confined bindings. -/
  owner : Option Nat := none
  /-- Entry slots holding module-owned `let` cells (`OwnConfined o W`). -/
  modCells : List Nat := []
  /-- Entry slots holding module-owned containers (`OwnConfined o W`). -/
  modOwned : List Nat := []
  /-- Entry slots holding module-owned arrays / typed arrays (`OwnConfinedArr o W h`). -/
  modOwnedArr : List Nat := []
  /-- Entry slots holding module-owned nested containers (`OwnConfined o W`). -/
  modNested : List Nat := []
  /-- Entry slots holding module-owned lazy containers (`OwnConfined o W`). -/
  modLazy : List Nat := []
  /-- Superset of entry slots `< width` that may directly reference confined locations. -/
  modHolders : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Semantic satisfaction of `ec` at entry `(ρ, W, h)` of width `width`.
When `ec.active = false`, holds trivially (`True`). -/
def EntryConfined.Holds (ec : EntryConfined) (width : Nat) (ρ : Env) {n : Nat}
    (W : WorldT n) (h : Heap) : Prop :=
  ec.active = true →
    ConfinedClosed W h ∧
    (∀ i, i < width → i ∉ ec.modHolders → DirectNoConfined W (ρ i)) ∧
    (∀ o, ec.owner = some o →
      (∀ i ∈ ec.modCells, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modOwned, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modOwnedArr, OwnConfinedArr o W h (ρ i)) ∧
      (∀ i ∈ ec.modNested, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modLazy, OwnConfined o W (ρ i)))

theorem EntryConfined.Holds.inactive {ec : EntryConfined} (hi : ec.active = false)
    {width : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} :
    ec.Holds width ρ W h := by
  intro hact; rw [hi] at hact; cases hact

theorem EntryConfined.Holds.trunc {ec : EntryConfined} {width : Nat} {ρ : Env}
    {k m : Nat} (hle : m ≤ k) {W : WorldT k} {h : Heap}
    (hh : ec.Holds width ρ W h) :
    ec.Holds width ρ (Verification.trunc m hle W) h := by
  intro hact
  obtain ⟨hcc, hpub, hown⟩ := hh hact
  refine ⟨?_, ?_, ?_⟩
  · intro loc hlt hnc v hv
    have hnc' : isConfined W loc = false := by rwa [isConfined_trunc] at hnc
    exact (DirectNoConfined.trunc hle).mpr (hcc loc hlt hnc' v hv)
  · intro i hi hnh
    exact (DirectNoConfined.trunc hle).mpr (hpub i hi hnh)
  · intro o ho
    obtain ⟨hc, hmo, hma, hmn, hml⟩ := hown o ho
    refine ⟨fun i hi => (OwnConfined.trunc hle).mpr (hc i hi),
            fun i hi => (OwnConfined.trunc hle).mpr (hmo i hi),
            fun i hi => ?_,
            fun i hi => (OwnConfined.trunc hle).mpr (hmn i hi),
            fun i hi => (OwnConfined.trunc hle).mpr (hml i hi)⟩
    obtain ⟨h1, h2⟩ := hma i hi
    refine ⟨(OwnConfined.trunc hle).mpr h1, fun l hl => ?_⟩
    simpa [roleAt_trunc] using h2 l hl

/-- Every concrete `Footprints.Region` rooted at a non-holder entry slot `x` is
disjoint from `isConfined W`. -/
theorem EntryConfined.Holds.public_region_disjoint {ec : EntryConfined} {width : Nat} {ρ : Env}
    {n : Nat} {W : WorldT n} {h : Heap} (hact : ec.active = true) (hh : ec.Holds width ρ W h)
    {x l : Nat} (hx : x < width) (hnh : x ∉ ec.modHolders)
    (r : Region) (hr : rootOf r = some x) (hmem : r.mem ρ h l = true) :
    isConfined W l = false := by
  obtain ⟨hcc, hpub, _⟩ := hh hact
  exact confined_region_disjoint hcc (hpub x hx hnh) r hr hmem

/-- Every declared-reach path (`AccPath`) rooted at a non-holder entry slot `x`
is disjoint from `isConfined W`. -/
theorem EntryConfined.Holds.public_reach_disjoint {ec : EntryConfined} {width : Nat} {ρ : Env}
    {n : Nat} {W : WorldT n} {h : Heap} (hact : ec.active = true) (hh : ec.Holds width ρ W h)
    {x l : Nat} (hx : x < width) (hnh : x ∉ ec.modHolders)
    (p : AccPath) (hre : AccPath.reaches h (ρ x) p l) :
    isConfined W l = false := by
  obtain ⟨hcc, hpub, _⟩ := hh hact
  exact confined_reach_disjoint hcc (hpub x hx hnh) hre

/-- Every location in an all-public world satisfies `DirectNoConfined` for any
`RefsOk` value. -/
theorem directNoConfined_of_all_public {k : Nat} {W : WorldT k}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none) {v : Val} (hr : RefsOk W v) :
    DirectNoConfined W v := by
  refine ⟨fun key l hkl => ?_, fun s hs => ?_, fun ls l hse hmem => ?_⟩
  · cases v with
    | objAt fs c oid =>
      simp only [fieldsOf] at hkl
      have hrf : Ref.slot key l ∈ refs (.objAt fs c oid) := by
        have hmem : Ref.slot key l ∈ objRefs fs oid := by
          simp only [objRefs, List.mem_cons, List.mem_map]
          exact .inr ⟨(key, l), hkl, rfl⟩
        cases c <;> simp only [refs, List.mem_append] <;> first | exact hmem | exact .inl hmem
      have hok : SlotRole key (roleAt W l) := hr (.slot key l) hrf
      cases hrl : roleAt W l with
      | none => rw [hrl] at hok; exact False.elim hok
      | some r => exact ⟨r, rfl, hall l r hrl⟩
    | _ => simp [fieldsOf] at hkl
  · cases v with
    | objAt fs c oid =>
      cases c with
      | view s' f n =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hs; subst hs
        have hrf : Ref.view s' f n (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' f n) oid) := by
          simp [refs]
        obtain ⟨_, buf, o, ho⟩ := hr _ hrf
        exact ⟨⟨.spine (.view f n buf), o⟩, ho, hall s' _ ho⟩
      | _ => simp [HeapKnowledge.descriptorSpine] at hs
    | _ => simp [HeapKnowledge.descriptorSpine] at hs
  · have hrf : Ref.elem l ∈ refs v := by
      cases v with
      | arr ls' =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        simp only [refs, spineRefs]
        exact List.mem_filterMap.mpr ⟨some l, hmem, rfl⟩
      | viewSpine f buf cs =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        simp only [List.mem_map, Option.some.injEq, exists_eq_right] at hmem
        simp only [refs, List.mem_cons, List.mem_map]
        exact .inr ⟨l, hmem, rfl⟩
      | _ => simp [spineEntries] at hse
    obtain ⟨o, ho⟩ := hr _ hrf
    exact ⟨⟨.elem, o⟩, ho, hall l _ ho⟩

/-- In an all-public world (`∀ l r, roleAt W l = some r → r.owner = none`),
`ConfinedClosed W h` follows directly from `Shaped W h`. -/
theorem confinedClosed_of_all_public {k : Nat} {W : WorldT k} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none) (hsh : Shaped W h)
    (hlen : h.length = (entries W).length) : ConfinedClosed W h := by
  intro m hm _ v hv
  obtain ⟨r, hr⟩ := roleAt_some (show m < (entries W).length by omega)
  obtain ⟨u, hu, _, href⟩ := hsh m r hr
  rw [hv] at hu; cases hu
  exact directNoConfined_of_all_public hall href

/-- On an all-public world, a public-only `EntryConfined` (no confined module
slots) holds automatically from `HeapOk` and `RootsOk`. -/
theorem EntryConfined.Holds.of_all_public {width : Nat} {ρ : Env} {n : Nat}
    {W : WorldT n} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none)
    (hh : HeapOk n W h) (hroots : RootsOk W ρ) :
    ({ active := true : EntryConfined }).Holds width ρ W h := by
  intro _
  refine ⟨confinedClosed_of_all_public hall hh.2 (by simpa using hh.1.1),
          fun i _ _ => directNoConfined_of_all_public hall (hroots i),
          fun _ ho => by cases ho⟩

/-- Writing to any field of an `OwnConfined o` object preserves `ConfinedClosed`
and keeps every old public location unchanged. -/
theorem OwnConfined.field_write_preserves {k o : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {obj : Val} (hown : OwnConfined o W obj)
    {key : PropKey} {l : Nat} (hkl : (key, l) ∈ fieldsOf obj) (v : Val) :
    ConfinedClosed W (h.set l v) ∧
    (∀ m < h.length, isConfined W m = false → (h.set l v)[m]? = h[m]?) := by
  obtain ⟨r, hr, ho⟩ := hown.1 key l hkl
  have hcf : isConfined W l = true := by simp [isConfined, hr, ho]
  refine ⟨hc.set_confined hcf v, fun m _ hnc => ?_⟩
  have hne : m ≠ l := fun heq => by subst heq; rw [hcf] at hnc; cases hnc
  exact List.getElem?_set_ne (Ne.symm hne)

/-- Writing to any element cell listed by an `OwnConfinedArr o` array's spines
preserves `ConfinedClosed` and keeps every old public location unchanged. -/
theorem OwnConfinedArr.elem_write_preserves {k o : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {arr : Val} (hown : OwnConfinedArr o W h arr)
    {l : Nat} (hl : some l ∈ spineCells h arr) (v : Val) :
    ConfinedClosed W (h.set l v) ∧
    (∀ m < h.length, isConfined W m = false → (h.set l v)[m]? = h[m]?) := by
  obtain ⟨r, hr, ho⟩ := hown.2 l hl
  have hcf : isConfined W l = true := by simp [isConfined, hr, ho]
  refine ⟨hc.set_confined hcf v, fun m _ hnc => ?_⟩
  have hne : m ≠ l := fun heq => by subst heq; rw [hcf] at hnc; cases hnc
  exact List.getElem?_set_ne (Ne.symm hne)


end Verification.ModuleConfinement
