module

public import Verification.Verifier.Programs.TolerantFramesStoreOpsDrop

@[expose] public section

/-! # Tolerant frames: the store's names below the counter

`StateWF.below` asks every name of the stored facts to be below the pass's
next fresh name. This module proves that adding a fact whose names are below
it and removing any fact keep that (`addRaw_below`, `remove_below`,
`addBound_below`, `add_below`), from the facts each operation adds: the
fact's canonical form, which names what the fact names (`canon_names`), and
of a length fact its linear facts, over its names. -/
namespace Verification.TolerantFrames
open Verification Footprints HeapObservations
open Verification.SinglePass (Atom Store State)

/-- Every name of every stored fact is below `next`. -/
def FactsBelow (s : Store) (next : Nat) : Prop := ∀ a ∈ storeAll s, ∀ x ∈ a.names, x < next

theorem canon_names (a : Atom) : a.canon.names = a.names := by
  cases a with
  | index x => rcases x with ⟨f, c, neg⟩; cases c <;> cases neg <;> rfl
  | elem e => simp only [Atom.canon]; split <;> rfl
  | cell _ | value _ | link _ | sep _ => rfl

theorem insert_below {s : Store} {a : Atom} {next : Nat} (hs : FactsBelow s next) (ha : ∀ x ∈ a.names, x < next) :
    FactsBelow (s.insert a) next := by
  unfold Store.insert
  split
  · exact hs
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases keys_insert _ _ _ hy with rfl | hy
      · exact ha
      · exact hs y (List.mem_append_left _ hy)
    · refine vals_foldl (fun y => ∀ x ∈ y.names, x < next) _ (fun m n hm y hy => ?_) _ _
        (fun y hy => hs y (List.mem_append_right _ hy)) y hy
      rcases vals_insert _ _ _ _ hy with hy | hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ha
        · exact hm y (findD_vals _ _ _ hy)
      · exact hm y hy

theorem addRaw_below {s : Store} {a : Atom} {next : Nat} (hs : FactsBelow s next) (ha : ∀ x ∈ a.names, x < next) :
    FactsBelow (s.addRaw a) next := by
  have hc : ∀ x ∈ a.canon.names, x < next := by rw [canon_names]; exact ha
  unfold Store.addRaw
  dsimp only
  split
  · exact hs
  · split
    · exact insert_below hs (fun x hx => by simp [Atom.bot, Atom.names, HeapKnowledge.IndexFact.slots, Linear.Fact.vars] at hx)
    · exact insert_below hs hc

theorem remove_below {s : Store} {a : Atom} {next : Nat} (hs : FactsBelow s next) : FactsBelow (s.remove a) next := by
  unfold Store.remove
  dsimp only
  split
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hs y (List.mem_append_left _ (keys_erase _ _ _ hy))
    · refine vals_foldl (fun y => ∀ x ∈ y.names, x < next) _ (fun m n hm y hy => ?_) _ _
        (fun y hy => hs y (List.mem_append_right _ hy)) y hy
      rcases vals_insert _ _ _ _ hy with hy | hy
      · exact hm y (findD_vals _ _ _ (List.mem_of_mem_erase hy))
      · exact hm y hy
  · exact hs

theorem foldl_remove_below {next : Nat} :
    ∀ (as : List Atom) (s : Store), FactsBelow s next → FactsBelow (as.foldl Store.remove s) next
  | [], _, hs => hs
  | _ :: as, _, hs => foldl_remove_below as _ (remove_below hs)

theorem addBound_below {s : Store} {a : Atom} {next : Nat} (hs : FactsBelow s next)
    (ha : ∀ x ∈ a.names, x < next) : FactsBelow (s.addBound a) next := by
  have hc : ∀ x ∈ a.canon.names, x < next := by rw [canon_names]; exact ha
  unfold Store.addBound
  dsimp only
  split
  · exact hs
  · split
    · split
      · exact hs
      · exact addRaw_below (foldl_remove_below _ _ hs) hc
    · exact addRaw_below hs hc

theorem foldl_addBound_below {next : Nat} {c : Option Nat} {neg : Bool} :
    ∀ (Fs : List (Linear.Fact HeapKnowledge.Term)) (s : Store), FactsBelow s next →
      (∀ F ∈ Fs, ∀ y ∈ (Atom.index ⟨.linear F, c, neg⟩).names, y < next) →
      FactsBelow (Fs.foldl (fun (s : Store) F => s.addBound (.index ⟨.linear F, c, neg⟩)) s) next
  | [], _, hs, _ => hs
  | F :: Fs, _, hs, hx => foldl_addBound_below Fs _ (addBound_below hs (hx F (List.mem_cons_self ..)))
      fun G hG => hx G (List.mem_cons_of_mem _ hG)

/-- **Re-lowering facts on a cell (`Store.relowerCell`) keeps every stored
fact's names below `next`.** -/
theorem relowerCell_below {s : Store} {next : Nat} (hs : FactsBelow s next) (cell : Nat) :
    FactsBelow (s.relowerCell cell) next := by
  unfold Store.relowerCell
  generalize s.about cell = bs
  suffices ∀ (acc : Store), FactsBelow acc next → FactsBelow (bs.foldl (fun acc b =>
      match b with
      | .index ⟨.linear _, _, _⟩ | .cell _ =>
        if s.live.contains b then
          let b' := (s.lowerAtom b).canon
          if b' == b then acc else acc.addBound b'
        else acc
      | _ => acc) acc) next from this s hs
  have hlower : ∀ b, s.live.contains b = true → ∀ x ∈ (s.lowerAtom b).canon.names, x < next := by
    intro b hb x hx
    rw [canon_names] at hx
    rcases lowerAtom_names x hx with hx | ⟨g, hg, rfl⟩
    · exact hs b (toList_storeAll (by rw [toList_eq, mem_keysOf]; exact Std.HashSet.contains_iff_mem.mp hb)) x hx
    · exact hs _ hg _ (by simp [Atom.names])
  induction bs with
  | nil => intro acc hacc; exact hacc
  | cons b bs ih =>
    intro acc hacc
    refine ih _ ?_
    dsimp only
    split
    · split
      · rename_i hb
        split
        · exact hacc
        · exact addBound_below hacc (hlower _ hb)
      · exact hacc
    · split
      · rename_i hb
        split
        · exact hacc
        · exact addBound_below hacc (hlower _ hb)
      · exact hacc
    · exact hacc

/-- **Adding a fact whose names are below `next` keeps every stored fact's
names below it** (`Store.add`): its form in the store names its names or a
stored link's value (`lowerAtom_names`), a length fact's linear facts name its
two names, and a new read link re-lowers existing facts on its cell
(`relowerCell_below`). -/
theorem add_below {s : Store} {a : Atom} {next : Nat} (hs : FactsBelow s next) (ha : ∀ x ∈ a.names, x < next) :
    FactsBelow (s.add a) next := by
  have hc : ∀ x ∈ (s.lowerAtom a).canon.names, x < next := by
    rw [canon_names]
    intro x hx
    rcases lowerAtom_names x hx with hx | ⟨g, hg, rfl⟩
    · exact ha x hx
    · exact hs _ hg _ (by simp [Atom.names])
  unfold Store.add
  dsimp only
  split
  · exact hs
  · have hbel : FactsBelow ((match (s.lowerAtom a).canon with
      | .index ⟨f@(.length _ _), c, neg⟩ => (HeapKnowledge.atomLinear f).foldl (fun (s : Store) F =>
          s.addBound (.index ⟨.linear F, c, neg⟩)) s
      | _ => s).addBound (s.lowerAtom a).canon) next := by
      refine addBound_below ?_ hc
      split
      · rename_i _ x n c neg heq
        rw [heq] at hc
        have hx : ∀ F ∈ HeapKnowledge.atomLinear (.length x n), ∀ y ∈ (Atom.index ⟨.linear F, c, neg⟩).names, y < next := by
          intro F hF y hy
          simp only [HeapKnowledge.atomLinear, List.mem_cons, List.mem_nil_iff, or_false] at hF
          apply hc
          have hy' : y = x ∨ y = n ∨ c = some y := by
            rcases hF with rfl | rfl <;>
              simp [Atom.names, HeapKnowledge.IndexFact.slots, Linear.Fact.vars, HeapKnowledge.Term.slots,
                HeapKnowledge.Term.length, HeapKnowledge.Term.value] at hy <;>
              rcases hy with h | h | h <;> simp [h]
          rcases hy' with rfl | rfl | h <;> simp_all [Atom.names, HeapKnowledge.IndexFact.slots]
        exact foldl_addBound_below _ _ hs hx
      · exact hs
    split
    · split
      · exact relowerCell_below hbel _
      · exact hbel
    · exact hbel

end Verification.TolerantFrames
