module

public import Verification.Model.Denotational.Reach.Confinement
public import Verification.Model.Denotational.Reach.EntryConfined
public import Verification.Verifier.Facts.HeapKnowledge
public import Verification.Verifier.Facts.Survival
public import Verification.Verifier.Facts.SeparationEvidence

@[expose] public section

namespace Verification.Confinement
open Verification Footprints HeapObservations
open Verification.TolerantFrames.Reach

/-- One expansion step of caller reach-pairs along `k.links` (aliases and
field reads, required or optional) and `k.indices` (`same`, `fieldRead`,
null/undefined-guarded `fieldRead`, non-`undefined` `element`). -/
def reachPairStep (k : HeapKnowledge.Knowledge)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) :
    List (Nat × List CallEffects.AccPath × List String) :=
  let gtags := HeapKnowledge.guardTags k
  let fromLinks := pairs.flatMap fun (s, acc, a) =>
    k.links.filterMap fun g =>
      if g.alias && g.cell == s then some (g.value, acc, a)
      else if g.alias && g.value == s then some (g.cell, acc, a)
      else if !g.alias && g.cell == s then
        match g.field with
        | .str f => if f != "[*]" && accStepAllowed acc a f then some (g.value, acc, a ++ [f]) else none
        | .sym _ => none
      else none
  let fromIndices := pairs.flatMap fun (s, acc, a) =>
    k.indices.filterMap fun atom =>
      if atom.cond.isSome then none
      else match atom.fact with
      | .same x y =>
        if x == s then some (y, acc, a)
        else if y == s then some (x, acc, a)
        else none
      | .fieldRead v o f =>
        if o == s && f != "[*]" && accStepAllowed acc a f then some (v, acc, a ++ [f]) else none
      | .guarded v [] t (.fieldRead v' o f) =>
        if v == v' && (t == .null || t == .undef) && o == s && f != "[*]" && accStepAllowed acc a f then
          some (v, acc, a ++ [f])
        else none
      | .element v arr _ =>
        if arr == s && gtags v [] .notUndef && accStepAllowed acc a "[*]" then some (v, acc, a ++ ["[*]"]) else none
      | _ => none
  (pairs ++ fromLinks ++ fromIndices).eraseDups

/-- Iterate `reachPairStep` for up to `fuel` rounds, stopping at a fixed point. -/
def reachPairsLoop (k : HeapKnowledge.Knowledge) :
    Nat → List (Nat × List CallEffects.AccPath × List String) →
    List (Nat × List CallEffects.AccPath × List String)
  | 0, pairs => pairs
  | fuel + 1, pairs =>
    let next := reachPairStep k pairs
    if next.length == pairs.length then pairs else reachPairsLoop k fuel next

/-- All caller `(slot, acc, path)` triples reachable from `roots` through
`k.links` and `k.indices` (up to 6 steps of aliasing / field-read / element
destructuring). -/
def knowledgeReachPairs (roots : List (Nat × List CallEffects.AccPath)) (k : HeapKnowledge.Knowledge) :
    List (Nat × List CallEffects.AccPath × List String) :=
  if roots.isEmpty then []
  else reachPairsLoop k 6 (roots.map fun (x, acc) => (x, acc, []))

private theorem reachPairStep_sound {ε : HeapKnowledge.EntryState}
    {roots : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {pairs : List (Nat × List CallEffects.AccPath × List String)}
    {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h)
    (hp : ∀ s acc a, (s, acc, a) ∈ pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a) :
    ∀ s acc a, (s, acc, a) ∈ reachPairStep k pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
  intro s acc a hm
  unfold reachPairStep at hm
  have hm' := List.mem_eraseDups.mp hm
  simp only [List.mem_append] at hm'
  rcases hm' with (hm' | hm') | hm'
  · exact hp s acc a hm'
  · obtain ⟨⟨s0, acc0, a0⟩, hp0, hl⟩ := List.mem_flatMap.mp hm'
    obtain ⟨g, hg, hres⟩ := List.mem_filterMap.mp hl
    have hp_s0 := hp s0 acc0 a0 hp0
    have hlink := hk.2.2.1 g hg
    dsimp only at hres
    split at hres
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl⟩ := hres
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hal, rfl⟩ := hc
      simp only [hal, ite_true] at hlink
      exact hlink ▸ hp_s0
    · split at hres
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hal, rfl⟩ := hc
        simp only [hal, ite_true] at hlink
        exact hlink.symm ▸ hp_s0
      · split at hres
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          obtain ⟨hnal, rfl⟩ := hc
          cases hgf : g.field with
          | sym _ => rw [hgf] at hres; cases hres
          | str f =>
            rw [hgf] at hres
            dsimp only at hres
            split at hres
            · rename_i hne
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, bne_iff_ne] at hne
              have hne' : (f == "[*]") = false := beq_false_of_ne hne.1
              simp only [hnal, Bool.false_eq_true, ite_false, hgf] at hlink
              by_cases hopt : g.optional = true
              · simp only [hopt, ite_true] at hlink
                obtain ⟨flds, cd, oid, hobj, hrg⟩ := hlink
                simp only [HeapFacts.ReadGave] at hrg
                cases hlk : flds.lookup (.str f) with
                | some l =>
                  rw [hlk] at hrg
                  rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                  · rw [hnul] at hobj; cases hobj
                  · rw [hundef] at hobj; cases hobj
                  · right; right
                    refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 f (ρ g.value)).mpr ⟨ρ g.cell, hrv, ?_⟩⟩
                    simp [CallEffects.stepVal, hne', hobj, Footprints.fieldsOf, hlk, hrg]
                | none =>
                  rw [hlk] at hrg
                  exact .inr (.inl hrg.2)
              · simp only [hopt] at hlink
                obtain ⟨flds, cd, oid, l, hobj, hlk, hval⟩ := hlink
                rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                · rw [hnul] at hobj; cases hobj
                · rw [hundef] at hobj; cases hobj
                · right; right
                  refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 f (ρ g.value)).mpr ⟨ρ g.cell, hrv, ?_⟩⟩
                  simp [CallEffects.stepVal, hne', hobj, Footprints.fieldsOf, hlk, hval]
            · cases hres
        · cases hres
  · obtain ⟨⟨s0, acc0, a0⟩, hp0, hi⟩ := List.mem_flatMap.mp hm'
    obtain ⟨atom, ha, hres⟩ := List.mem_filterMap.mp hi
    have hp_s0 := hp s0 acc0 a0 hp0
    dsimp only at hres
    split at hres
    · cases hres
    · rename_i hnone
      have hcnone : atom.cond = none := by
        cases hc : atom.cond with
        | none => rfl
        | some _ => simp [hc] at hnone
      have hfact := hk.2.2.2.2.2 atom ha (fun b hb => by rw [hcnone] at hb; cases hb)
      cases hfa : atom.fact with
      | same x y =>
        rw [hfa] at hres hfact
        dsimp only at hres
        simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
        split at hres
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          have hx' : x = s0 := by simpa using hx
          subst hx'
          exact hfact ▸ hp_s0
        · split at hres
          · rename_i hy
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl⟩ := hres
            have hy' : y = s0 := by simpa using hy
            subst hy'
            exact hfact.symm ▸ hp_s0
          · cases hres
      | fieldRead v o f =>
        rw [hfa] at hres hfact
        dsimp only at hres
        split at hres
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          obtain ⟨⟨rfl, hne⟩, _⟩ := hc
          simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
          rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
          · rw [hnul] at hfact; simp [HeapKnowledge.readPath] at hfact
          · rw [hundef] at hfact; simp [HeapKnowledge.readPath] at hfact
          · right; right
            exact ⟨root, hroot, (CallEffects.reachVals_append h (ρ root) a0 [f] (ρ v)).mpr
              ⟨ρ o, hrv, CallEffects.readPath_mem_reachVals h (by simp [hne.symm]) hfact⟩⟩
        · cases hres
      | guarded v gp gt B =>
        cases gp with
        | cons _ _ => rw [hfa] at hres; simp at hres
        | nil =>
          cases B with
          | fieldRead v' o f =>
            rw [hfa] at hres hfact
            dsimp only at hres
            split at hres
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
              obtain ⟨⟨⟨⟨rfl, htag⟩, rfl⟩, hne⟩, _⟩ := hc
              simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.readGuard,
                Option.some.injEq, exists_eq_left'] at hfact
              rcases hfact with hgh | hfr
              · rcases htag with rfl | rfl
                · exact .inl hgh
                · exact .inr (.inl hgh)
              · rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                · rw [hnul] at hfr; simp [HeapKnowledge.readPath] at hfr
                · rw [hundef] at hfr; simp [HeapKnowledge.readPath] at hfr
                · right; right
                  exact ⟨root, hroot, (CallEffects.reachVals_append h (ρ root) a0 [f] (ρ v)).mpr
                    ⟨ρ o, hrv, CallEffects.readPath_mem_reachVals h (by simp [hne.symm]) hfr⟩⟩
            · cases hres
          | _ => rw [hfa] at hres; simp at hres
      | element v arr idx =>
        rw [hfa] at hres hfact
        dsimp only at hres
        split at hres
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, hnu⟩, _⟩ := hc
          have hnotu : ρ v ≠ .undef := by
            have htag := HeapKnowledge.guardTags_sound hk v [] .notUndef hnu
            simpa [HeapKnowledge.GuardTag.holds, HeapKnowledge.readGuard] using htag
          simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
          obtain ⟨st, ls, idx', hsp, hls, _, hlt, hsome, hnone'⟩ := hfact
          rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
          · rw [hnul] at hsp; simp [HeapKnowledge.elementsOf] at hsp
          · rw [hundef] at hsp; simp [HeapKnowledge.elementsOf] at hsp
          · cases hl : ls[idx']? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
            | some o =>
              cases o with
              | none => exact absurd (hnone' hl) hnotu
              | some l =>
                have hv := hsome l hl
                right; right
                refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 "[*]" (ρ v)).mpr ⟨ρ arr, hrv, ?_⟩⟩
                simp only [CallEffects.stepVal, beq_self_eq_true, ite_true, List.mem_filterMap]
                refine ⟨some l, ?_, by simpa using hv⟩
                exact Footprints.elementsOf_entries_sub hsp (by simp [Footprints.entriesAt, hls, List.mem_of_getElem? hl])
        · cases hres
      | _ => rw [hfa] at hres; simp at hres

theorem knowledgeReachPairs_sound {ε : HeapKnowledge.EntryState}
    {roots : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) :
    ∀ s acc a, (s, acc, a) ∈ knowledgeReachPairs roots k →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
  have hloop : ∀ fuel pairs,
      (∀ s acc a, (s, acc, a) ∈ pairs →
        ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a) →
      ∀ s acc a, (s, acc, a) ∈ reachPairsLoop k fuel pairs →
        ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
    intro fuel
    induction fuel with
    | zero => intro pairs hp; exact hp
    | succ fuel ih =>
      intro pairs hp s acc a hm
      simp only [reachPairsLoop] at hm
      split at hm
      · exact hp s acc a hm
      · exact ih _ (reachPairStep_sound hk hp) s acc a hm
  intro s acc a hm
  unfold knowledgeReachPairs at hm
  split at hm
  · cases hm
  · apply hloop 6 (roots.map fun (x, acc) => (x, acc, [])) _ s acc a hm
    intro s' acc' a' hm'
    simp only [List.mem_map] at hm'
    obtain ⟨⟨x, acc''⟩, hx, heq⟩ := hm'
    cases heq
    exact .inr (.inr ⟨x, hx, by simp [CallEffects.reachVals]⟩)

private theorem inReachPairs_mem_orNull {ρ : Env} {h : Heap}
    {pairs : List (Nat × List CallEffects.AccPath × List String)}
    {P : Nat → List CallEffects.AccPath → Prop}
    (hpairs : ∀ s acc a, (s, acc, a) ∈ pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, P root acc ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a)
    {r : Region} (hir : CallEffects.inReachPairs pairs r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    ∃ root acc, P root acc ∧ CallEffects.reachMem acc ρ h root l = true := by
  let nonNullPairs := pairs.filter fun p => !(ρ p.1 == .nul || ρ p.1 == .undef)
  have hnn : ∀ s acc a, (s, acc, a) ∈ nonNullPairs →
      ∃ root, P root acc ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
    intro s acc a hmem
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm2
    rcases hpairs s acc a hm1 with h1 | h2 | h3
    · exact absurd h1 hm2.1
    · exact absurd h2 hm2.2
    · exact h3
  have hroot_nn : ∀ s, (ρ s = .nul ∨ ρ s = .undef) →
      (match r with
       | .field x _ | .path x _ _ | .spine x _ | .cells x | .pathCells x _ | .elemSpines x _ => x = s
       | _ => False) → False := by
    intro s hnu hxeq
    have hread_empty : ∀ p v, HeapKnowledge.readPath h (ρ s) p = some v → (p = [] ∧ v = ρ s) := by
      intro p v hrp
      cases p with
      | nil => simp [HeapKnowledge.readPath] at hrp; exact ⟨rfl, hrp.symm⟩
      | cons f rest =>
        rcases hnu with h1 | h1 <;> simp [HeapKnowledge.readPath, h1] at hrp
    cases r with
    | field x k =>
      subst hxeq
      rcases hnu with h1 | h1 <;> simp [Region.mem, fieldsOf, h1] at hm
    | path x p k =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [fieldsOf, h1] at hm
    | spine x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [HeapKnowledge.elementsOf, h1] at hm
    | cells x =>
      subst hxeq
      rcases hnu with h1 | h1 <;> simp [Region.mem, spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | pathCells x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | elemSpines x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | _ => exact hxeq
  have hir' : CallEffects.inReachPairs nonNullPairs r = true := by
    cases r with
    | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields =>
      simp [CallEffects.inReachPairs] at hir
    | field x k =>
      simp only [CallEffects.inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨(s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | path x p k =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | spine x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | cells x =>
      simp only [CallEffects.inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨(s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | pathCells x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | elemSpines x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
  exact CallEffects.inReachPairs_mem hnn hir' hm

/-- Whether concrete region `r` reads only direct fields/spines of a slot/path
`(x, p)` in `directPub` (whose value at `s.h` is `DirectOldPublic W₀ h₀`, so
every location `r` selects is `OldPublic W₀ h₀` — disjoint from `.modState` and
every `localRegion`, even when `OldPublicClosed` no longer holds). -/
def directPublicRegion (directPub : List (Nat × List String)) : Region → Bool
  | .field x _ | .fields x => directPub.contains (x, [])
  | .path x p _ | .pathFields x p | .spine x p => directPub.contains (x, p)
  | _ => false

/-- Whether concrete region `r` reads only the array spine of a slot `x` in
`pubSpines` (whose array spine has `owner = none`, a monotone world property
preserved across all steps, so every location `r` selects is disjoint from
`.modState`). -/
def publicSpinesRegion (pubSpines : List Nat) : Region → Bool
  | .spine x [] => pubSpines.contains x
  | .field x k | .path x [] k => k == arraySpineKey && pubSpines.contains x
  | _ => false

/-- Whether `sp` bounds every location in concrete region `r` within change `δ`,
either because `r` lies inside a kept reach region (`inReachPairs`, where `.keep ≤ δ`),
or because every entry of `sp` exceeding `δ` is disjoint from `r` (including `.modState`
and local-confined `.base r'` when `r` is rooted at a slot with `publicSlot x = true`
or selected by `directPublicRegion directPub`, `.modState` when `r` is selected by
`noConfined` or `publicSpinesRegion pubSpines`, and `.base r'` separated from `r` by
`q`) and either `sp.dflt ≤ δ` or some entry of `sp` within `δ` covers `r`. -/
def specBoundsRegion (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (r : Region) (δ : Change)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := [])
    (pubSpines : List Nat := [])
    (keptPairs : List (Nat × List CallEffects.AccPath × List String) := []) : Bool :=
  let pubReg := (regionRootOf r).any publicSlot || directPublicRegion directPub r ||
    CallEffects.inReachPairs keptPairs r
  let ncReg := (regionRootOf r).any (fun x => noConfined.contains x) ||
    publicSpinesRegion pubSpines r
  CallEffects.inReachPairs pairs r ||
  ((sp.entries.all fun (R', c') =>
      c'.le δ || R'.disjointBase r ||
      (R' == .modState && (pubReg || ncReg)) ||
      (match R' with
       | .base r' =>
         (localRegion localOwned localOwnedArr localFresh r' && pubReg) ||
         q.disjoint r r'
       | _ => false)) &&
    (sp.dflt.le δ || sp.entries.any fun (R, c) => c.le δ && (CallEffects.EffectRegion.base r).sub R))

/-- Whether `sp` keeps every location in concrete region `r` unchanged. -/
def specKeepsRegion (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (r : Region)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := [])
    (pubSpines : List Nat := [])
    (keptPairs : List (Nat × List CallEffects.AccPath × List String) := []) : Bool :=
  specBoundsRegion sp pairs r .keep publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptPairs

/-- The root slot of any slot-rooted concrete `Region` (including `.viewBuffer`). -/
def regionSlotOf : Region → Option Nat
  | .field x _ | .fields x | .cells x
  | .path x _ _ | .pathFields x _ | .pathCells x _
  | .spine x _ | .elemSpines x _ | .viewBuffer x _ => some x
  | .cls _ | .allFields | .all => none

/-- Replace the root slot of a slot-rooted concrete `Region` with `y`. -/
def regionWithRoot (r : Region) (y : Nat) : Region :=
  match r with
  | .field _ k => .field y k
  | .fields _ => .fields y
  | .cells _ => .cells y
  | .path _ p k => .path y p k
  | .pathFields _ p => .pathFields y p
  | .pathCells _ p => .pathCells y p
  | .spine _ p => .spine y p
  | .elemSpines _ p => .elemSpines y p
  | .viewBuffer _ p => .viewBuffer y p
  | .cls s => .cls s
  | .allFields => .allFields
  | .all => .all

theorem regionWithRoot_mem {r : Region} {x y : Nat} {ρ : Env} {h : Heap} {l : Nat}
    (hr : regionSlotOf r = some x) (heq : ρ y = ρ x) :
    (regionWithRoot r y).mem ρ h l = r.mem ρ h l := by
  cases r <;> simp only [regionSlotOf, Option.some.injEq] at hr <;> subst_vars <;>
    simp [regionWithRoot, Region.mem, heq]

/-- Direct slot aliases of `x` recorded in `k.links` (`alias = true`). -/
def knowledgeAliases (k : HeapKnowledge.Knowledge) (x : Nat) : List Nat :=
  (k.links.filterMap fun g =>
    if g.alias && g.cell == x then some g.value
    else if g.alias && g.value == x then some g.cell
    else none).eraseDups

theorem knowledgeAliases_sound {ε : HeapKnowledge.EntryState} {k : HeapKnowledge.Knowledge}
    {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) {x y : Nat}
    (hy : y ∈ knowledgeAliases k x) : ρ y = ρ x := by
  unfold knowledgeAliases at hy
  have hm := List.mem_eraseDups.mp hy
  obtain ⟨g, hg, hres⟩ := List.mem_filterMap.mp hm
  have hlink := hk.2.2.1 g hg
  split at hres
  · rename_i hc
    simp only [Option.some.injEq] at hres; subst hres
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hal, rfl⟩ := hc
    simp only [hal, ite_true] at hlink
    exact hlink.symm
  · split at hres
    · rename_i hc
      simp only [Option.some.injEq] at hres; subst hres
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hal, rfl⟩ := hc
      simp only [hal, ite_true] at hlink
      exact hlink
    · cases hres

/-- Check one `(r, δ)` entry against `sp` using precomputed `pairs` and `k.links` aliases. -/
def specBoundsEntry (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (k : HeapKnowledge.Knowledge)
    (r : Region) (δ : Change)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := [])
    (pubSpines : List Nat := [])
    (keptPairs : List (Nat × List CallEffects.AccPath × List String) := []) : Bool :=
  specBoundsRegion sp pairs r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptPairs ||
  match regionSlotOf r with
  | some x =>
    (knowledgeAliases k x).any fun y =>
      specBoundsRegion sp pairs (regionWithRoot r y) δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptPairs
  | none => false

def specKeepsFootprintWithPairs (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String))
    (k : HeapKnowledge.Knowledge) (S : Footprint)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := [])
    (pubSpines : List Nat := [])
    (keptPairs : List (Nat × List CallEffects.AccPath × List String) := []) : Bool :=
  S.all fun (r, δ) =>
    specBoundsEntry sp pairs k r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptPairs

/-- Whether `sp` bounds every entry `(r, δ)` of support `S` within `δ`
(checking `r` as well as any slot-alias restatement of `r`'s root in `k`). -/
def specKeepsFootprint (sp : CallEffects.EffectSpec) (k : HeapKnowledge.Knowledge) (S : Footprint)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := [])
    (pubSpines : List Nat := [])
    (keptReaches : List (Nat × List CallEffects.AccPath) := []) : Bool :=
  let pairs := knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k
  let keptPairs := knowledgeReachPairs keptReaches k
  specKeepsFootprintWithPairs sp pairs k S publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptPairs

theorem specKeptReaches_bnd_gen {sp : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds}
    {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {x : Nat} {acc : List CallEffects.AccPath}
    (hwf : sp.wf = true) (hm : (x, acc) ∈ specKeptReaches sp publicSlot localOwned localOwnedArr localFresh)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc : ∀ x acc r' l, publicSlot x = true → localRegion localOwned localOwnedArr localFresh r' = true →
      l < h.length → CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    {l : Nat} (hlt : l < h.length) (hl : CallEffects.reachMem acc ρ h x l = true) :
    sp.bnd wp ρ h l = .keep := by
  simp only [specKeptReaches, List.mem_filterMap] at hm
  obtain ⟨⟨R, c⟩, hmem, hres⟩ := hm
  cases R with
  | base _ | modState | fields => simp at hres
  | reach x' acc' =>
    simp only at hres
    split at hres
    · rename_i hcond
      cases hres
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hcond
      obtain ⟨rfl, hdisj⟩ := hcond
      have hwfR : (CallEffects.EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hwf _ hmem
      have hcovMem : Change.keep ∈ sp.cov wp ρ h l :=
        List.mem_map.mpr ⟨(.reach x acc, .keep), List.mem_filter.mpr ⟨hmem, hl⟩, rfl⟩
      have hallKeep : ∀ c' ∈ sp.cov wp ρ h l, c' = .keep := by
        intro c' hc'
        obtain ⟨⟨R', c''⟩, he', rfl⟩ := List.mem_map.mp hc'
        obtain ⟨heS, hm'⟩ := List.mem_filter.mp he'
        rcases hdisj (R', c'') heS with ((hk | hd) | ⟨rfl, hpx⟩) | hloc
        · exact hk
        · exact False.elim (CallEffects.EffectRegion.disjoint_sound hok hρ hρ hwp
            (List.all_eq_true.mp hwf (R', c'') heS) hwfR hd hlt hm' hl)
        · simp only [CallEffects.EffectRegion.mem, hdisj_mod x acc l hpx hlt hl] at hm'
          cases hm'
        · cases R' with
          | base r' =>
            simp only [Bool.and_eq_true] at hloc
            have hfalse := hdisj_loc x acc r' l hloc.2 hloc.1 hlt hl
            simp only [CallEffects.EffectRegion.mem, hfalse] at hm'
            cases hm'
          | reach _ _ | modState | fields => simp at hloc
      unfold CallEffects.EffectSpec.bnd
      cases hcs : sp.cov wp ρ h l with
      | nil => rw [hcs] at hcovMem; cases hcovMem
      | cons c1 cs1 =>
        dsimp only
        have hmax : CallEffects.maxChanges (c1 :: cs1) ∈ sp.cov wp ρ h l := by
          rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
        exact hallKeep _ hmax
    · cases hres

theorem specBoundsRegion_bnd_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined pubSpines : List Nat}
    {keptReaches : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {r : Region} {δ : Change}
    (hwf : sp.wf = true)
    (hk_reg : specBoundsRegion sp (knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k)
      r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines (knowledgeReachPairs keptReaches k) = true)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_pspines : ∀ r l, publicSpinesRegion pubSpines r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    {l : Nat} (hl : l < h.length) (hm : r.mem ρ h l = true)
    (hdisj_mod_kept : ∀ x acc l, (x, acc) ∈ keptReaches → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_kept : ∀ x acc r' l, (x, acc) ∈ keptReaches →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false) :
    (sp.bnd wp ρ h l).le δ = true := by
  simp only [specBoundsRegion, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hk_reg
  have hcov_le :
      (∀ x ∈ sp.entries, ((x.2.le δ = true ∨ x.1.disjointBase r = true) ∨
        (x.1 = .modState ∧ ((((regionRootOf r).any publicSlot = true ∨ directPublicRegion directPub r = true) ∨
            CallEffects.inReachPairs (knowledgeReachPairs keptReaches k) r = true) ∨
          ((regionRootOf r).any (fun x => noConfined.contains x) = true ∨
            publicSpinesRegion pubSpines r = true)))) ∨
        (match x.1 with
         | .base r' =>
           (localRegion localOwned localOwnedArr localFresh r' &&
             ((regionRootOf r).any publicSlot || directPublicRegion directPub r ||
               CallEffects.inReachPairs (knowledgeReachPairs keptReaches k) r)) ||
           q.disjoint r r'
         | _ => false) = true) →
      ∀ c' ∈ sp.cov wp ρ h l, c'.le δ = true := by
    intro hdisj c' hc'
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
    obtain ⟨⟨R', c''⟩, ⟨hmem', hrm'⟩, rfl⟩ := hc'
    rcases hdisj (R', c'') hmem' with ((hk' | hd') | ⟨rfl, hroot⟩) | hloc
    · exact hk'
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c'') hmem'
      exact False.elim (CallEffects.EffectRegion.disjointBase_sound hok hρ hρ hwp hwf' hd' hl hm hrm')
    · rcases hroot with ((hroot | hdpub) | hkr) | (hnc | hps)
      · cases hr0 : regionRootOf r with
        | none => rw [hr0] at hroot; cases hroot
        | some x =>
          rw [hr0] at hroot
          simp only [CallEffects.EffectRegion.mem, hdisj_mod_reg x r l hroot hr0 hl hm] at hrm'
          cases hrm'
      · simp only [CallEffects.EffectRegion.mem, hdisj_mod_dreg r l hdpub hl hm] at hrm'
        cases hrm'
      · obtain ⟨root, acc, hroot, hrm_k⟩ := inReachPairs_mem_orNull (knowledgeReachPairs_sound hk) hkr hm
        simp only [CallEffects.EffectRegion.mem, hdisj_mod_kept root acc l hroot hl hrm_k] at hrm'
        cases hrm'
      · cases hr0 : regionRootOf r with
        | none => rw [hr0] at hnc; cases hnc
        | some x =>
          rw [hr0] at hnc
          simp only [CallEffects.EffectRegion.mem, hdisj_mod_nc x r l hnc hr0 hl hm] at hrm'
          cases hrm'
      · simp only [CallEffects.EffectRegion.mem, hdisj_mod_pspines r l hps hl hm] at hrm'
        cases hrm'
    · cases R' with
      | base r' =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hloc
        rcases hloc with ⟨hlocReg, (hpub | hdpub) | hkr⟩ | hdis
        · cases hr0 : regionRootOf r with
          | none => rw [hr0] at hpub; cases hpub
          | some x =>
            rw [hr0] at hpub
            have hfalse := hdisj_loc_reg x r r' l hpub hr0 hlocReg hl hm
            simp only [CallEffects.EffectRegion.mem, hfalse] at hrm'
            cases hrm'
        · have hfalse := hdisj_loc_dreg r r' l hdpub hlocReg hl hm
          simp only [CallEffects.EffectRegion.mem, hfalse] at hrm'
          cases hrm'
        · obtain ⟨root, acc, hroot, hrm_k⟩ := inReachPairs_mem_orNull (knowledgeReachPairs_sound hk) hkr hm
          have hfalse := hdisj_loc_kept root acc r' l hroot hlocReg hl hrm_k
          simp only [CallEffects.EffectRegion.mem, hfalse] at hrm'
          cases hrm'
        · exact False.elim (hq r r' l hl hdis hm hrm')
      | reach _ _ | modState | fields => simp at hloc
  rcases hk_reg with hir | ⟨hdisj, hdflt | ⟨⟨R, c⟩, hmem, hcle, hsub⟩⟩
  · obtain ⟨root, acc, hroot, hrm⟩ :=
      inReachPairs_mem_orNull (knowledgeReachPairs_sound hk) hir hm
    rw [specKeptReaches_bnd_gen hwf hroot hok hρ hwp hdisj_mod_reach hdisj_loc_reach hl hrm]
    simp [Change.le, Change.rank]
  · unfold CallEffects.EffectSpec.bnd
    cases hcov : sp.cov wp ρ h l with
    | nil => exact hdflt
    | cons c cs =>
      apply CallEffects.maxChanges_le_of_all
      intro c' hc'
      rw [← hcov] at hc'
      exact hcov_le hdisj c' hc'
  · have hRm : R.mem wp ρ h l = true :=
      CallEffects.EffectRegion.sub_sound (Footprints.intrinsicClasses_ok hok hρ) hsub hl hm
    have hcov_mem : c ∈ sp.cov wp ρ h l := by
      simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter]
      exact ⟨(R, c), ⟨hmem, hRm⟩, rfl⟩
    unfold CallEffects.EffectSpec.bnd
    cases hcov : sp.cov wp ρ h l with
    | nil => rw [hcov] at hcov_mem; cases hcov_mem
    | cons c1 cs1 =>
      apply CallEffects.maxChanges_le_of_all
      intro c' hc'
      rw [← hcov] at hc'
      exact hcov_le hdisj c' hc'

theorem specKeepsRegion_bnd_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined : List Nat}
    {k : HeapKnowledge.Knowledge} {r : Region}
    (hwf : sp.wf = true)
    (hk_reg : specKeepsRegion sp (knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k)
      r publicSlot localOwned localOwnedArr localFresh q directPub noConfined = true)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    {l : Nat} (hl : l < h.length) (hm : r.mem ρ h l = true) :
    sp.bnd wp ρ h l = .keep := by
  have hle := specBoundsRegion_bnd_gen (keptReaches := []) hwf hk_reg hk hok hρ hwp
    hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc
    (fun r _ h => by cases r with | spine _ p => cases p <;> simp [publicSpinesRegion] at h | path _ p _ => cases p <;> simp [publicSpinesRegion] at h | _ => simp [publicSpinesRegion] at h) hl hm
    (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  cases hb : sp.bnd wp ρ h l <;> simp [hb, Change.le, Change.rank] at hle ⊢

theorem specKeepsFootprint_supported_gen_kept {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined pubSpines : List Nat}
    {keptReaches : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {S : Footprint}
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h h' : Heap}
    (hwf : sp.wf = true)
    (hs : specKeepsFootprint sp k S publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines keptReaches = true)
    (hsp : sp.Holds wp ρ h h')
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_pspines : ∀ r l, publicSpinesRegion pubSpines r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_kept : ∀ x acc l, (x, acc) ∈ keptReaches → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_kept : ∀ x acc r' l, (x, acc) ∈ keptReaches →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false) :
    Footprints.Supported S ρ h h' := by
  intro ⟨r, δ⟩ he l v hm hv
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  have hr := List.all_eq_true.mp hs (r, δ) he
  simp only [specBoundsEntry, Bool.or_eq_true] at hr
  have hbnd : (sp.bnd wp ρ h l).le δ = true := by
    rcases hr with hr | hal
    · exact specBoundsRegion_bnd_gen hwf hr hk hok hρ hwp hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hdisj_mod_pspines hlt hm hdisj_mod_kept hdisj_loc_kept
    · cases hslot : regionSlotOf r with
      | none => rw [hslot] at hal; cases hal
      | some x =>
        rw [hslot] at hal
        obtain ⟨y, hy, hby⟩ := List.any_eq_true.mp hal
        have heq := knowledgeAliases_sound hk hy
        have hm' : (regionWithRoot r y).mem ρ h l = true := by
          rw [regionWithRoot_mem hslot heq]; exact hm
        exact specBoundsRegion_bnd_gen hwf hby hk hok hρ hwp hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hdisj_mod_pspines hlt hm' hdisj_mod_kept hdisj_loc_kept
  obtain ⟨v', hv', hch⟩ := hsp.2 l v hv
  exact ⟨v', hv', hch.mono hbnd⟩

theorem specKeepsFootprint_supported_gen_direct {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined pubSpines : List Nat}
    {k : HeapKnowledge.Knowledge} {S : Footprint}
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h h' : Heap}
    (hwf : sp.wf = true)
    (hs : specKeepsFootprint sp k S publicSlot localOwned localOwnedArr localFresh q directPub noConfined pubSpines = true)
    (hsp : sp.Holds wp ρ h h')
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_pspines : ∀ r l, publicSpinesRegion pubSpines r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false) :
    Footprints.Supported S ρ h h' :=
  specKeepsFootprint_supported_gen_kept (keptReaches := []) hwf hs hsp hk hok hρ hwp
    hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq
    hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hdisj_mod_pspines
    (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)

theorem specKeepsFootprint_supported_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {k : HeapKnowledge.Knowledge} {S : Footprint}
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h h' : Heap}
    (hwf : sp.wf = true)
    (hs : specKeepsFootprint sp k S publicSlot localOwned localOwnedArr localFresh q = true)
    (hsp : sp.Holds wp ρ h h')
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h) :
    Footprints.Supported S ρ h h' :=
  specKeepsFootprint_supported_gen_direct hwf hs hsp hk hok hρ hwp
    hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq
    (fun r _ h => by cases r <;> simp [directPublicRegion] at h)
    (fun r _ _ h => by cases r <;> simp [directPublicRegion] at h)
    (fun _ _ _ h => by simp at h)
    (fun r _ h => by cases r with | spine _ p => cases p <;> simp [publicSpinesRegion] at h | path _ p _ => cases p <;> simp [publicSpinesRegion] at h | _ => simp [publicSpinesRegion] at h)

/-- Whether region `r` is rooted at a slot `< width` outside `holders`, so
under `ClosedOut` and `HoldersCoverB` every location it selects lies outside `Priv`. -/
def outsideRegion (width : Nat) (holders : List Nat) : Region → Bool
  | .field x _ | .path x _ _ | .spine x _ | .cells x | .pathCells x _ | .elemSpines x _ =>
      x < width && !holders.contains x
  | .fields _ | .pathFields _ _ | .cls _ | .allFields | .all | .viewBuffer _ _ => false

/-- A frame support specification kept at a framed node: either an explicit
`.keep` footprint (e.g. `confinedFootprint` of owned slots), every region
rooted at a slot `< width` outside `holders`, or a closed `EffectSpec` with
public (non-confined, entry-old) slots, locally confined slots, direct-public
paths, dynamically closed-public (`noConfined`) slots, and public-spine
(`pubSpines`) array slots. -/
inductive FrameSpec where
  | footprint (S : Footprint)
  | outside (width : Nat) (holders : List Nat)
  | modSpec (sp : CallEffects.EffectSpec) (pub : List Nat)
      (localOwned : List Nat := []) (localOwnedArr : List Nat := []) (localFresh : List Nat := [])
      (directPub : List (Nat × List String) := [])
      (noConfined : List Nat := [])
      (pubSpines : List Nat := [])
      (keptReaches : List (Nat × List CallEffects.AccPath) := [])
  deriving DecidableEq, Repr

/-- Whether a frame specification covers every entry of a fact's support `T`
given the step's entry knowledge `k` and separation query `q`. -/
def FrameSpec.coversIn (k : HeapKnowledge.Knowledge) (q : SepQuery := .empty) : FrameSpec → Footprint → Bool
  | .footprint S, T => T.all (entryCoveredBy S)
  | .outside width holders, T => T.all (fun e => outsideRegion width holders e.1)
  | .modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches, T =>
      specKeepsFootprint sp k T (fun x => pub.contains x) owned ownedArr fresh q dpub nc pspines keptReaches

/-- Semantic validity of a frame specification from `h` to `h'` at `ρ` under
knowledge `k`. -/
def FrameSpec.SupportedIn (k : HeapKnowledge.Knowledge) (ρ : Env) (h h' : Heap) : FrameSpec → Prop
  | .footprint S => Footprints.Supported S ρ h h'
  | .outside width holders =>
      ∀ T, T.all (fun e => outsideRegion width holders e.1) = true → Footprints.Supported T ρ h h'
  | .modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches =>
      ∀ (q : SepQuery), q.Sound ρ h →
        ∀ T, specKeepsFootprint sp k T (fun x => pub.contains x) owned ownedArr fresh q dpub nc pspines keptReaches = true →
          Footprints.Supported T ρ h h'

/-- Knowledge-independent validity of a frame specification from `h` to `h'` at `ρ`. -/
def FrameSpec.Supported (ρ : Env) (h h' : Heap) (spec : FrameSpec) : Prop :=
  ∀ k, spec.SupportedIn k ρ h h'

theorem FrameSpec.coversIn_supported {spec : FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {T : Footprint} {ρ : Env} {h h' : Heap}
    (hS : spec.SupportedIn k ρ h h') (hc : spec.coversIn k q T = true)
    (hq : q.Sound ρ h) : Footprints.Supported T ρ h h' := by
  cases spec with
  | footprint S => exact entryCoveredBy_supported hS hc
  | outside width holders => exact hS T hc
  | modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches => exact hS q hq T hc

/-- Whether a single frame specification covers one support entry `(r, δ)` given `k` and `q`. -/
def FrameSpec.coversEntryIn (k : HeapKnowledge.Knowledge) (e : Region × Change) (q : SepQuery := .empty) : FrameSpec → Bool
  | .footprint S => entryCoveredBy S e
  | .outside width holders => outsideRegion width holders e.1
  | .modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches =>
      specKeepsFootprint sp k [e] (fun x => pub.contains x) owned ownedArr fresh q dpub nc pspines keptReaches

/-- **Rule Meet**: a list of frame specifications covers a footprint `T` when
each entry `(r, δ) ∈ T` is covered by at least one spec in `Ss` (so e.g.
`c.i < xs.length` can keep `c.i` via local confinement and `xs.length` via a
callback effect bound). -/
def FrameSpec.coversUnion (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge) (T : Footprint)
    (q : SepQuery := .empty) : Bool :=
  T.all fun e => Ss.any fun S => S.coversEntryIn k e q

/-- Precompute `(S, knowledgeReachPairs ...)` once per `.modSpec` entry in `Ss`
against `k`, reusable across multiple separation queries `q`. -/
def FrameSpec.compilePairs (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge) :
    List (FrameSpec × List (Nat × List CallEffects.AccPath × List String)) :=
  Ss.map fun S =>
    match S with
    | .modSpec sp pub owned ownedArr fresh _ _ _ _ =>
      (S, knowledgeReachPairs (specKeptReaches sp (fun x => pub.contains x) owned ownedArr fresh) k)
    | _ => (S, [])

/-- Check footprint `T` against precompiled `(S, pairs)` entries under separation query `q`. -/
def FrameSpec.coversCompiled
    (compiled : List (FrameSpec × List (Nat × List CallEffects.AccPath × List String)))
    (k : HeapKnowledge.Knowledge) (q : SepQuery := .empty) (T : Footprint) : Bool :=
  T.all fun e => compiled.any fun (S, pairs) =>
    match S with
    | .footprint F => entryCoveredBy F e
    | .outside width holders => outsideRegion width holders e.1
    | .modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches =>
      specBoundsEntry sp pairs k e.1 e.2 (fun x => pub.contains x) owned ownedArr fresh q dpub nc pspines (knowledgeReachPairs keptReaches k)

/-- Precompile `Ss` against `k` once (computing `knowledgeReachPairs` once per
`.modSpec` entry) for checking many footprints against the same `(Ss, k)`. -/
def FrameSpec.compileFor (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge)
    (q : SepQuery := .empty) : Footprint → Bool :=
  let compiled := FrameSpec.compilePairs Ss k
  FrameSpec.coversCompiled compiled k q

theorem FrameSpec.coversCompiled_compilePairs_eq (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge)
    (q : SepQuery := .empty) (T : Footprint) :
    FrameSpec.coversCompiled (FrameSpec.compilePairs Ss k) k q T = FrameSpec.coversUnion Ss k T q := by
  simp only [FrameSpec.coversCompiled, FrameSpec.compilePairs, FrameSpec.coversUnion, List.any_map]
  congr 1; funext e; congr 1; funext S
  cases S with
  | footprint F => rfl
  | outside width holders => rfl
  | modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches =>
    simp [FrameSpec.coversEntryIn, specKeepsFootprint, specKeepsFootprintWithPairs, Function.comp]

theorem FrameSpec.compileFor_eq (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge)
    (q : SepQuery := .empty) (T : Footprint) :
    FrameSpec.compileFor Ss k q T = FrameSpec.coversUnion Ss k T q :=
  FrameSpec.coversCompiled_compilePairs_eq Ss k q T

theorem FrameSpec.coversEntryIn_supported {spec : FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {e : Region × Change} {ρ : Env} {h h' : Heap}
    (hS : spec.SupportedIn k ρ h h') (hc : spec.coversEntryIn k e q = true)
    (hq : q.Sound ρ h) :
    Footprints.Supported [e] ρ h h' := by
  cases spec with
  | footprint S => exact entryCoveredBy_supported hS (by simpa [FrameSpec.coversEntryIn] using hc)
  | outside width holders => exact hS [e] (by simpa [FrameSpec.coversEntryIn] using hc)
  | modSpec sp pub owned ownedArr fresh dpub nc pspines keptReaches => exact hS q hq [e] hc

theorem FrameSpec.coversUnion_supported {Ss : List FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {T : Footprint} {ρ : Env} {h h' : Heap}
    (hS : ∀ S ∈ Ss, S.SupportedIn k ρ h h') (hc : FrameSpec.coversUnion Ss k T q = true)
    (hq : q.Sound ρ h) :
    Footprints.Supported T ρ h h' := by
  intro e he l v hm hv
  obtain ⟨S, hSm, hce⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc e he)
  exact FrameSpec.coversEntryIn_supported (hS S hSm) hce hq e (List.mem_singleton_self _) l v hm hv

private theorem noPriv_lookup {Priv : Nat → Prop} {u : Val} {k : PropKey} {loc : Nat}
    (hu : NoPriv Priv u) (hl : (fieldsOf u).lookup k = some loc) : ¬ Priv loc :=
  hu.of_next (a := .key k) hl

private theorem noPriv_elementsOf {Priv : Nat → Prop} {u : Val} {loc : Nat}
    (hu : NoPriv Priv u) (he : HeapKnowledge.elementsOf u = some loc) : ¬ Priv loc := by
  cases u with
  | objAt fs c oid =>
    simp only [HeapKnowledge.elementsOf] at he
    cases hl : fs.lookup arraySpineKey with
    | some l =>
      rw [hl] at he; cases he
      exact hu.of_next (a := .key arraySpineKey) hl
    | none =>
      rw [hl] at he
      cases c <;> simp at he
      subst he
      exact hu.of_next (a := .view) rfl
  | _ => simp [HeapKnowledge.elementsOf] at he

private theorem noPriv_readPath {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv) :
    ∀ {p : List String} {u w : Val}, NoPriv Priv u → HeapKnowledge.readPath h u p = some w → NoPriv Priv w
  | [], _, _, hu, hr => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; subst hr; exact hu
  | f :: q, u, w, hu, hr => by
    cases u with
    | objAt fs c oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hl : fs.lookup (.str f) with
      | none => rw [hl] at hr; cases hr
      | some l =>
        simp only [hl] at hr
        cases hv : h[l]? with
        | none => simp only [hv] at hr; cases hr
        | some v =>
          simp only [hv] at hr
          have hnp : ¬ Priv l := hu.of_next (a := .key (.str f)) hl
          have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
          exact noPriv_readPath hcl (hcl l hlt hnp v hv) hr
    | _ => simp [HeapKnowledge.readPath] at hr

private theorem noPriv_entriesAt {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv)
    {sp loc : Nat} (hnp : ¬ Priv sp) (hm : some loc ∈ entriesAt h (some sp)) : ¬ Priv loc := by
  simp only [entriesAt] at hm
  cases hu : h[sp]? with
  | none => rw [hu] at hm; cases hm
  | some u =>
    rw [hu] at hm
    cases hse : spineEntries u with
    | none => simp only [Option.bind_some, hse, Option.getD_none, List.not_mem_nil] at hm
    | some ls =>
      simp only [Option.bind_some, hse, Option.getD_some] at hm
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hm
      have hlt : sp < h.length := (List.getElem?_eq_some_iff.mp hu).1
      have hnu : NoPriv Priv u := hcl sp hlt hnp u hu
      exact hnu.of_next (a := .cell i) (by simp [next, hse, List.getElem?_eq_getElem hi, hgi])

private theorem noPriv_spineCells {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv)
    {u : Val} {loc : Nat} (hu : NoPriv Priv u) (hm : some loc ∈ spineCells h u) : ¬ Priv loc := by
  simp only [spineCells, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hl : (fieldsOf u).lookup arraySpineKey with
    | none => rw [hl] at hm; simp [entriesAt] at hm
    | some sp =>
      rw [hl] at hm
      exact noPriv_entriesAt hcl (noPriv_lookup hu hl) hm
  · cases hd : HeapKnowledge.descriptorSpine u with
    | none => rw [hd] at hm; simp [entriesAt] at hm
    | some sp =>
      rw [hd] at hm
      exact noPriv_entriesAt hcl (hu.of_next (a := .view) hd) hm

/-- Under `ClosedOut` and bounded `HoldersCover`, every location selected by an
`outsideRegion` lies outside `Priv`. -/
theorem outsideRegion_not_priv {h : Heap} {ρ : Env} {width : Nat} {holders : List Nat} {Priv : Nat → Prop}
    (hcl : ClosedOut h Priv) (hhl : ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y))
    {r : Region} (hout : outsideRegion width holders r = true) {loc : Nat} (hm : r.mem ρ h loc = true) :
    ¬ Priv loc := by
  have rootNoPriv : ∀ x, (x < width && !holders.contains x) = true → NoPriv Priv (ρ x) := fun x hx => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
    exact hhl x hx.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hx; cases hx.2)
  cases r with
  | field x k =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem, beq_iff_eq] at hm
    exact noPriv_lookup hnp hm
  | path x p k =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [beq_iff_eq] at hm
      exact noPriv_lookup (noPriv_readPath hcl hnp hr) hm
  | spine x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [beq_iff_eq] at hm
      exact noPriv_elementsOf (noPriv_readPath hcl hnp hr) hm
  | cells x =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact noPriv_spineCells hcl hnp hm
  | pathCells x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [List.contains_iff_mem] at hm
      exact noPriv_spineCells hcl (noPriv_readPath hcl hnp hr) hm
  | elemSpines x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      have hnw : NoPriv Priv w := noPriv_readPath hcl hnp hr
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hm
      cases c with
      | none => simp at hce
      | some cl =>
        have hnpc : ¬ Priv cl := noPriv_spineCells hcl hnw hc
        simp only at hce
        cases he : h[cl]? with
        | none => rw [he] at hce; cases hce
        | some e =>
          rw [he] at hce
          simp only [beq_iff_eq] at hce
          have hlt : cl < h.length := (List.getElem?_eq_some_iff.mp he).1
          exact noPriv_lookup (hcl cl hlt hnpc e he) hce
  | fields _ | pathFields _ _ | cls _ | allFields | all | viewBuffer _ _ => simp [outsideRegion] at hout

/-- When every allocated location outside `Priv` keeps its contents from `h` to `h'`,
`FrameSpec.outside width holders` is `Supported`. -/
theorem outside_supported {h h' : Heap} {ρ : Env} {width : Nat} {holders : List Nat} {Priv : Nat → Prop}
    (hcl : ClosedOut h Priv) (hhl : ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y))
    (hkeep : ∀ loc, loc < h.length → ¬ Priv loc → h'[loc]? = h[loc]?) :
    (FrameSpec.outside width holders).Supported ρ h h' := by
  intro _ T hT e he loc v hmem hv
  have hout := List.all_eq_true.mp hT e he
  have hnp := outsideRegion_not_priv hcl hhl hout hmem
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hv).1
  exact ⟨v, (hkeep loc hlt hnp).trans hv, Change.Holds.refl e.2 h.length v⟩


end Verification.Confinement

namespace Verification.ModuleConfinement
open Verification Footprints Confinement ModuleOwnership

/-- **Framing via `Confinement.FrameSpec.outside` for `@state`-only transitions**:
under `ConfinedClosed W h` and `DirectNoConfined` on all slots `< width` outside
`holders`, any transition preserving every old public location
(`isConfined W l = false`) supports `FrameSpec.outside width holders`, letting
the existing `SinglePass` framing machinery keep every index fact, cell fact,
and read link rooted at those slots across `@state`-only calls. -/
theorem frameSpec_outside_of_keep_public {k : Nat} {W : WorldT k} {h h' : Heap} {ρ : Env}
    {width : Nat} {holders : List Nat}
    (hcc : ConfinedClosed W h)
    (hhl : ∀ y, y < width → y ∉ holders → DirectNoConfined W (ρ y))
    (hkeep : ∀ l < h.length, isConfined W l = false → h'[l]? = h[l]?) :
    (Confinement.FrameSpec.outside width holders).Supported ρ h h' := by
  intro _ T hT e he l v hmem hv
  have hout := List.all_eq_true.mp hT e he
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  have hroot : ∃ x, x < width ∧ x ∉ holders ∧ rootOf e.1 = some x := by
    have toNotMem : ∀ x, (x < width && !holders.contains x) = true → x < width ∧ x ∉ holders := fun x hx => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
      exact ⟨hx.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at hx; cases hx.2⟩
    cases hr : e.1 with
    | field x _ | path x _ _ | spine x _ | cells x | pathCells x _ | elemSpines x _ =>
      rw [hr] at hout
      obtain ⟨hx, hnh⟩ := toNotMem x hout
      exact ⟨x, hx, hnh, rfl⟩
    | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields =>
      rw [hr] at hout; cases hout
  obtain ⟨x, hx, hnh, hrx⟩ := hroot
  have hnc := confined_region_disjoint hcc (hhl x hx hnh) e.1 hrx hmem
  exact ⟨v, (hkeep l hlt hnc).trans hv, Change.Holds.refl _ _ _⟩

end Verification.ModuleConfinement
