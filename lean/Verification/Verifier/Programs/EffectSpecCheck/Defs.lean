module

public import Verification.Verifier.Programs.ArgumentRegionCertificates
public import Verification.Verifier.Programs.LocalConfinement
public import Verification.Model.Denotational.Reach.ModuleOwnership

@[expose] public section

/-! # Checked closed `EffectSpec` and `FreshRegionAt` verification

An untrusted per-node table (`Table`) assigns each graph label `l` five slot
lists (`SpecNode`) over its claim context `0 .. width - 1`:
- `links`: `(j, x, q)` stating `readPath initial (entry x) q = some (ρ j)`;
- `freshSpines`: slots `j` holding a fresh `.arr` spine whose cells are all at
  or above `initial.length`;
- `freshArr`: slots `j` holding a fresh plain array region
  (`FreshRegionAt initial.length h (ρ j)`);
- `orFresh`: `(j, x, q)` stating `OrFreshPath initial h (entry x) q (ρ j)`;
- `orFreshCell`: `(j, x, q)` stating `ρ j` is a fresh local cell object
  (`FreshObjectAt initial.length (ρ j)`) whose `"value"` slot holds a value
  satisfying `OrFreshPath initial h (entry x) q`.

`checkNode` checks each visited node's step effect against the goal
`EffectSpec` (and optional `FreshRegionAt` return obligation) using proved
step effects (`Purity.inspectTerm`, `ExpressionEffects.fieldWriteStep`,
`ExpressionEffects.denseWriteSlot`, `ExpressionEffects.elemWriteStep`,
`ExpressionEffects.selectedEffect`), `Footprints.rebase`, and cross-world role
disjointness (`disjointBaseCross`). `checkNode_sound_normal` and
`checkNode_sound_handler` prove `SpecAt` preservation on normal and
exceptional exits, discharging `EffectSpec.Holds` and `FreshRegionAt` on
returns. -/
namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

/-! ## Untrusted table and goal -/

/-- Per-node entry-relative provenance, fresh-array, and module-confined slot
facts over slots `0 .. width - 1`. -/
structure SpecNode where
  links : List (Nat × Nat × List String) := []
  freshSpines : List Nat := []
  freshArr : List Nat := []
  freshArrNull : List Nat := []
  freshObj : List Nat := []
  freshObjExact : List Nat := []
  freshArrFields : List Nat := []
  freshObjArr : List Nat := []
  freshView : List (Nat × List String) := []
  freshViewCells : List (Nat × List String) := []
  orFresh : List (Nat × Nat × List String) := []
  orFreshCell : List (Nat × Nat × List String) := []
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modOwnedView : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  modClosure : List Nat := []
  modGetFn : List (Nat × Nat) := []
  freshClosures : List (Nat × Nat × List (Option Nat)) := []
  purePrefix : Bool := false
  spinesExtendPrefix : Bool := false
  linkOrInert : List (Nat × Nat) := []
  freshFields : List (Nat × String) := []
  throwOnly : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Every old view spine sharing `v`'s backing buffer (if any) is confined in `W`,
unless `v`'s backing buffer was allocated at or after `m₀`. -/
def ConfinedOrFreshBuffer {k : Nat} (m₀ : Nat) (W : WorldT k) (h : Heap) (v : Val) : Prop :=
  ∀ b, HeapKnowledge.viewBufferOf h v = some b →
    m₀ ≤ b ∨ ∀ l f cs, l < m₀ → h[l]? = some (.viewSpine f b cs) → isConfined W l = true

theorem ConfinedOrFreshBuffer.of_freshBuffer {k m₀ : Nat} {W : WorldT k} {h : Heap} {v : Val}
    (hf : Footprints.FreshBufferAt m₀ h v) : ConfinedOrFreshBuffer m₀ W h v := by
  intro b hb
  obtain ⟨⟨b', hb', hge⟩, -⟩ := hf
  rw [hb] at hb'; cases hb'
  exact .inl hge

theorem ConfinedOrFreshBuffer.of_noDescriptor {k m₀ : Nat} {W : WorldT k} {h : Heap} {v : Val}
    (hnd : HeapKnowledge.descriptorSpine v = none) : ConfinedOrFreshBuffer m₀ W h v := by
  intro b hb
  simp [HeapKnowledge.viewBufferOf, hnd] at hb

/-- A value `u` is either a typed-array view whose backing buffer was freshly
allocated (`b ≤ buf`), or an inert value with no own fields and no descriptor spine. -/
def FreshViewOrInert (b : Nat) (h : Heap) (u : Val) : Prop :=
  (∃ buf, HeapKnowledge.viewBufferOf h u = some buf ∧ b ≤ buf) ∨
  (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

/-- A value `u` is either a freshly allocated object (`FreshObjectAt b u`),
or an inert value with no own fields and no descriptor spine. -/
def FreshObjOrInert (b : Nat) (u : Val) : Prop :=
  FreshObjectAt b u ∨ (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

/-- A freshly allocated array (`FreshRegionAt b h v`) whose every element cell
holds a freshly allocated object or inert value (`FreshObjOrInert b`). -/
def FreshObjArrAt (b : Nat) (h : Heap) (v : Val) : Prop :=
  ∃ sp ls, spineOf v = some sp ∧ b ≤ sp ∧ h[sp]? = some (.arr ls) ∧
    ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h[c]? = some u → FreshObjOrInert b u

/-- Entry-slot confinement seed for checking a closed `EffectSpec` with
module-private confined state (`@state`). Empty by default. -/
structure ConfinedEntry where
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  modClosure : List Nat := []
  modCells : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Semantic satisfaction of a `ConfinedEntry` at entry `(initial, W₀, entry)`.
Holds trivially when all six lists are empty. -/
def ConfinedEntry.Holds (ce : ConfinedEntry) {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) : Prop :=
  (∀ j ∈ ce.modOwned, ConfinedOrFresh initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modOwnedArr, ConfinedOrFreshArr initial.length W₀ initial (entry j) ∧
    ConfinedOrFreshBuffer initial.length W₀ initial (entry j)) ∧
  (∀ j ∈ ce.modNested, ConfinedNested initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modLazy, ConfinedOrFresh initial.length W₀ (entry j) ∧
    ∃ loc, (fieldsOf (entry j)).lookup cellKey = some loc ∧
      ∀ u, initial[loc]? = some u → ConfinedOrFreshArr initial.length W₀ initial u ∧
        ConfinedOrFreshBuffer initial.length W₀ initial u) ∧
  (∀ j ∈ ce.modClosure, ConfinedClosure initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modCells, ∃ loc, (fieldsOf (entry j)).lookup cellKey = some loc ∧
    ∀ u, initial[loc]? = some u → ModuleOwnership.PublicValue W₀ initial u)

theorem ConfinedEntry.holds_empty {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) :
    ({} : ConfinedEntry).Holds initial W₀ entry := by
  simp [ConfinedEntry.Holds]

/-- Semantic satisfaction of a `ConfinedEntry` at entry `(initial, W₀, entry)`
AND across every future world/heap extending `W₀` (supplied by `CapturesConfined`). -/
def ConfinedEntry.HoldsAlways (ce : ConfinedEntry) {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) : Prop :=
  ce.Holds initial W₀ entry ∧
  ∀ {k : Nat} (hk : k ≤ n₀) (W' : WorldT k) (h' : Heap),
    WExt (trunc k hk W₀) W' → HeapOk k W' h' → ce.Holds h' W' entry

theorem ConfinedEntry.holdsAlways_empty {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) :
    ({} : ConfinedEntry).HoldsAlways initial W₀ entry :=
  ⟨ConfinedEntry.holds_empty initial W₀ entry, fun _ _ _ _ _ => ConfinedEntry.holds_empty _ _ _⟩

theorem ConfinedEntry.holdsAlways_of_wext_trunc {ce : ConfinedEntry} {n₁ n₂ : Nat}
    (hle : n₂ ≤ n₁) {W₁ : WorldT n₁} {W₂ : WorldT n₂} {initial : Heap} {entry : Env}
    (hw : WExt (trunc n₂ hle W₁) W₂) (hok : HeapOk n₂ W₂ initial)
    (h : ce.HoldsAlways initial W₁ entry) :
    ce.HoldsAlways initial W₂ entry :=
  ⟨h.2 hle W₂ initial hw hok,
   fun hk W' h' hw' hok' =>
     h.2 (Nat.le_trans hk hle) W' h'
       (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hk hw) hw') hok'⟩

/-- Compute the subset of capture indices `ci < nCaps` whose entry slot
`1 + arity + ci` (or an alias of it) is written via `.writeAt` or `.setElem`
in the closure CFG `(exprs, conts, start)`. Purely syntactic over the closure's
CFG (independent of `G` and `η`). -/
def mutatedCapIndices (arity : Nat) (exprs : List Tm)
    (conts : List (Continuation × Option Target)) (start nCaps : Nat) : List Nat :=
  let raw : List Nat := Id.run do
    let n := exprs.length
    let pArr := (GraphCode.program exprs conts).toArray
    let mut aliases : Array (List (Nat × Nat)) := Array.replicate n []
    let mut inQ : Array Bool := Array.replicate n false
    let mut q : Array Nat := #[]
    if start < n then
      let init := (List.range nCaps).map fun ci => (1 + arity + ci, ci)
      aliases := aliases.set! start init
      inQ := inQ.set! start true
      q := q.push start
    let mut head := 0
    let mut written : List Nat := []
    let maxSteps := n * 8 + 32
    for _ in List.range maxSteps do
      if head >= q.size then break
      let l := q[head]!
      head := head + 1
      inQ := inQ.set! l false
      let cur := aliases.getD l []
      match pArr[l]? with
      | some node =>
        match node.expression with
        | .writeAt _ (.var s) _ | .setElem (.var s) _ _ =>
          for (s', ci) in cur do
            if s' == s && !written.contains ci then written := ci :: written
        | _ => pure ()
        let extra : List (Nat × Nat) := match node.expression with
          | .var j => cur.filterMap fun (s', ci) => if s' == j then some (0, ci) else none
          | _ => []
        let post := extra ++ cur.map fun (s', ci) => (s' + 1, ci)
        for (t, pushed) in LocalConfinement.normalExits node do
          if t.label < n then
            let mapped : List (Nat × Nat) := match t.mapping with
              | none => post.filterMap fun (s', ci) =>
                  if pushed then some (s', ci)
                  else if s' > 0 then some (s' - 1, ci) else none
              | some m => m.zipIdx.flatMap fun (src, dst) =>
                  let key := if pushed then src else src + 1
                  post.filterMap fun (s', ci) => if s' == key then some (dst, ci) else none
            let old := aliases.getD t.label []
            let mut next := old
            for pair in mapped do
              if !next.contains pair then next := pair :: next
            if next.length != old.length then
              aliases := aliases.set! t.label next
              if !inQ.getD t.label false then
                inQ := inQ.set! t.label true
                q := q.push t.label
      | none => pure ()
    return written
  raw.filter (· < nCaps)

theorem mutatedCapIndices_lt {arity : Nat} {exprs : List Tm}
    {conts : List (Continuation × Option Target)} {start nCaps ci : Nat}
    (h : ci ∈ mutatedCapIndices arity exprs conts start nCaps) : ci < nCaps := by
  simp only [mutatedCapIndices, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- Closed effect spec permitting writes only to fields of the closure's
mutated captured boxes (slots `1 + arity + ci` for `ci ∈ mutCaps`), leaving
all other locations unchanged. -/
def captureFieldsSpecOf (arity : Nat) (mutCaps : List Nat) : CallEffects.EffectSpec :=
  { entries := mutCaps.map fun ci => (.base (.fields (1 + arity + ci)), .any)
    dflt := .keep }

def captureFieldsSpec {ι : Type} (ce : CodeEntry ι) : CallEffects.EffectSpec :=
  captureFieldsSpecOf ce.arity (mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length)

theorem captureFieldsSpecOf_wf (arity : Nat) (mutCaps : List Nat) : (captureFieldsSpecOf arity mutCaps).wf = true := by
  simp only [captureFieldsSpecOf, CallEffects.EffectSpec.wf, List.all_map]
  exact List.all_eq_true.mpr fun _ _ => rfl

theorem captureFieldsSpec_wf {ι : Type} (ce : CodeEntry ι) : (captureFieldsSpec ce).wf = true :=
  captureFieldsSpecOf_wf _ _

/-- Soundness of one verified local closure entry `ce` against `captureFieldsSpec`:
invoking `ce` on well-typed receiver, arguments, and captures leaves every
location outside its mutated captured boxes' fields unchanged. -/
def FreshCodeSound {ι : Type} (G : NormalGraph ι) (ce : CodeEntry ι) : Prop :=
  ce.spine = none ∧ ce.arity ≤ ce.row.arguments.length ∧ ce.row.effect.pre = [] ∧
  ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
    (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
    WorldAdm V → HeapOk m V h →
    isVal r_cb = true → CallArguments.Values args_cb →
    (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
    RefsOk V (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb) →
    meaning (reassign G η) ce.row.receiver m V r_cb →
    ArgsShort (ce.row.arguments.map (meaning (reassign G η))) m V args_cb →
    caps.length = ce.captures.length →
    (∀ i (hi : i < caps.length), meaning (reassign G η) (ce.captures.getD i []) m V caps[i]) →
    SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
      (fun _ _ h' _ => (captureFieldsSpec ce).Holds (WorldPreds.ofWorld V)
        (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) h h')
      (fun _ _ _ _ => True) m V h
      (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb)

/-- Pointwise soundness of a list of verified fresh-capture local closure entries. -/
def FreshCodesSound {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) : Prop :=
  ∀ ce ∈ fcs, FreshCodeSound G ce

/-- `FreshCodesSound` instantiated at a fixed graph `reassign G η`. -/
def FreshCodesSoundAt {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) : Prop :=
  ∀ ce ∈ fcs,
    ce.spine = none ∧ ce.arity ≤ ce.row.arguments.length ∧ ce.row.effect.pre = [] ∧
    ∀ (m : Nat) (V : WorldT m) (h : Heap)
      (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
      WorldAdm V → HeapOk m V h →
      isVal r_cb = true → CallArguments.Values args_cb →
      (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
      RefsOk V (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb) →
      meaning G ce.row.receiver m V r_cb →
      ArgsShort (ce.row.arguments.map (meaning G)) m V args_cb →
      caps.length = ce.captures.length →
      (∀ i (hi : i < caps.length), meaning G (ce.captures.getD i []) m V caps[i]) →
      SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
        (fun _ _ h' _ => (captureFieldsSpec ce).Holds (WorldPreds.ofWorld V)
          (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) h h')
        (fun _ _ _ _ => True) m V h
        (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb)

theorem freshCodesSound_at {ι : Type} {G : NormalGraph ι} {fcs : List (CodeEntry ι)}
    (h : FreshCodesSound G fcs) (η : MixedAssignment ι) :
    FreshCodesSoundAt (reassign G η) fcs := by
  intro ce hce
  obtain ⟨hsp, ha, hpre, hrun⟩ := h ce hce
  exact ⟨hsp, ha, hpre, fun m V h r_cb args_cb caps self comp => hrun η m V h r_cb args_cb caps self comp⟩

/-- Shift every entry slot index in `ce` up by `1` (inserting a receiver slot at `0`). -/
def ConfinedEntry.shift1 (ce : ConfinedEntry) : ConfinedEntry :=
  { modOwned := ce.modOwned.map (· + 1)
    modOwnedArr := ce.modOwnedArr.map (· + 1)
    modNested := ce.modNested.map (· + 1)
    modLazy := ce.modLazy.map (· + 1)
    modClosure := ce.modClosure.map (· + 1)
    modCells := ce.modCells.map (· + 1) }

/-- Whether every entry slot index in `ce` is strictly below `n`. -/
def ConfinedEntry.below (ce : ConfinedEntry) (n : Nat) : Bool :=
  ce.modOwned.all (· < n) && ce.modOwnedArr.all (· < n) &&
  ce.modNested.all (· < n) && ce.modLazy.all (· < n) &&
  ce.modClosure.all (· < n) && ce.modCells.all (· < n)

/-- All module-confined entry slots in `ce`, deduplicated. -/
def ConfinedEntry.allSlots (ce : ConfinedEntry) : List Nat :=
  (ce.modOwned ++ ce.modOwnedArr ++ ce.modNested ++ ce.modLazy ++ ce.modClosure ++ ce.modCells).eraseDups

/-- `ConfinedEntry.Holds` depends on the world only through `roleAt`. -/
theorem ConfinedEntry.holds_of_roleAt_eq {ce : ConfinedEntry} {n₁ n₂ : Nat}
    {initial : Heap} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {entry : Env}
    (hr : ∀ l, roleAt W₁ l = roleAt W₂ l) (h : ce.Holds initial W₁ entry) :
    ce.Holds initial W₂ entry := by
  have hc : isConfined W₁ = isConfined W₂ := funext fun l => by simp [isConfined, hr l]
  have hcf : ∀ {v}, ConfinedOrFresh initial.length W₁ v → ConfinedOrFresh initial.length W₂ v := by
    intro v hv key l hkl; simpa [hc] using hv key l hkl
  have hcfa : ∀ {v}, ConfinedOrFreshArr initial.length W₁ initial v ∧
      ConfinedOrFreshBuffer initial.length W₁ initial v →
      ConfinedOrFreshArr initial.length W₂ initial v ∧
      ConfinedOrFreshBuffer initial.length W₂ initial v := by
    intro v ⟨hv, hvb⟩
    refine ⟨⟨hcf hv.1, fun s hs => by simpa [hc] using hv.2.1 s hs,
      fun l hl => by simpa [hc] using hv.2.2 l hl⟩,
      fun b hb => (hvb b hb).imp id fun hconf l f cs hlt hget => by simpa [hc] using hconf l f cs hlt hget⟩
  refine ⟨fun j hj => hcf (h.1 j hj), fun j hj => hcfa (h.2.1 j hj), ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hn := h.2.2.1 j hj
    refine ⟨hcf hn.1, fun m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu =>
      hcf (hn.2 m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu)⟩
  · intro j hj
    obtain ⟨h1, loc, hlk, h2⟩ := h.2.2.2.1 j hj
    exact ⟨hcf h1, loc, hlk, fun u hu => hcfa (h2 u hu)⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := h.2.2.2.2.1 j hj
    refine ⟨hcf h1, fun m h1' h2' recv args u hm hst hu => ?_⟩
    obtain ⟨hu_cf, hkeep⟩ := h2 m h1' h2' recv args u hm hst hu
    exact ⟨hcf hu_cf, fun l hlt hnc => hkeep l hlt (by simpa [hc] using hnc)⟩
  · intro j hj
    obtain ⟨loc, hlk, hpub⟩ := h.2.2.2.2.2 j hj
    refine ⟨loc, hlk, fun u hu => ?_⟩
    obtain ⟨Cl, hcl, hdir⟩ := hpub u hu
    exact ⟨Cl, ⟨fun l hl => by simpa [hr l] using hcl.1 l hl, hcl.2.1, hcl.2.2⟩, hdir⟩

/-- Transfer `ConfinedEntry.Holds` past a receiver slot at `0`. -/
theorem ConfinedEntry.holds_of_shift1 {ce : ConfinedEntry} {n₀ m : Nat}
    {initial : Heap} {W₀ : WorldT n₀} {ρ₁ ρ₂ : Env}
    (hbelow : ce.below m = true) (heq : ∀ j < m, ρ₂ j = ρ₁ (j + 1))
    (h : ce.shift1.Holds initial W₀ ρ₁) :
    ce.Holds initial W₀ ρ₂ := by
  simp only [ConfinedEntry.below, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbelow
  obtain ⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩ := hbelow
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [heq j (hb1 j hj)]
    exact h.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb2 j hj)]
    exact h.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb3 j hj)]
    exact h.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb4 j hj)]
    exact h.2.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb5 j hj)]
    exact h.2.2.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb6 j hj)]
    exact h.2.2.2.2.2 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)

theorem ConfinedEntry.holdsAlways_of_shift1 {ce : ConfinedEntry} {n₀ m : Nat}
    {initial : Heap} {W₀ : WorldT n₀} {ρ₁ ρ₂ : Env}
    (hbelow : ce.below m = true) (heq : ∀ j < m, ρ₂ j = ρ₁ (j + 1))
    (h : ce.shift1.HoldsAlways initial W₀ ρ₁) :
    ce.HoldsAlways initial W₀ ρ₂ :=
  ⟨ConfinedEntry.holds_of_shift1 hbelow heq h.1,
   fun hk W' h' hw hok => ConfinedEntry.holds_of_shift1 hbelow heq (h.2 hk W' h' hw hok)⟩

theorem ConfinedEntry.holdsAlways_modOwnedArr {ce : ConfinedEntry} {n₀ k : Nat}
    {W₀ : WorldT n₀} {W' : WorldT k} {initial h' : Heap} {entry : Env}
    (ha : ce.HoldsAlways initial W₀ entry) (hk : k ≤ n₀) (hw : WExt (trunc k hk W₀) W')
    (hok₀ : HeapOk n₀ W₀ initial) (hok' : HeapOk k W' h')
    (hlen : initial.length ≤ h'.length) {j : Nat} (hj : j ∈ ce.modOwnedArr) :
    ConfinedOrFreshArr initial.length W₀ h' (entry j) := by
  have h1 := ((ha.2 hk W' h' hw hok').2.1 j hj).1
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have htrans : ∀ l, h'.length ≤ l ∨ isConfined W' l = true → initial.length ≤ l ∨ isConfined W₀ l = true := by
    intro l hl
    rcases hl with hge | hc
    · exact .inl (Nat.le_trans hlen hge)
    · by_cases hlt : l < initial.length
      · right
        obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
        have htr : roleAt (trunc k hk W₀) l = some r := by simp [roleAt_trunc, hr]
        have hr' := WExt_roleAt hw htr
        simp only [isConfined, hr, hr'] at hc ⊢
        exact hc
      · exact .inl (Nat.le_of_not_lt hlt)
  exact ⟨fun key l hkl => htrans l (h1.1 key l hkl),
         fun s hs => htrans s (h1.2.1 s hs),
         fun l hl => htrans l (h1.2.2 l hl)⟩

theorem inert_fields_view {v : Val} (hi : TolerantFrames.Reach.Inert TolerantFrames.Reach.allC v) :
    fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := by
  constructor
  · cases v with
    | objAt fs cd oid =>
      cases fs with
      | nil => rfl
      | cons p ps =>
        have h := hi.1 (.key p.1)
        simp [TolerantFrames.Reach.next, fieldsOf, List.lookup] at h
    | _ => rfl
  · have h := hi.1 .view
    simpa [TolerantFrames.Reach.next] using h

/-- Untrusted per-label table for checking a closed `EffectSpec` (and optional
`FreshRegionAt` return). -/
structure Table where
  nodes : Array SpecNode
  deriving DecidableEq, Repr

def Table.at (t : Table) (l : Nat) : SpecNode :=
  t.nodes.getD l {}

/-- A closed effect-spec check goal for `SinglePass.run`. -/
structure Goal where
  spec : CallEffects.EffectSpec
  onThrow : Bool := false
  freshRegion : Bool := false
  freshObj : Bool := false
  freshArrFields : Bool := false
  confined : ConfinedEntry := {}
  table : Table
  deriving DecidableEq, Repr

/-! ## Local helpers -/

theorem change_le_trans_local {a b c : Change} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Change.le, decide_eq_true_eq] at h1 h2 ⊢; omega

theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {fs : List (α × β)} {k : α} {v : β}, fs.lookup k = some v → (k, v) ∈ fs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true => rw [hk] at h; cases h; simp [eq_of_beq hk]
    | false => rw [hk] at h; exact .tail _ (mem_of_lookup_some h)

theorem readPath_refsOk_local {n₀ : Nat} {W₀ : WorldT n₀} {h : Heap}
    (hh : HeapOk n₀ W₀ h) : ∀ {v : Tm} {q : List String} {u : Tm},
    RefsOk W₀ v → HeapKnowledge.readPath h v q = some u → RefsOk W₀ u
  | v, [], u, hv, hr => by
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | v, f :: q, u, hv, hr => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => rw [hlk] at hr; cases hr
      | some l =>
        rw [hlk] at hr; dsimp only at hr
        cases hl : h[l]? with
        | none => rw [hl] at hr; cases hr
        | some w =>
          rw [hl] at hr; dsimp only at hr
          have hsr : SlotRole (.str f) (roleAt W₀ l) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          cases hr0 : roleAt W₀ l with
          | none => rw [hr0] at hsr; cases hsr
          | some r0 =>
            obtain ⟨w', hw', -, hwr⟩ := hh.2 l r0 hr0
            rw [hl] at hw'; cases hw'
            exact readPath_refsOk_local hh hwr hr
    | _ => simp [HeapKnowledge.readPath] at hr

theorem steps_letE_split_local {k : Nat} {h h' : Heap} {a b v : Tm}
    (hv : isVal v = true) (hst : Steps k h (.letE a b) h' v) :
    ∃ k₁ k₂ h₁ u, isVal u = true ∧ Steps k₁ h a h₁ u ∧ Steps k₂ h₁ (subst 0 u b) h' v := by
  induction k generalizing h a with
  | zero => cases hst; simp [isVal] at hv
  | succ k ih =>
    cases hst with
    | next hs hrest =>
      cases hs with
      | letC hs1 =>
        obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := ih hrest
        exact ⟨k₁ + 1, k₂, h₁, u, hu, .next hs1 h1, h2⟩
      | letV hua => exact ⟨0, k, h, a, hua, .refl, hrest⟩

/-! ## Role preservation and cross-world disjointness -/

/-- World `W` preserves every location role established by entry world `W₀`. -/
def RolesPreserved {n₀ n : Nat} (W₀ : WorldT n₀) (W : WorldT n) : Prop :=
  ∀ l role, roleAt W₀ l = some role → roleAt W l = some role

theorem rolesPreserved_isConfined {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {h : Heap}
    (hok₀ : HeapOk n₀ W₀ h) (hroles : RolesPreserved W₀ W) :
    ∀ l < h.length, isConfined W l = isConfined W₀ l := by
  intro l hl
  have hlenW : (entries W₀).length = h.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrW := hroles l r hr
  simp [isConfined, hr, hrW]

theorem rolesPreserved_isFieldLoc {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {h : Heap}
    (hok₀ : HeapOk n₀ W₀ h) (hroles : RolesPreserved W₀ W) :
    ∀ l < h.length, isFieldLoc W l = isFieldLoc W₀ l := by
  intro l hl
  have hlenW : (entries W₀).length = h.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrW := hroles l r hr
  simp [isFieldLoc, hr, hrW]

/-- Across a role-preserving heap extension, an old location `l < initial.length`
holds a view spine of buffer `b` in `h` iff it held a view spine of the same
buffer `b` in `initial`. -/
theorem viewSpine_buf_of_rolesPreserved {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {l : Nat} (hl : l < initial.length) :
    ∀ {f b cs}, h[l]? = some (.viewSpine f b cs) → ∃ cs₀, initial[l]? = some (.viewSpine f b cs₀) := by
  intro f b cs hget
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨rk, hrk⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrkW := hroles l rk hrk
  obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 l rk hrk
  obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 l rk hrkW
  rw [hget] at hu1; cases hu1
  cases hbk : rk.base with
  | spine sf =>
    cases sf with
    | array => simp only [Cat, hbk] at hcat1; obtain ⟨_, hEq⟩ := hcat1; cases hEq
    | view f' N' b' =>
      simp only [Cat, hbk] at hcat0 hcat1
      obtain ⟨cs1, hEq1, -⟩ := hcat1; cases hEq1
      obtain ⟨cs0, hEq0, -⟩ := hcat0; subst hEq0
      exact ⟨cs0, hu0⟩
  | field _ | cell _ | elem =>
    simp only [Cat, hbk, isSourceVal] at hcat1; cases hcat1
  | identity =>
    simp only [Cat, hbk] at hcat1; cases hcat1

theorem viewSpine_buf_to_ext {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {l : Nat} (hl : l < initial.length) :
    ∀ {f b cs₀}, initial[l]? = some (.viewSpine f b cs₀) → ∃ cs, h[l]? = some (.viewSpine f b cs) := by
  intro f b cs₀ hget
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨rk, hrk⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrkW := hroles l rk hrk
  obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 l rk hrk
  obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 l rk hrkW
  rw [hget] at hu0; cases hu0
  cases hbk : rk.base with
  | spine sf =>
    cases sf with
    | array => simp only [Cat, hbk] at hcat0; obtain ⟨_, hEq⟩ := hcat0; cases hEq
    | view f' N' b' =>
      simp only [Cat, hbk] at hcat0 hcat1
      obtain ⟨cs0', hEq0, -⟩ := hcat0; cases hEq0
      obtain ⟨cs1, hEq1, -⟩ := hcat1; subst hEq1
      exact ⟨cs1, hu1⟩
  | field _ | cell _ | elem =>
    simp only [Cat, hbk, isSourceVal] at hcat0; cases hcat0
  | identity =>
    simp only [Cat, hbk] at hcat0; cases hcat0

/-- For any value well-referenced in `W₀`, `viewBufferOf` is invariant across
any role-preserving heap extension `(W₀, initial) → (W, h)`. -/
theorem viewBufferOf_of_rolesPreserved {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {v : Val} (hv : RefsOk W₀ v) :
    HeapKnowledge.viewBufferOf h v = HeapKnowledge.viewBufferOf initial v := by
  unfold HeapKnowledge.viewBufferOf
  cases hv0 : v with
  | objAt fs cd oid =>
    cases cd with
    | view sp f m =>
      simp only [HeapKnowledge.descriptorSpine]
      rw [hv0] at hv
      have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
      obtain ⟨buf, ov, hrole⟩ := hsr.2
      have hroleW := hroles sp _ hrole
      obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 sp _ hrole
      obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 sp _ hroleW
      obtain ⟨cs0, rfl, -⟩ := hcat0
      obtain ⟨cs1, rfl, -⟩ := hcat1
      simp [hu0, hu1]
    | _ => simp [HeapKnowledge.descriptorSpine]
  | _ => simp [HeapKnowledge.descriptorSpine]

theorem rolesPreserved_of_wext_trunc {n m : Nat} {W : WorldT n} {U : WorldT m}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U) : RolesPreserved W U := by
  intro l r hr
  exact WExt_roleAt hx (by simpa using hr)

theorem ConfinedOrFreshBuffer.of_ext {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {initial h h' : Heap} {v : Val}
    (hlen : initial.length ≤ h.length) (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hv : RefsOk W v)
    (hcb : ConfinedOrFreshBuffer initial.length W₀ h v) :
    ConfinedOrFreshBuffer initial.length W₀ h' v := by
  have hroles := rolesPreserved_of_wext_trunc hle hx
  intro b hb
  rw [viewBufferOf_of_rolesPreserved hok hok' hroles hv] at hb
  rcases hcb b hb with hge | hconf
  · exact .inl hge
  · refine .inr fun l f cs hlt hget => ?_
    obtain ⟨cs₀, hget₀⟩ := viewSpine_buf_of_rolesPreserved hok hok' hroles (Nat.lt_of_lt_of_le hlt hlen) hget
    exact hconf l f cs₀ hlt hget₀

theorem ConfinedOrFreshBuffer.viewBuffer_mem_confined {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {σ : Env} {p l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hcb : ConfinedOrFreshBuffer initial.length W₀ h (σ p))
    (hlt : l < initial.length)
    (hm : (Region.viewBuffer p []).mem σ h l = true) :
    isConfined W₀ l = true := by
  simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some] at hm
  cases hvb : HeapKnowledge.viewBufferOf h (σ p) with
  | none => rw [hvb] at hm; cases hm
  | some b =>
    rw [hvb] at hm
    cases hg : h[l]? with
    | none => rw [hg] at hm; cases hm
    | some w =>
      rw [hg] at hm
      cases w with
      | viewSpine f b' cs =>
        simp only [beq_iff_eq] at hm; subst hm
        rcases hcb b' hvb with hge | hconf
        · obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
          have hblt := HeapOk.view_buf_lt hok₀ hg₀
          omega
        · exact hconf l f cs hlt hg
      | _ => cases hm

theorem FreshViewOrInert.of_ext {n m b : Nat} {W : WorldT n} {U : WorldT m} {h h' : Heap} {u : Val}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U) (hok : HeapOk n W h) (hok' : HeapOk m U h')
    (hu : RefsOk W u) (hf : FreshViewOrInert b h u) : FreshViewOrInert b h' u := by
  rcases hf with ⟨buf, hbuf, hge⟩ | hin
  · refine .inl ⟨buf, ?_, hge⟩
    rw [viewBufferOf_of_rolesPreserved hok hok' (rolesPreserved_of_wext_trunc hle hx) hu]
    exact hbuf
  · exact .inr hin

theorem FreshViewOrInert.no_old_viewBuffer {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {σ : Env} {p l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hfv : FreshViewOrInert initial.length h (σ p))
    (hlt : l < initial.length) :
    (Region.viewBuffer p []).mem σ h l = false := by
  rcases hfv with ⟨b, hbuf, hge⟩ | ⟨_, hds⟩
  · simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some, hbuf]
    cases hg : h[l]? with
    | none => rfl
    | some w =>
      cases w with
      | viewSpine f b' cs =>
        cases hEq : (b' == b) with
        | false => simp [hEq]
        | true =>
          have hbeq : b' = b := beq_iff_eq.mp hEq
          subst hbeq
          obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
          have hblt := HeapOk.view_buf_lt hok₀ hg₀
          omega
      | _ => rfl
  · simp [Region.mem, HeapKnowledge.readPath, HeapKnowledge.viewBufferOf, hds]

theorem FreshViewOrInert.no_arraySpineKey {n : Nat} {W : WorldT n}
    {b : Nat} {h : Heap} {u : Val}
    (hu : RefsOk W u) (hfv : FreshViewOrInert b h u) :
    (fieldsOf u).lookup arraySpineKey = none := by
  rcases hfv with ⟨_, hbuf, _⟩ | ⟨hfs, _⟩
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hbuf hu
      cases cd with
      | view sp f m =>
        have hsr := hu (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
        exact Option.isNone_iff_eq_none.mp hsr.1
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rfl
  · simp [hfs]

theorem FreshViewOrInert.no_old_spine {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {u : Val} {l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hu : RefsOk W u) (hfv : FreshViewOrInert initial.length h u)
    (hlt : l < initial.length) :
    (HeapKnowledge.elementsOf u == some l) = false := by
  rcases hfv with ⟨b, hbuf, hge⟩ | ⟨hfs, hds⟩
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hbuf hu
      cases cd with
      | view sp f m =>
        have hsr := hu (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
        have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
        simp only [HeapKnowledge.elementsOf, hnone]
        cases hEq : (some sp == some l) with
        | false => rfl
        | true =>
          have hspl : sp = l := Option.some.inj (beq_iff_eq.mp hEq)
          subst hspl
          simp only [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
          cases hg : h[sp]? with
          | none => rw [hg] at hbuf; cases hbuf
          | some w =>
            rw [hg] at hbuf
            cases w with
            | viewSpine f' b' cs =>
              simp only [Option.some.injEq] at hbuf; subst hbuf
              obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
              have hblt := HeapOk.view_buf_lt hok₀ hg₀
              omega
            | _ => cases hbuf
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rw [hv] at hbuf; simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hfs hds
      simp only [fieldsOf] at hfs; subst hfs
      cases cd with
      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds
      | _ => simp [HeapKnowledge.elementsOf, List.lookup]
    | _ => simp [HeapKnowledge.elementsOf]

/-- Under a positive-level admissible view world, every element cell of a
freshly allocated view lies at or above its backing buffer `buf ≥ b`, so
`FreshViewOrInert b h u` implies `FreshCells b h u` on every heap without
needing spine-preservation across intervening calls. -/
theorem FreshViewOrInert.freshCells {n b : Nat} {W : WorldT n} {h : Heap} {u : Val}
    (hpos : 0 < n) (hW : WorldAdm W) (hok : HeapOk n W h) (hru : RefsOk W u)
    (hf : FreshViewOrInert b h u) : FreshCells b h u := by
  rcases hf with ⟨buf, hbuf, hge⟩ | ⟨hfs, hds⟩
  · cases hu : u with
    | objAt fs cd oid =>
      rw [hu] at hbuf hru
      cases cd with
      | view sp f m =>
        simp only [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
        cases hg : h[sp]? with
        | none => rw [hg] at hbuf; cases hbuf
        | some w =>
          rw [hg] at hbuf
          cases w with
          | viewSpine f' b' cs =>
            simp only [Option.some.injEq] at hbuf; subst hbuf
            have hsr := hru (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
            have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
            obtain ⟨bv', ov, hrole⟩ := hsr.2
            obtain ⟨ctr, hlkW, hcan⟩ := hW.view sp f m bv' ov hrole
            obtain ⟨v0, hv0, hmeets⟩ := hok.1.2 sp ctr hlkW
            rw [hg] at hv0; cases hv0
            obtain ⟨cs', hveq, _, hcells⟩ :=
              (hcan 0 hpos (trunc 0 (Nat.zero_le n) W) (.viewSpine f' b' cs)).mp (hmeets 0 hpos)
            cases hveq
            intro c hmem
            simp only [spineCells, fieldsOf, hnone, HeapKnowledge.descriptorSpine, entriesAt, hg,
              Option.bind_some, spineEntries, Option.getD_some, List.nil_append, List.mem_map,
              Option.some.injEq] at hmem
            obtain ⟨c', hc', rfl⟩ := hmem
            exact Nat.le_trans hge (hcells c' hc').2
          | _ => cases hbuf
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rw [hu] at hbuf; simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
  · intro c hc; simp [spineCells, hfs, hds, entriesAt] at hc

/-- Whether a concrete step-heap region `r` is provably disjoint from an
entry-heap `EffectRegion` `R` using only role invariants (which `RolesPreserved`
transports from `W₀` to `W`). -/
def disjointBaseCross (r : Region) : EffectRegion → Bool
  | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
  | .reach x acc => (EffectRegion.reach x acc).disjointBase r
  | .modState => false
  | .fields => (r.bound.inter KindSet.fieldsAndCells).isEmpty

theorem disjointBaseCross_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {wp : WorldPreds} {entry σ : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwp : wp.FieldOk W₀)
    {r : Region} {R : EffectRegion} (hwf : R.wf = true)
    (hd : disjointBaseCross r R = true) {l : Nat}
    (hlt₀ : l < initial.length) (hlt : l < h.length)
    (hr : r.mem σ h l = true) (hR : R.mem wp entry initial l = true) : False := by
  cases R with
  | base b =>
    simp only [disjointBaseCross, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      obtain ⟨role₀, hrole₀, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ (by simpa [EffectRegion.mem] using hR)
      have hrole' := hroles l role₀ hrole₀
      rw [hrole'] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk2] at this; cases this
    · unfold Region.keysApart at hkd
      split at hkd
      · rename_i a c ha hc
        obtain ⟨role, hrole, hk1⟩ := Region.key_sound hok hσ r ha hr
        obtain ⟨role₀, hrole₀, hk2⟩ := Region.key_sound hok₀ hρ₀ b hc (by simpa [EffectRegion.mem] using hR)
        have hrole' := hroles l role₀ hrole₀
        rw [hrole'] at hrole; cases hrole
        rw [hk1] at hk2; cases hk2
        simp at hkd
      · cases hkd
  | reach x acc =>
    obtain ⟨-, role₀, hrole₀, hk₀, hkey₀⟩ := reachMem_role hok₀ hρ₀ hwf hR
    have hroleW : roleAt W l = some role₀ := hroles l role₀ hrole₀
    simp only [disjointBaseCross, EffectRegion.disjointBase, regionDisjointReach, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      rw [hroleW] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk₀] at this; cases this
    · cases hk : r.key? with
      | none => rw [hk] at hkd; cases hkd
      | some a =>
        rw [hk] at hkd
        obtain ⟨role, hrole, hrk⟩ := Region.key_sound hok hσ r hk hr
        rw [hroleW] at hrole; cases hrole
        obtain ⟨f₁, hf₁, hfeq⟩ := hkey₀ a hrk
        subst hfeq
        simp only [Bool.not_eq_true'] at hkd
        have hc : (AccPath.allKeys acc).contains f₁ = true := List.contains_iff_mem.mpr hf₁
        rw [hc] at hkd; cases hkd
  | modState => simp [disjointBaseCross] at hd
  | fields =>
    obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
    obtain ⟨role₀, hrole₀, hk₀⟩ := isFieldLoc_role (hwp l hR)
    have hrole' := hroles l role₀ hrole₀
    rw [hrole'] at hrole; cases hrole
    have := KindSet.inter_isEmpty hd hk1
    rw [hk₀] at this; cases this

/-! ## Checking a step's footprint against `EffectSpec` -/

/-- Collapse empty-path regions (`path x [] k`, `pathFields x []`, `pathCells x []`)
to their direct equivalents so `EffectRegion.sub` matches rebased regions against
direct spec entries regardless of which form each side uses. -/
def normalizeRegion : Region → Region
  | .path x [] k => .field x k
  | .pathFields x [] => .fields x
  | .pathCells x [] => .cells x
  | r => r

def normalizeEffectRegion : EffectRegion → EffectRegion
  | .base r => .base (normalizeRegion r)
  | r => r

private theorem normalizeRegion_mem (ρ : Env) (h : Heap) (r : Region) (l : Nat) :
    (normalizeRegion r).mem ρ h l = r.mem ρ h l := by
  cases r with
  | path x p k => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathFields x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathCells x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | _ => rfl

private theorem normalizeEffectRegion_mem (wp : WorldPreds) (ρ : Env) (h : Heap) (R : EffectRegion) (l : Nat) :
    (normalizeEffectRegion R).mem wp ρ h l = R.mem wp ρ h l := by
  cases R with
  | base r =>
    simp only [normalizeEffectRegion, EffectRegion.mem]
    exact normalizeRegion_mem ρ h r l
  | reach _ _ | modState | fields => rfl

/-- Syntactic `EffectRegion` inclusion extended with non-spine field regions
inside `.base .allFields` and `.fields` (sound under `HeapOk` + `RootsOk`). -/
def effectRegionSubHeap (r₁ r₂ : EffectRegion) : Bool :=
  EffectRegion.sub r₁ r₂ ||
  match r₁, r₂ with
  | .base r, .base .allFields => r.isNonSpineField
  | .base r, .fields => r.isNonSpineField
  | _, _ => false

theorem nonSpineField_isFieldLoc {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {r : Region} (hnf : r.isNonSpineField = true) {l : Nat} (hlt₀ : l < initial.length)
    (hm : r.mem entry initial l = true) : isFieldLoc W₀ l = true := by
  obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hm
  have hfc : KindSet.fieldsAndCells.contains role.kind = true := by
    cases r with
    | field _ k | path _ _ k =>
      have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
      simpa [Region.bound, Footprints.slotBound, hk] using hbound
    | fields _ | pathFields _ _ =>
      simpa [Region.bound] using hbound
    | _ => simp [Region.isNonSpineField] at hnf
  unfold isFieldLoc
  rw [hrole]
  cases hb : role.base with
  | spine sf =>
    cases sf <;> simp [hb, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells] at hfc
  | _ =>
    simp [hb, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells] at hfc ⊢

theorem nonSpineField_mem_allFields {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {r : Region} (hnf : r.isNonSpineField = true) {l : Nat} (hlt₀ : l < initial.length)
    (hm : r.mem entry initial l = true) : Region.allFields.mem entry initial l = true := by
  have hcls : ClassOk intrinsicClasses entry initial := intrinsicClasses_ok hok₀ hρ₀
  have hcats : r.cats = .values := by
    cases r with
    | field _ k | path _ _ k =>
      have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
      simp [Region.cats, keyClass, hk]
    | fields _ | pathFields _ _ => rfl
    | _ => simp [Region.isNonSpineField] at hnf
  have hcv : (Region.cls .values).mem entry initial l = true := hcls r .values l (by simp [intrinsicClasses, hcats]) hm hlt₀
  have hns : isSpineCell initial l = false := by
    cases hsp : isSpineCell initial l with
    | false => rfl
    | true =>
      obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hm
      obtain ⟨o, helem⟩ := Footprints.HeapOk.isSpineCell_role hok₀ hsp
      rw [helem] at hrole; cases hrole
      have hne : r.bound.contains (Role.owned o .elem).kind = false := by
        cases r with
        | field _ k | path _ _ k =>
          have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
          simp [Region.bound, Footprints.slotBound, hk, Role.kind, Role.owned, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        | fields _ | pathFields _ _ => rfl
        | _ => simp [Region.isNonSpineField] at hnf
      rw [hne] at hbound; cases hbound
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
  simpa [Region.mem, hv, Selector.selects_values] using hcv

theorem effectRegionSubHeap_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap}
    {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l < initial.length, wp.fieldLoc l = isFieldLoc W₀ l)
    {r₁ r₂ : EffectRegion} (hsub : effectRegionSubHeap r₁ r₂ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r₁.mem wp entry initial l = true) :
    r₂.mem wp entry initial l = true := by
  simp only [effectRegionSubHeap, Bool.or_eq_true] at hsub
  rcases hsub with hs | hnf
  · exact EffectRegion.sub_sound (intrinsicClasses_ok hok₀ hρ₀) hs hlt₀ hm
  · cases r₁ with
    | base r =>
      cases r₂ with
      | base r' =>
        cases r' with
        | allFields =>
          exact nonSpineField_mem_allFields hok₀ hρ₀ hnf hlt₀ (by simpa [EffectRegion.mem] using hm)
        | _ => cases hnf
      | fields =>
        have hf := nonSpineField_isFieldLoc hok₀ hρ₀ hnf hlt₀ (by simpa [EffectRegion.mem] using hm)
        simp [EffectRegion.mem, hwpEq l hlt₀, hf]
      | _ => cases hnf
    | _ => cases hnf

/-- Sufficient inclusion check between `EffectSpec`s using `effectRegionSubHeap`. -/
def specCoversHeap (s₁ s₂ : CallEffects.EffectSpec) : Bool :=
  s₁ == s₂ ||
  ((s₁.entries.all fun (r₁, c₁) =>
      s₂.entries.any (fun (r₂, c₂) => effectRegionSubHeap r₁ r₂ && c₁.le c₂) ||
      (c₁.le s₂.dflt && s₂.entries.all fun (r₂, c₂) => c₁.le c₂ || r₁.disjoint r₂)) &&
   s₁.dflt.le s₂.dflt &&
   s₂.entries.all fun (r₂, c₂) =>
      s₁.dflt.le c₂ || s₁.entries.any fun (r₁, _) => effectRegionSubHeap r₂ r₁)

/-- Whether an entry-heap region `r` at change `δ` is permitted by `spec`. -/
def entryRegionFitsSpec (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  spec.entries.any (fun e => δ.le e.2 && effectRegionSubHeap (.base (normalizeRegion r)) (normalizeEffectRegion e.1)) ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || e.1.disjointBase r)

theorem entryRegionFitsSpec_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {r : Region} {δ : Change} (hfit : entryRegionFitsSpec spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r.mem entry initial l = true) :
    δ.le (spec.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  simp only [entryRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true] at hfit
  rcases hfit with (rfl | ⟨e₀, he₀, hle₀, hsub₀⟩) | ⟨hdflt, hall⟩
  · cases spec.bnd wp entry initial l <;> rfl
  · have hmn : (EffectRegion.base (normalizeRegion r)).mem wp entry initial l = true := by
      simpa [EffectRegion.mem, normalizeRegion_mem] using hm
    have hme₀ : e₀.1.mem wp entry initial l = true := by
      rw [← normalizeEffectRegion_mem]
      exact effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub₀ hlt₀ hmn
    have hmem_c : e₀.2 ∈ spec.cov wp entry initial l :=
      List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hme₀⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => rw [hc] at hmem_c; cases hmem_c
    | cons x xs =>
      rw [hc] at hmem_c
      exact change_le_trans_local hle₀ (maxChanges_ge_mem hmem_c)
  · have hcov : ∀ c ∈ spec.cov wp entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem wp entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ hwp hwfE hdisj hlt₀ hm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))

/-- Rebase a step-heap region into entry-heap regions, additionally rebasing
`.viewBuffer s p` along `ev.path s p` into `.viewBuffer x q` when linked. -/
def rebaseForSpec (ev : RebaseEvidence) : Region → List Region
  | .viewBuffer s p =>
    match ev.path s p with
    | some (x, q) => [.viewBuffer x q]
    | none => [.cls .views]
  | r => rebase ev r

/-- Whether a step-heap region `r` at change `δ` fits inside `spec`, either by
cross-world role disjointness against `spec.dflt` or by rebasing `r` via `ev`
into entry-heap regions covered by `spec`. -/
def stepRegionFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || disjointBaseCross r e.1) ||
  (rebaseForSpec ev r).all fun r' => entryRegionFitsSpec spec r' δ

def stepFrameFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => stepRegionFitsSpec spec ev r δ

/-- Pointwise bound entailment for `stepRegionFitsSpec`. -/
theorem stepRegionFitsSpec_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {wp : WorldPreds} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    (hwf : spec.wf = true)
    (hprior : spec.Holds wp entry initial h)
    (hreb : RebaseOk ev σ entry initial h)
    (hrf : stepRegionFitsSpec spec ev r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l]'hlt, List.getElem?_eq_getElem hlt⟩
  simp only [stepRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrf
  rcases hrf with (rfl | ⟨hdflt, hall⟩) | hrebs
  · cases spec.bnd wp entry initial l <;> rfl
  · have hcov : ∀ c ∈ spec.cov wp entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem wp entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (disjointBaseCross_sound hok₀ hρ₀ hok hσ hroles hwp hwfE hdisj hlt₀ hlt hrm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))
  · by_cases hany : spec.bnd wp entry initial l = .any
    · rw [hany]; cases δ <;> rfl
    · have hcat_eq : contentsCategory u = contentsCategory v := by
        obtain ⟨u', hu', hbu⟩ := hprior.2 l v hv
        rw [hu] at hu'; cases hu'
        cases hb : spec.bnd wp entry initial l with
        | any => exact absurd hb hany
        | keep => rw [hb] at hbu; cases hbu; rfl
        | init =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨hnv, hnu⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [nullish, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | scalar =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | extend =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩ | ⟨xs, extra, rfl, rfl, -⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
        | grow =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨xs, ys, rfl, rfl, -⟩ | ⟨_, hvna, huna⟩ | ⟨f, buf, xs, ys, rfl, rfl, -⟩
          · rfl
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
      have hcls_at : ∀ c : Selector, (Region.cls c).mem σ h l = true → (Region.cls c).mem entry initial l = true := by
        intro c hcm
        simp only [Region.mem, hu, hv, Selector.selects] at hcm ⊢
        rwa [← hcat_eq]
      have hcats_at : (Region.cls r.cats).mem entry initial l = true := by
        apply hcls_at
        have hc := hreb.categories r r.cats l rfl hrm hlt
        simpa [Region.mem] using hc
      -- Now show `∃ r' ∈ rebaseForSpec ev r, r'.mem entry initial l = true`!
      have hex : ∃ r' ∈ rebaseForSpec ev r, r'.mem entry initial l = true := by
          cases r with
          | viewBuffer s p =>
            cases he : ev.path s p with
            | none => exact ⟨.cls .views, by simp [rebaseForSpec, he], by simpa [Region.cats] using hcats_at⟩
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.viewBuffer x q, by simp [rebaseForSpec, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              cases hrp : HeapKnowledge.readPath h (σ s) p with
              | none => rw [hrp] at hrm; cases hrm
              | some v0 =>
                rw [hrp, Option.bind_some] at hrm
                have hrp0 := hreb.path he hrp
                rw [hrp0, Option.bind_some]
                have hv0 : RefsOk W₀ v0 := readPath_refsOk_local hok₀ (hρ₀ x) hrp0
                rw [viewBufferOf_of_rolesPreserved hok₀ hok hroles hv0] at hrm
                cases hvb : HeapKnowledge.viewBufferOf initial v0 with
                | none => rw [hvb] at hrm; cases hrm
                | some b =>
                  simp only [hvb] at hrm ⊢
                  cases hg : h[l]? with
                  | none => rw [hg] at hrm; cases hrm
                  | some w =>
                    rw [hg] at hrm
                    cases w with
                    | viewSpine f b' cs =>
                      simp only [beq_iff_eq] at hrm; subst hrm
                      obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt₀ hg
                      simp [hg₀]
                    | _ => cases hrm
          | cls c => exact ⟨.cls c, by simp [rebaseForSpec, rebase], hcls_at c (by simpa [Region.mem] using hrm)⟩
          | all => exact ⟨.all, by simp [rebaseForSpec, rebase], by simpa [Region.mem] using hlt₀⟩
          | allFields =>
            cases hsp : ev.spinesExtendOnly with
            | false =>
              exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hsp], by simpa [Region.cats] using hcats_at⟩
            | true =>
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hsp], ?_⟩
              simp only [Region.mem, hu, hv, Bool.and_eq_true, Bool.not_eq_true'] at hrm ⊢
              have hia : isArr v = false := by
                cases hv' : v with
                | arr _ | viewSpine _ _ _ => cases hu' : u <;> simp_all [contentsCategory, isArr]
                | _ => rfl
              refine ⟨hia, ?_⟩
              cases hisp : isSpineCell initial l with
              | false => rfl
              | true =>
                have := hreb.preserveSpineCells hsp l hlt₀ hisp
                rw [this] at hrm; cases hrm.2
          | field s k =>
            by_cases hfp : ev.freshPath s [] k = true
            · have := hreb.fresh_path hfp (by simpa using hrm); omega
            · simp only [Bool.not_eq_true] at hfp
              by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.field s k)) = true
              · simp only [Bool.and_eq_true, bne_iff_ne] at hw
                have hns := hreb.nonSpineField hw.1.2 (.field s k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
                have hcv : (Region.cls .values).mem entry initial l = true := by
                  have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                  rwa [hcats] at hcats_at
                refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
                simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                simpa [Region.mem, hv, Selector.selects_values] using hcv
              · simp only [Bool.not_eq_true] at hw
                cases he : ev.path s [] with
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he], ?_⟩
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  simpa [Region.mem] using hrm
                | none =>
                  by_cases hka : k == arraySpineKey
                  · have hkeq : k = arraySpineKey := beq_iff_eq.mp hka
                    cases ho : ev.orFreshPath s with
                    | none =>
                      exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, hw, he, hka, ho], by simpa [Region.cats] using hcats_at⟩
                    | some xq =>
                      obtain ⟨x, q⟩ := xq
                      rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                      · refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he, hka, ho], ?_⟩
                        simp only [Region.mem, hrp]; simpa [Region.mem] using hrm
                      · have := hfsp l (by simpa [Region.mem, hkeq] using hrm); omega
                  · have hkf : (k == arraySpineKey) = false := Bool.eq_false_iff.mpr hka
                    have hne : k ≠ arraySpineKey := fun h => hka (beq_iff_eq.mpr h)
                    cases ha : ev.allFieldsOk with
                    | true =>
                      have hns := hreb.nonSpineField ha (.field s k) l (by simp [Region.isNonSpineField, hne]) hrm hlt₀
                      have hcv : (Region.cls .values).mem entry initial l = true := by
                        have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hne]
                        rwa [hcats] at hcats_at
                      refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, he, hkf, ha], ?_⟩
                      simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                      simpa [Region.mem, hv, Selector.selects_values] using hcv
                    | false =>
                      exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, he, hkf, ha], by simpa [Region.cats] using hcats_at⟩
          | fields s =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.fields s)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.fields s) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebaseForSpec, rebase, hw, he], ?_⟩
                simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                simpa [Region.mem] using hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.fields s) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebaseForSpec, rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | path s p k =>
            have hfp : ev.freshPath s p k = false := by
              cases hfs : ev.freshPath s p k
              · rfl
              · have := hreb.fresh_path hfs hrm; omega
            by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.path s p k)) = true
            · simp only [Bool.and_eq_true, bne_iff_ne] at hw
              have hns := hreb.nonSpineField hw.1.2 (.path s p k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
              have hcv : (Region.cls .values).mem entry initial l = true := by
                have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                rwa [hcats] at hcats_at
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.mem, hv, Selector.selects_values] using hcv
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                by_cases hpka : (p.isEmpty && (k == arraySpineKey)) = true
                · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hpka
                  obtain ⟨rfl, rfl⟩ := hpka
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls (keyClass arraySpineKey), by simp [rebaseForSpec, rebase, hfp, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                    · refine ⟨.path x q arraySpineKey, by simp [rebaseForSpec, rebase, hfp, he, ho], ?_⟩
                      simp only [Region.mem, hrp]; simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    · have := hfsp l (by simpa [Region.mem, HeapKnowledge.readPath] using hrm); omega
                · have hpf : (p.isEmpty && (k == arraySpineKey)) = false := Bool.eq_false_iff.mpr hpka
                  by_cases ha : (k != arraySpineKey && ev.allFieldsOk) = true
                  · simp only [Bool.and_eq_true, bne_iff_ne] at ha
                    have hns := hreb.nonSpineField ha.2 (.path s p k) l (by simp [Region.isNonSpineField, ha.1]) hrm hlt₀
                    have hcv : (Region.cls .values).mem entry initial l = true := by
                      have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, ha.1]
                      rwa [hcats] at hcats_at
                    refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, he, hpf, ha.1, ha.2], ?_⟩
                    simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                    simpa [Region.mem, hv, Selector.selects_values] using hcv
                  · simp only [Bool.not_eq_true] at ha
                    exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, he, hpf, ha], by simpa [Region.cats] using hcats_at⟩
          | pathFields s p =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.pathFields s p)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.pathFields s p) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebaseForSpec, rebase, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.pathFields s p) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebaseForSpec, rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | cells s =>
            by_cases hfc : ev.freshCells s [] = true
            · have := hreb.freshCells s [] hfc (σ s) rfl l (by simpa [Region.mem] using hrm); omega
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s [] with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, hcf], ?_⟩
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  have hcf' := hreb.cellsFrom s [] hcf (σ s) rfl l hmemc hlt₀
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  exact decide_eq_true hcf'
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases ho : ev.orFreshPath s with
                | none =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                  · refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, ho], ?_⟩
                    simp only [Region.mem, hrp]
                    exact decide_eq_true (hcf' l hmemc hlt₀)
                  · have := hfc' l hmemc; omega
          | pathCells s p =>
            by_cases hfc : ev.freshCells s p = true
            · simp only [Region.mem] at hrm
              split at hrm
              · rename_i v0 hv0
                have := hreb.freshCells s p hfc v0 hv0 l (by simpa using hrm); omega
              · cases hrm
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s p with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, hcf], ?_⟩
                  simp only [Region.mem] at hrm ⊢
                  split at hrm
                  · rename_i v0 hv0
                    rw [hreb.path he hv0]
                    exact decide_eq_true (hreb.cellsFrom s p hcf v0 hv0 l (by simpa using hrm) hlt₀)
                  · cases hrm
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases hp0 : p.isEmpty with
                | true =>
                  have hp_nil : p = [] := List.isEmpty_iff.mp hp0
                  subst hp_nil
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                    · refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, ho], ?_⟩
                      simp only [Region.mem, hrp]
                      exact decide_eq_true (hcf' l hmemc hlt₀)
                    · have := hfc' l hmemc; omega
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hp0], by simpa [Region.cats] using hcats_at⟩
          | spine s p =>
            cases he : ev.path s p with
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.spine x q, by simp [rebaseForSpec, rebase, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              split at hrm
              · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
              · cases hrm
            | none =>
              exact ⟨.cls .spines, by simp [rebaseForSpec, rebase, he], by simpa [Region.cats] using hcats_at⟩
          | elemSpines s p =>
            exact ⟨.cls .arrays, by simp [rebaseForSpec, rebase], by simpa [Region.cats] using hcats_at⟩
      obtain ⟨r', hr'm, hr'mem⟩ := hex
      exact entryRegionFitsSpec_sound hok₀ hρ₀ hwpEq hwf (List.all_eq_true.mp hrebs r' hr'm) hlt₀ hr'mem

/-- **Soundness of `stepFrameFitsSpec`**: if `spec.Holds wp entry initial h` and a
step satisfies `Post Φ σ h h'` with valid rebasing evidence `ev` and preserved
roles `RolesPreserved W₀ W`, then `spec.Holds wp entry initial h'`. -/
theorem stepFrameFitsSpec_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {wp : WorldPreds} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    (hwf : spec.wf = true)
    (hprior : spec.Holds wp entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hfit : stepFrameFitsSpec spec ev Φ = true) :
    spec.Holds wp entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm =>
    stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles hwpEq hwf hprior hreb (List.all_eq_true.mp hfit (r, δ) hmem) hlt₀ hrm

/-- Whether `spec` has a `.modState` entry permitting change `δ`. -/
def specAllowsModState (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun (R, c) => R == .modState && δ.le c

/-- Whether `spec` has a `.fields` entry permitting change `δ`. -/
def specAllowsFields (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun (R, c) => R == .fields && δ.le c

/-- Whether a step-heap region `r` at change `δ` writes only to object fields /
closure cells (`r.isNonSpineField`) and `spec` permits `δ` on `.fields`. -/
def stepRegionFitsFields (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  specAllowsFields spec δ && r.isNonSpineField

/-- Whether a step-heap region `r` at change `δ` writes only to a module-confined
or fresh slot (`pre.modOwned` for own fields, `pre.modOwnedArr` for array spines
and element cells) and `spec` permits `δ` on `.modState`. -/
def stepRegionFitsMod (spec : CallEffects.EffectSpec) (slotOf : Nat → Option Nat)
    (pre : SpecNode) (r : Region) (δ : Change) : Bool :=
  specAllowsModState spec δ &&
  match r with
  | .field p _ | .fields p | .path p [] _ | .pathFields p [] =>
    (slotOf p).any pre.modOwned.contains
  | .spine p [] | .cells p | .pathCells p [] =>
    (slotOf p).any pre.modOwnedArr.contains
  | .viewBuffer p [] =>
    (slotOf p).any pre.modOwnedView.contains
  | _ => false

/-- Whether a step-heap region `r` writes only own fields of a freshly allocated
object (`pre.freshObj`) or a freshly allocated typed-array view buffer
(`pre.freshView`), whose locations all lie at or above `initial.length`. -/
def stepRegionFreshObj (slotOf : Nat → Option Nat) (pre : SpecNode) (r : Region) : Bool :=
  match r with
  | .field p _ | .fields p | .path p [] _ | .pathFields p [] =>
    (slotOf p).any pre.freshObj.contains
  | .viewBuffer p [] =>
    (slotOf p).any fun s => pre.freshView.contains (s, [])
  | _ => false

/-- Whether every entry of `Φ` fits `spec` either via `stepRegionFreshObj`
(fresh local object, vacuous below `initial.length`), `stepRegionFitsMod`
(module-confined / fresh target covered by `.modState`), `stepRegionFitsFields`
(non-spine field region covered by `.fields`), or `stepRegionFitsSpec`. -/
def stepFrameFitsSpecMod (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (slotOf : Nat → Option Nat) (pre : SpecNode) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) =>
    stepRegionFreshObj slotOf pre r || stepRegionFitsMod spec slotOf pre r δ ||
    stepRegionFitsFields spec r δ || stepRegionFitsSpec spec ev r δ

theorem option_any_eq_true {α : Type} {o : Option α} {p : α → Bool}
    (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem freshObjectAt_not_old_field {b : Nat} {v : Val} {k : PropKey} {l : Nat}
    (hfo : FreshObjOrInert b v) (hlt : l < b) (hrm : (fieldsOf v).lookup k == some l) : False := by
  rcases hfo with ⟨⟨fs, cd, oid, rfl⟩, hown⟩ | ⟨hf, _⟩
  · simp only [fieldsOf, beq_iff_eq] at hrm
    have hmem : l ∈ ownOf (.objAt fs cd oid) := List.mem_map.mpr ⟨(k, l), lookup_mem_pair hrm, rfl⟩
    have := hown l hmem; omega
  · rw [hf] at hrm; cases hrm

theorem freshObjectAt_not_old_fields {b : Nat} {v : Val} {l : Nat}
    (hfo : FreshObjOrInert b v) (hlt : l < b) (hrm : l ∈ fieldLocs v) : False := by
  rcases hfo with ⟨⟨fs, cd, oid, rfl⟩, hown⟩ | ⟨hf, _⟩
  · simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter] at hrm
    obtain ⟨⟨k, l'⟩, ⟨hmem_fs, -⟩, rfl⟩ := hrm
    have hmem : l' ∈ ownOf (.objAt fs cd oid) := List.mem_map.mpr ⟨(k, l'), hmem_fs, rfl⟩
    have := hown l' hmem; omega
  · simp [fieldLocs, hf] at hrm

theorem stepRegionFreshObj_impossible {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env}
    {slotOf : Nat → Option Nat} {pre : SpecNode} {r : Region}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ j, (j, []) ∈ pre.freshView → FreshViewOrInert initial.length h (ρ j))
    (hfr : stepRegionFreshObj slotOf pre r = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) : False := by
  cases r with
  | field p k =>
    obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
    have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
    exact freshObjectAt_not_old_field h hlt₀ (by simpa [Region.mem] using hrm)
  | fields p =>
    obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
    have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
    exact freshObjectAt_not_old_fields h hlt₀ (by simpa [Region.mem] using hrm)
  | path p q k =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      exact freshObjectAt_not_old_field h hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
    | cons _ _ => cases hfr
  | pathFields p q =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      exact freshObjectAt_not_old_fields h hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
    | cons _ _ => cases hfr
  | viewBuffer p q =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfv s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      have hfalse := FreshViewOrInert.no_old_viewBuffer hok₀ hok hroles (σ := σ) (p := p) h hlt₀
      rw [hfalse] at hrm; cases hrm
    | cons _ _ => cases hfr
  | _ => cases hfr

theorem stepRegionFitsMod_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {initial h : Heap}
    {entry ρ σ : Env} {spec : CallEffects.EffectSpec} {slotOf : Nat → Option Nat}
    {pre : SpecNode} {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hfit : stepRegionFitsMod spec slotOf pre r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  simp only [stepRegionFitsMod, specAllowsModState, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at hfit
  obtain ⟨⟨⟨R, c⟩, hmemE, rfl, hle⟩, hreg⟩ := hfit
  have hconf : isConfined W₀ l = true := by
    cases r with
    | field p k =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hmo s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.field_mem_confined hlt₀ hrm
    | fields p =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hmo s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.fields_mem_confined hlt₀ hrm
    | path p q k =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmo s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.field_mem_confined (h := h) hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | pathFields p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmo s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.fields_mem_confined (h := h) hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | spine p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hma s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.spine_mem_confined hlt₀ hrm
      | cons _ _ => cases hreg
    | cells p =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hma s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.cells_mem_confined hlt₀ hrm
    | pathCells p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hma s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.cells_mem_confined hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | viewBuffer p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmv s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.viewBuffer_mem_confined hok₀ hok hroles hlt₀ hrm
      | cons _ _ => cases hreg
    | _ => cases hreg
  exact effectSpec_bnd_ge_of_modState hmemE hle hconf

private theorem effectSpec_bnd_ge_of_fields {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {δ c : Change} {l : Nat}
    (hmem : (.fields, c) ∈ spec.entries) (hle : δ.le c = true) (hf : isFieldLoc W₀ l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  have hmc : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial l :=
    List.mem_map.mpr ⟨(.fields, c), List.mem_filter.mpr ⟨hmem, by simp [EffectRegion.mem, WorldPreds.ofWorld, hf]⟩, rfl⟩
  unfold EffectSpec.bnd
  cases hcs : spec.cov (WorldPreds.ofWorld W₀) entry initial l with
  | nil => rw [hcs] at hmc; cases hmc
  | cons x xs => rw [hcs] at hmc; exact change_le_trans_local hle (maxChanges_ge_mem hmc)

private theorem stepRegionFitsFields_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hlen : initial.length ≤ h.length)
    (hfit : stepRegionFitsFields spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  simp only [stepRegionFitsFields, specAllowsFields, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hfit
  obtain ⟨⟨⟨R, c⟩, hmemE, rfl, hle⟩, hnf⟩ := hfit
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hlen
  have hfW : isFieldLoc W l = true := nonSpineField_isFieldLoc hok hσ hnf hlt hrm
  have hf0 : isFieldLoc W₀ l = true := by rw [← rolesPreserved_isFieldLoc hok₀ hroles l hlt₀]; exact hfW
  exact effectSpec_bnd_ge_of_fields hmemE hle hf0

theorem stepFrameFitsSpecMod_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {slotOf : Nat → Option Nat} {pre : SpecNode} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ j, (j, []) ∈ pre.freshView → FreshViewOrInert initial.length h (ρ j))
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hfit : stepFrameFitsSpecMod spec ev slotOf pre Φ = true) :
    spec.Holds (WorldPreds.ofWorld W₀) entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm => by
    have h1 := List.all_eq_true.mp hfit (r, δ) hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with ((hfr | hm) | hfl) | hs
    · exact False.elim (stepRegionFreshObj_impossible hok₀ hok hroles hslot hfo hfv hfr hlt₀ hrm)
    · exact stepRegionFitsMod_le hok₀ hok hroles hslot hmo hma hmv hm hlt₀ hrm
    · exact stepRegionFitsFields_le hok₀ hok hσ hroles hprior.1 hfl hlt₀ hrm
    · exact stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles (fun _ => rfl) hwf hprior hreb hs hlt₀ hrm


end Verification.EffectSpecCheck
