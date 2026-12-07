module

public import Verification.Semantics.Reach.Confinement
public import Verification.Programs.PromiseCalls
public import Verification.Programs.Parametricity
public import Verification.Programs.GraphCode
public import Verification.Programs.CertificateProducer

@[expose] public section

/-! # Checked local-object confinement

An untrusted per-node confinement table (`Table`) assigns each graph label `l`
four slot lists (`NodeConf`) over its claim context `0 .. width - 1`:
- `owned`: slots whose own non-spine field locations lie in `Priv`;
- `ownedArr`: slots whose spine location and element cells lie in `Priv`;
- `ownedSpines`: slots holding a fresh `.arr` spine whose cells lie in `Priv`;
- `holders`: a superset of all slots `< width` whose value may directly reach
  `Priv`.

`Table.framedNodes` lists labels whose expression mentions no slot in `holders`
(`freeSlotsNotIn width 0 pre.holders node.expression = true`); at each such
node, `Table.framed` supplies `Confinement.confinedFootprint pre.owned pre.ownedArr`
so the single pass keeps every index fact, cell fact and read link over those
confined objects across arbitrary-effect calls (including `top`).

`checkNode` checks each visited node's transition against its checked step
derivation (`derivChecked`) and outgoing edges (`edgeOk`). `checkNode_sound`
proves `ConfinedAt` preservation on normal and exceptional exits and discharges
`Footprints.Supported` at every framed node via
`Confinement.steps_confined_unreachable`, `Confinement.closedOut_of_keep_outside`,
and `PromiseCalls.callerFrame_post`, with zero client trust. -/
namespace Verification.LocalConfinement

open Verification Footprints HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates CertificateProducer
open Verification.TolerantFrames.Reach
open Verification.Confinement

/-- Per-node confinement state over the node's entry slots `0 .. width - 1`. -/
structure NodeConf where
  owned : List Nat := []
  ownedArr : List Nat := []
  ownedSpines : List Nat := []
  holders : List Nat := []
  /-- Slots whose values satisfy `ModuleOwnership.DirectOldPublic W₀ h₀`
  (every direct heap reference lies in `[0, h₀.length)` with `owner = none`). -/
  publicSlots : List Nat := []
  /-- Slots whose every own field location (including `arraySpineKey`) lies at
  or above `h₀.length`. Heap-independent: survives every step and loop. -/
  freshFields : List Nat := []
  /-- Slots whose values satisfy `ModuleOwnership.DirectOldPublic W₀ h₀`
  (heap-independent: survives every step, even after `OldPublicClosed` drops). -/
  directPublic : List Nat := []
  /-- Slots whose values lie in a closed public location set `ClosedPublic W h Cl`
  (disjoint from `isConfined W`), surviving plain allocations and `PreservesClosedPublic` calls. -/
  noConfined : List Nat := []
  /-- Entry slots (and `.var` copies) whose own field locations are module-confined
  (`isConfined W loc = true`), heap-independent across steps and worlds. -/
  modConfined : List Nat := []
  /-- Slots whose own array spine (if any) and every element cell listed by that
  spine carry `owner = none` (`isConfined W loc = false`), surviving spine-keeping
  calls and plain-new array pushes regardless of stored element values. -/
  publicCells : List Nat := []
  /-- Entry slots (and `.var` copies) holding module-confined `let` binding cells
  (`ConfinedKind.cell`) whose stored `.value` field is always a `PublicValue`. -/
  modCells : List Nat := []
  /-- Entry slots (and `.var` copies) holding module-confined factory closures
  (`ConfinedKind.closure`, e.g. `lazyRegExp`) whose calls mutate only module-confined state. -/
  modClosure : List Nat := []
  /-- Slots whose own array spine (if any) carries `owner = none`
  (`isConfined W s = false`), a monotone world property preserved across all steps. -/
  publicSpines : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted confinement proposal for a function's graph. -/
structure Table where
  nodes : Array NodeConf
  framedNodes : List Nat := []
  allocPriv : List Nat := []
  outsideNodes : List (Nat × Nat) := []
  /-- Optional module-confined entry holder slots; when `some mh`, the walk
  assumes `EntryPublic width mh` at `start` and checks `publicSlots` and
  `modOutsideNodes`. -/
  modHolders : Option (List Nat) := none
  /-- Call nodes `(l, sp)` framed by a closed `EffectSpec` `sp` over
  `publicSlots` and local confined slots. -/
  modOutsideNodes : List (Nat × CallEffects.EffectSpec) := []
  /-- Per-node direct-public `@stable` paths `(x, p)` certified at `(l, sp) ∈ modOutsideNodes`
  (depth `≤ 2`, rooted at `x ∈ directPublic`). -/
  modOutsidePaths : List (Nat × List (Nat × List String)) := []
  /-- When `some (np, needRes)`, this table additionally certifies callee-side
  `ClosedPublic` preservation for parameter slots `0 .. np - 1` (requiring a
  public return value when `needRes = true`, or heap-only preservation when
  `needRes = false`). -/
  preservesPublicParams : Option (Nat × Bool) := none
  /-- Entry slots whose fields are module-confined (`r.confinedEntry.modOwned`). -/
  modConfinedEntry : List Nat := []
  /-- Labels from which no `.ret` continuation is reachable (e.g. `try/finally`
  rethrow blocks): `NoConfinedAt` holds vacuously at these labels, allowing
  throw-only handlers when certifying `preservesPublic`. -/
  throwOnly : List Nat := []
  /-- Call nodes `(l, fr)` whose checked normal caller frame `fr` (`PromiseCalls.callerFrame`)
  is combined with `modOutsideNodes` via Rule Meet (`FrameSpec.coversUnion`). -/
  callFrameNodes : List (Nat × Footprint) := []
  /-- Entry slots holding module-confined `let` binding cells (`r.confinedEntry.modCells`)
  whose stored `.value` field is always a `PublicValue`. -/
  modCellsEntry : List Nat := []
  /-- Entry slots holding module-confined factory closures (`r.confinedEntry.modClosure`)
  whose calls mutate only module-confined state (`ConfinedClosure`). -/
  modClosureEntry : List Nat := []
  /-- When `true`, `Priv` is flat (`AllHeapNoPriv h Priv`: no heap location —
  inside or outside `Priv` — stores a reference into `Priv`), so reading a field
  of an owned `let` cell never taints `holders` and `let` cells never escape
  when their values are passed to calls or returned. -/
  flatPriv : Bool := false
  deriving DecidableEq, Repr

def Table.at (t : Table) (l : Nat) : NodeConf :=
  t.nodes.getD l {}

def Table.directPathsAt (t : Table) (l : Nat) : List (Nat × List String) :=
  ((t.modOutsidePaths.find? (·.1 == l)).map (·.2)).getD []

/-- The frame support specs induced by `t` at label `l`, combining local
confined footprints, outside-of-holders specs, and closed `@state` specs. -/
def Table.specsAt (t : Table) (l : Nat) : List FrameSpec :=
  let nc := t.at l
  let s1 :=
    if t.framedNodes.contains l && !(nc.owned.isEmpty && nc.ownedArr.isEmpty) then
      [.footprint (confinedFootprint nc.owned nc.ownedArr)]
    else []
  let s2 := (t.outsideNodes.filter (·.1 == l)).filterMap fun (_, w) =>
    if nc.owned.isEmpty && nc.ownedArr.isEmpty then none
    else some (.outside w nc.holders)
  let s3 := (t.modOutsideNodes.filter (·.1 == l)).filterMap fun (_, sp) =>
    if nc.publicSlots.isEmpty then none
    else some (.modSpec sp nc.publicSlots nc.owned nc.ownedArr nc.freshFields)
  s1 ++ s2 ++ s3

/-- Base frame support specs induced by `t` at label `l` for polymorphic runs
(including direct-public `@stable` paths `modOutsidePaths`, without `noConfined`). -/
def Table.specsAtPolyBase (t : Table) (l : Nat) : List FrameSpec :=
  let nc := t.at l
  let s1 :=
    if t.framedNodes.contains l && !(nc.owned.isEmpty && nc.ownedArr.isEmpty) then
      [.footprint (confinedFootprint nc.owned nc.ownedArr)]
    else []
  let s2 := (t.outsideNodes.filter (·.1 == l)).filterMap fun (_, w) =>
    if nc.owned.isEmpty && nc.ownedArr.isEmpty then none
    else some (.outside w nc.holders)
  let dpaths := t.directPathsAt l
  let s3 := (t.modOutsideNodes.filter (·.1 == l)).filterMap fun (_, sp) =>
    if nc.publicSlots.isEmpty && dpaths.isEmpty then none
    else some (.modSpec sp nc.publicSlots nc.owned nc.ownedArr nc.freshFields dpaths)
  s1 ++ s2 ++ s3

/-- Full frame support specs induced by `t` at label `l` for non-polymorphic
runs, including direct-public `@stable` paths (`modOutsidePaths`) and closed-public
slots (`noConfined`). -/
def Table.specsAtFull (t : Table) (l : Nat) : List FrameSpec :=
  let nc := t.at l
  let s1 :=
    if t.framedNodes.contains l && !(nc.owned.isEmpty && nc.ownedArr.isEmpty) then
      [.footprint (confinedFootprint nc.owned nc.ownedArr)]
    else []
  let s2 := (t.outsideNodes.filter (·.1 == l)).filterMap fun (_, w) =>
    if nc.owned.isEmpty && nc.ownedArr.isEmpty then none
    else some (.outside w nc.holders)
  let dpaths := t.directPathsAt l
  let ncList := if t.modHolders.isSome && t.modConfinedEntry.isEmpty then nc.noConfined else []
  let s3 := (t.modOutsideNodes.filter (·.1 == l)).filterMap fun (_, sp) =>
    if nc.publicSlots.isEmpty && dpaths.isEmpty && ncList.isEmpty && nc.publicCells.isEmpty && nc.publicSpines.isEmpty then none
    else some (.modSpec sp nc.publicSlots nc.owned nc.ownedArr nc.freshFields dpaths ncList nc.publicCells nc.publicSpines)
  let s4 := (t.callFrameNodes.filter (·.1 == l)).map fun (_, fr) =>
    .modSpec (CallEffects.EffectSpec.ofFootprint fr) []
  s1 ++ s2 ++ s3 ++ s4

/-- The `SinglePass.framed` list induced by `t`, combining all support specs
per framed label so no spec shadows another under `SinglePass.framedAt`. -/
def Table.framed (t : Table) : List (Nat × List FrameSpec) :=
  let ls := (t.framedNodes ++ t.outsideNodes.map (·.1) ++ t.modOutsideNodes.map (·.1)).eraseDups
  ls.filterMap fun l =>
    let ss := t.specsAt l
    if ss.isEmpty then none else some (l, ss)

/-- Base `SinglePass.framed` list induced by `t` for polymorphic runs. -/
def Table.framedPolyBase (t : Table) : List (Nat × List FrameSpec) :=
  let ls := (t.framedNodes ++ t.outsideNodes.map (·.1) ++ t.modOutsideNodes.map (·.1)).eraseDups
  ls.filterMap fun l =>
    let ss := t.specsAtPolyBase l
    if ss.isEmpty then none else some (l, ss)

/-- Full `SinglePass.framed` list induced by `t` for non-polymorphic runs. -/
def Table.framedFull (t : Table) : List (Nat × List FrameSpec) :=
  let ls := (t.framedNodes ++ t.outsideNodes.map (·.1) ++ t.modOutsideNodes.map (·.1) ++ t.callFrameNodes.map (·.1)).eraseDups
  ls.filterMap fun l =>
    let ss := t.specsAtFull l
    if ss.isEmpty then none else some (l, ss)

def NodeConf.shift (nc : NodeConf) : NodeConf :=
  { owned := nc.owned.map (· + 1)
    ownedArr := nc.ownedArr.map (· + 1)
    ownedSpines := nc.ownedSpines.map (· + 1)
    holders := nc.holders.map (· + 1)
    publicSlots := nc.publicSlots.map (· + 1)
    freshFields := nc.freshFields.map (· + 1)
    directPublic := nc.directPublic.map (· + 1)
    noConfined := nc.noConfined.map (· + 1) }

/-! ## Inert types (values with no heap references or code) -/

/-- Whether a normalized clause admits only primitive (`Reach.Inert`) values. -/
def inertClause {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .bool | .boolLit _ | .num | .numLit _ | .undef
  | .str | .strLit _ | .bigint | .symbol | .bigintLit _ | .symbolLit _
  | .numIn _ | .strIn _ | .int => true
  | _ => false

/-- Whether every value of type `A` in `G` is `Reach.Inert`. -/
def inertTy [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all inertClause

theorem inertClause_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (List ι)} {n W v}
    (hc : inertClause c = true) (hv : clauseSem G c n W v) : Inert allC v := by
  replace hv := hv.1
  cases c <;> simp only [inertClause, reduceCtorEq] at hc
  case nul =>
    have : v = .nul := by simpa [PositiveNormalization.semWithArgsWith, nulT] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bool =>
    have : v = .tru ∨ v = .fls := by simpa [PositiveNormalization.semWithArgsWith, boolT] using hv
    rcases this with rfl | rfl <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case boolLit b =>
    have : v = if b then .tru else .fls := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; cases b <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case num =>
    obtain ⟨b, rfl⟩ : ∃ b, v = .num b := by simpa [PositiveNormalization.semWithArgsWith, numT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case numLit b =>
    have : v = .num b := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case undef =>
    have : v = .undef := by simpa [PositiveNormalization.semWithArgsWith, undefT] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case str =>
    obtain ⟨s, rfl⟩ : ∃ s, v = .str s := by simpa [PositiveNormalization.semWithArgsWith, strT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case strLit s =>
    have : v = .str s := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bigint =>
    obtain ⟨i, rfl⟩ : ∃ i, v = .bigint i := by simpa [PositiveNormalization.semWithArgsWith, bigintT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case symbol =>
    obtain ⟨i, rfl⟩ : ∃ i, v = .sym i := by simpa [PositiveNormalization.semWithArgsWith, symbolT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bigintLit i =>
    have : v = .bigint i := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case symbolLit i =>
    have : v = .sym i := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case numIn S =>
    obtain ⟨b, -, rfl⟩ : ∃ b ∈ S, v = .num b := by simpa [PositiveNormalization.semWithArgsWith] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case strIn S =>
    obtain ⟨s, -, rfl⟩ : ∃ s ∈ S, v = .str s := by simpa [PositiveNormalization.semWithArgsWith] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case int =>
    obtain ⟨b, rfl, -⟩ : ∃ b, v = .num b ∧ SafeIntegers.safeIntOfBits b ≠ none := by
      simpa [PositiveNormalization.semWithArgsWith, PositiveNormalization.intT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩

theorem inertTy_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W v}
    (hi : inertTy G A = true) (hv : meaning G A n W v) : Inert allC v := by
  simp only [inertTy, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨hplain, hall⟩ := hi
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hplain n W v).mp hv
  exact inertClause_sound (hall c hcm) hsem

theorem inertTy_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι) (A : Ty ι) :
    inertTy (reassign G η) A = inertTy G A := rfl

/-- Whether a normalized clause excludes typed-array views (`descriptorSpine v = none`). -/
def nonViewClause {α : Type} : PositiveNormalization.Clause α → Bool
  | .refs .. | .dict .. => true
  | c => inertClause c

/-- Whether every value of type `A` in `G` has `HeapKnowledge.descriptorSpine v = none`. -/
def nonViewTy [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all nonViewClause

theorem nonViewClause_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (List ι)} {n W v}
    (hc : nonViewClause c = true) (hv : clauseSem G c n W v) :
    HeapKnowledge.descriptorSpine v = none := by
  cases c with
  | refs _ _ _ _ _ _ _ =>
    obtain ⟨flds, oid, hv_eq, -⟩ := hv.1.1.1
    rw [hv_eq]; rfl
  | dict _ _ _ _ _ _ _ _ _ =>
    obtain ⟨flds, oid, hv_eq, -⟩ := hv.1.1.1
    rw [hv_eq]; rfl
  | _ =>
    simp only [nonViewClause] at hc
    have hi := inertClause_sound hc hv
    have h0 := hi.1 .view
    simpa [TolerantFrames.Reach.next] using h0

theorem nonViewTy_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W v}
    (h : nonViewTy G A = true) (hv : meaning G A n W v) :
    HeapKnowledge.descriptorSpine v = none := by
  simp only [nonViewTy, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hplain, hall⟩ := h
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hplain n W v).mp hv
  exact nonViewClause_sound (hall c hcm) hsem

theorem nonViewTy_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι) (A : Ty ι) :
    nonViewTy (reassign G η) A = nonViewTy G A := rfl

/-! ## Bounded `HoldersCover` and free-slot checks -/

/-- Every slot `< width` outside `holders` holds a value with `NoPriv Priv`. -/
def HoldersCoverB (width : Nat) (ρ : Env) (holders : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y)

mutual
/-- Executable check that every free slot of `t` at depth `d` is `< width` and
lies outside `holders`. -/
def freeSlotsNotIn (width d : Nat) (holders : List Nat) : Tm → Bool
  | .var i => i < d || (i - d < width && !holders.contains (i - d))
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | .objAt _ .absent _ => true
  | .makeAt .absent _ args => freeSlotsNotInAll width d holders args
  | .objAt _ (.bound t r pre) _ =>
      freeSlotsNotIn width d holders t && freeSlotsNotIn width d holders r && freeSlotsNotInAll width d holders pre
  | .makeAt (.bound t r pre) _ args =>
      freeSlotsNotIn width d holders t && freeSlotsNotIn width d holders r &&
      freeSlotsNotInAll width d holders pre && freeSlotsNotInAll width d holders args
  | .objAt _ (.graph _ _ _ _ caps _ _ _) _ => freeSlotsNotInAll width d holders caps
  | .makeAt (.graph _ _ _ _ caps _ _ _) _ args =>
      freeSlotsNotInAll width d holders caps && freeSlotsNotInAll width d holders args
  | .letE a b => freeSlotsNotIn width d holders a && freeSlotsNotIn width (d + 1) holders b
  | .invoke f r args =>
      freeSlotsNotIn width d holders f && freeSlotsNotIn width d holders r && freeSlotsNotInAll width d holders args
  | .construct f args => freeSlotsNotIn width d holders f && freeSlotsNotInAll width d holders args
  | .writeAt _ a b | .arith _ a b | .elemAt a b | .indexAt a b | .merge _ a b | .makeKey a b =>
      freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => freeSlotsNotIn width d holders a
  | .setElem a b c =>
      freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b && freeSlotsNotIn width d holders c
  | .arrLit args => freeSlotsNotInAll width d holders args
  | .ite c a b =>
      freeSlotsNotIn width d holders c && freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b
  | _ => false

def freeSlotsNotInAll (width d : Nat) (holders : List Nat) : List Tm → Bool
  | [] => true
  | a :: as => freeSlotsNotIn width d holders a && freeSlotsNotInAll width d holders as
end

private theorem freeSlotsNotInAll_iff (width d : Nat) (holders : List Nat) :
    ∀ xs, freeSlotsNotInAll width d holders xs = true ↔ ∀ a ∈ xs, freeSlotsNotIn width d holders a = true
  | [] => by simp [freeSlotsNotInAll]
  | a :: as => by
    simp only [freeSlotsNotInAll, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [freeSlotsNotInAll_iff width d holders as]

theorem freeSlotsNotIn_sound {width : Nat} {holders : List Nat}
    {P : Nat → Prop} (hh : ∀ y, y < width → y ∉ holders → P y) :
    ∀ (t : Tm) (d : Nat), freeSlotsNotIn width d holders t = true → FreeSlotsOk d P t := by
  intro t
  induction t using Tm.induct
  case var i =>
    intro d h
    simp only [FreeSlotsOk]
    intro hge
    simp only [freeSlotsNotIn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with hlt | ⟨hltw, hnm⟩
    · omega
    · exact hh (i - d) hltw (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)
  case invoke f r args ihf ihr iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨ihf d h.1.1, ihr d h.1.2, fun a ha => iha a ha d (h.2 a ha)⟩
  case construct f args ihf iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨ihf d h.1, fun a ha => iha a ha d (h.2 a ha)⟩
  case letE a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb (d + 1) h.2⟩
  case objBound fs oid t r pre iht ihr ihp =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨iht d h.1.1, ihr d h.1.2, fun a ha => ihp a ha d (h.2 a ha)⟩
  case makeBound t r pre ns args iht ihr ihp iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨iht d h.1.1.1, ihr d h.1.1.2, fun a ha => ihp a ha d (h.1.2 a ha), fun a ha => iha a ha d (h.2 a ha)⟩
  case alloc ns args iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => iha a ha d (h a ha)
  case objGraph fs oid n E K st caps k r comp _ ihc =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => ihc a ha d (h a ha)
  case makeGraph n E K st caps k r comp ns args _ ihc iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨fun a ha => ihc a ha d (h.1 a ha), fun a ha => iha a ha d (h.2 a ha)⟩
  case arrLit args iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => iha a ha d (h a ha)
  case setElem a b c iha ihb ihc =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1.1, ihb d h.1.2, ihc d h.2⟩
  case ite c a b ihc iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨ihc d h.1.1, iha d h.1.2, ihb d h.2⟩
  case write f a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case arith op a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case elemAt a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case index a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case merge dr a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case makeKey a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case read f a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case test k a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case lenOf a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case spread a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case throw a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  all_goals
    intro d h
    simp [freeSlotsNotIn, FreeSlotsOk] at h ⊢

/-! ## Confined-effect footprints -/

/-- Whether a footprint modifies only locations inside `owned` (non-spine fields)
or `ownedArr` (cells, or spines at `≤ .grow`). Every other location is strictly
`.keep` (necessary because `InitStep` and `ScalarStep` admit object values). -/
def frameConfined (owned ownedArr : List Nat) (Φ : Footprint) : Bool :=
  Φ.all fun (R, δ) =>
    δ == .keep ||
    owned.any (fun x => regionSub R (.fields x)) ||
    ownedArr.any (fun x => regionSub R (.cells x)) ||
    (δ != .any && ownedArr.any (fun x => regionSub R (.spine x [])))

/-- Normalize empty-path `Footprints.Region` variants to their canonical direct forms
(`.field`, `.fields`, `.cells`), preserving `Region.mem` identically. -/
def normalizeBaseRegion : Region → Region
  | .path x [] k => .field x k
  | .pathFields x [] => .fields x
  | .pathCells x [] => .cells x
  | r => r

private theorem normalizeBaseRegion_mem (r : Region) (ρ : Env) (h : Heap) (l : Nat) :
    (normalizeBaseRegion r).mem ρ h l = r.mem ρ h l := by
  cases r with
  | path x p k =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | pathFields x p =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | pathCells x p =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | _ => rfl

/-- Convert a `.keep`-default `EffectSpec` whose non-`keep` entries are all `.base`
regions into an equivalent `Footprint` (returning `none` otherwise). -/
def specToFootprint (sp : CallEffects.EffectSpec) : Option Footprint :=
  if sp.dflt != .keep then none
  else
    sp.entries.foldr
      (fun (R, δ) acc =>
        match acc with
        | none => none
        | some Φ =>
          if δ == .keep then some Φ
          else match R with
            | .base r => some ((normalizeBaseRegion r, δ) :: Φ)
            | _ => none)
      (some [])

/-- Whether an `EffectSpec` is `.keep`-default and every non-`keep` entry is confined
to `owned` / `ownedArr` (mirroring `frameConfined` for polymorphic call results). -/
def specConfined (owned ownedArr : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  match specToFootprint sp with
  | some Φ => frameConfined owned ownedArr Φ
  | none => false

private theorem specToFootprint_mem {entries : List (CallEffects.EffectRegion × Change)} {Φ : Footprint}
    (hfold : entries.foldr
      (fun (R, δ) acc =>
        match acc with
        | none => none
        | some Φ =>
          if δ == .keep then some Φ
          else match R with
            | .base r => some ((normalizeBaseRegion r, δ) :: Φ)
            | _ => none)
      (some []) = some Φ) :
    ∀ R δ, (R, δ) ∈ entries → δ ≠ .keep → ∃ r, R = .base r ∧ (normalizeBaseRegion r, δ) ∈ Φ := by
  induction entries generalizing Φ with
  | nil => intro _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨R0, δ0⟩
    simp only [List.foldr_cons] at hfold
    cases htl : tl.foldr _ (some []) with
    | none => rw [htl] at hfold; cases hfold
    | some Φtl =>
      rw [htl] at hfold
      intro R δ hm hne
      rcases List.mem_cons.mp hm with heq | hmt
      · cases heq
        have hbf : (δ0 == Change.keep) = false := by cases δ0 <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfold
        cases R0 with
        | base r =>
          simp only [Option.some.injEq] at hfold
          subst hfold
          exact ⟨r, rfl, List.mem_cons_self ..⟩
        | _ => cases hfold
      · obtain ⟨r, rfl, hmr⟩ := ih htl R δ hmt hne
        by_cases hk0 : (δ0 == Change.keep) = true
        · simp only [hk0, ↓reduceIte, Option.some.injEq] at hfold
          subst hfold
          exact ⟨r, rfl, hmr⟩
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hfold
          cases R0 with
          | base r0 =>
            simp only [Option.some.injEq] at hfold
            subst hfold
            exact ⟨r, rfl, List.mem_cons_of_mem _ hmr⟩
          | _ => cases hfold

theorem specToFootprint_post {sp : CallEffects.EffectSpec} {Φ : Footprint}
    {wp : CallEffects.WorldPreds} {ρ : Env} {h h' : Heap}
    (hconv : specToFootprint sp = some Φ) (hsp : sp.Holds wp ρ h h') :
    Post Φ ρ h h' := by
  unfold specToFootprint at hconv
  cases hd : sp.dflt with
  | keep =>
    simp only [hd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hconv
    refine ⟨hsp.1, fun l v hv => ?_⟩
    obtain ⟨v', hv', hch⟩ := hsp.2 l v hv
    refine ⟨v', hv', ?_⟩
    by_cases hk : sp.bnd wp ρ h l = Change.keep
    · rw [hk] at hch; exact .inl hch
    · unfold CallEffects.EffectSpec.bnd at hk
      cases hcs : sp.cov wp ρ h l with
      | nil => rw [hcs, hd] at hk; exact (hk rfl).elim
      | cons c1 rest =>
        rw [hcs] at hk
        have hmx := CallEffects.maxChanges_mem_of_ne_nil (cs := c1 :: rest) (by simp)
        have hcin : CallEffects.maxChanges (c1 :: rest) ∈ sp.cov wp ρ h l := by rw [hcs]; exact hmx
        simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hcin
        obtain ⟨⟨R, δ⟩, ⟨hmem, hrm⟩, hdeq⟩ := hcin
        dsimp only at hdeq
        have hne : δ ≠ Change.keep := hdeq.symm ▸ hk
        obtain ⟨r, rfl, hΦ⟩ := specToFootprint_mem hconv R δ hmem hne
        refine .inr ⟨(normalizeBaseRegion r, δ), hΦ, ?_, ?_⟩
        · rw [normalizeBaseRegion_mem]; exact hrm
        · rw [CallEffects.EffectSpec.bnd, hcs] at hch
          exact hdeq ▸ hch
  | _ => simp [hd] at hconv

private theorem spineCells_role_elem {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {c : Nat}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hc : some c ∈ spineCells h v) :
    ∃ oc, roleAt W c = some (.owned oc .elem) := by
  have from_spine : ∀ {s : Nat}, (∃ sf os, roleAt W s = some (.owned os (.spine sf))) →
      some c ∈ entriesAt h (some s) → ∃ oc, roleAt W c = some (.owned oc .elem) := by
    intro s ⟨sf, os, hrs⟩ hm
    obtain ⟨u, hu, hcat, hoku⟩ := hok.2 s _ hrs
    simp only [entriesAt, hu, Option.bind_some] at hm
    cases sf with
    | array =>
      obtain ⟨ls, rfl⟩ := hcat
      simp only [spineEntries, Option.getD_some] at hm
      have hr : Ref.elem c ∈ refs (.arr ls) := by
        simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hm, rfl⟩
      exact hoku _ hr
    | view fmt len buf =>
      obtain ⟨cs, rfl, -⟩ := hcat
      simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hm
      obtain ⟨c', hc', hcc⟩ := hm
      subst hcc
      have hr : Ref.elem c' ∈ refs (.viewSpine fmt buf cs) := by
        simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨c', hc', rfl⟩
      exact hoku _ hr
  simp only [spineCells, List.mem_append] at hc
  rcases hc with hc | hc
  · cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      rw [ho] at hc
      cases v with
      | objAt fs cc oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; exact hsr.elim
        | some r =>
          cases r with
          | mk b o =>
            cases b with
            | spine sf => exact from_spine ⟨sf, o, hrs⟩ hc
            | field _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | cell _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | elem | identity => rw [hrs] at hsr; exact hsr.elim
      | _ => simp [fieldsOf] at ho
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      rw [hd] at hc
      cases v with
      | objAt fs cc oid =>
        cases cc with
        | view s' fmt len =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
          subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' fmt len) oid))
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact from_spine ⟨.view fmt len buf, ov, hov⟩ hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

private theorem spineCells_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {c : Nat}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hc : some c ∈ spineCells h v) : c < h.length := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨_, hrc⟩ := spineCells_role_elem hok hv hc
  have := roleAt_lt hrc
  omega

/-- A `Post Φ` transition whose footprint is `frameConfined` leaves every
allocated location outside `Priv` unchanged, and keeps `OwnedArrays` under the
extended private set `Priv ∪ [h.length, h'.length)`. -/
theorem frameConfined_sound {n n' : Nat} {W : WorldT n} {W' : WorldT n'} {Φ : Footprint}
    {ρ : Env} {h h' : Heap} {owned ownedArr : List Nat} {Priv : Nat → Prop}
    (hc : frameConfined owned ownedArr Φ = true)
    (hpost : Post Φ ρ h h')
    (hok : HeapOk n W h) (hok' : HeapOk n' W' h')
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hρ : ∀ i, RefsOk W (ρ i)) (hρ' : ∀ i, RefsOk W' (ρ i)) :
    (∀ m, m < h.length → ¬ Priv m → h'[m]? = h[m]?) ∧
    OwnedArrays h' ρ ownedArr (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) := by
  have hall := List.all_eq_true.mp hc
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hkeep : ∀ m, m < h.length → ¬ Priv m → h'[m]? = h[m]? := by
    intro m hm hnp
    obtain ⟨v, hv⟩ : ∃ v, h[m]? = some v := ⟨h[m], List.getElem?_eq_getElem hm⟩
    obtain ⟨v', hv', hal⟩ := hpost.2 m v hv
    rcases hal with rfl | ⟨⟨R, δ⟩, hmem, hrm, hch⟩
    · rw [hv', hv]
    · have h1 := hall (R, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h1
      rcases h1 with ((rfl | ⟨x, hx, hsub⟩) | ⟨x, hx, hsub⟩) | ⟨_, x, hx, hsub⟩
      · simp only [Change.Holds] at hch; rw [hch] at hv'; rw [hv', hv]
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, List.contains_iff_mem] at hm'
        exact absurd (hof x hx m hm') hnp
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, List.contains_iff_mem] at hm'
        exact absurd ((hoa x hx).2 m hm') hnp
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm'
        exact absurd ((hoa x hx).1 m hm') hnp
  refine ⟨hkeep, fun x hx => ⟨fun loc hl => .inl ((hoa x hx).1 loc hl), fun loc hl => ?_⟩⟩
  have hloc_lt : loc < h'.length := spineCells_lt hok' (hρ' x) hl
  have spine_kept : ∀ {s : Nat} {sf os}, roleAt W s = some (.owned os (.spine sf)) →
      (∀ c, some c ∈ entriesAt h (some s) → Priv c) →
      some loc ∈ entriesAt h' (some s) → Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length) := by
    intro s sf os hrs hold hc'
    have hslt : s < h.length := by have := roleAt_lt hrs; omega
    obtain ⟨v, hv⟩ : ∃ v, h[s]? = some v := ⟨h[s], List.getElem?_eq_getElem hslt⟩
    obtain ⟨v', hv', hal⟩ := hpost.2 s v hv
    have hsame_or_grow : v' = v ∨ Change.grow.Holds h.length v v' := by
      rcases hal with rfl | ⟨⟨R, δ⟩, hmem, hrm, hch⟩
      · exact .inl rfl
      · have h1 := hall (R, δ) hmem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h1
        rcases h1 with ((rfl | ⟨y, _, hsub⟩) | ⟨y, _, hsub⟩) | ⟨hne, _, _, _⟩
        · exact .inl hch
        · have hm' := regionSub_mem hsub hrm
          simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter,
            bne_iff_ne] at hm'
          obtain ⟨⟨k, s'⟩, ⟨hpair, hk⟩, hs'⟩ := hm'
          subst hs'
          cases hy : ρ y
          case objAt fs cc oid =>
            rw [hy] at hpair; simp only [fieldsOf] at hpair
            have hsr : SlotRole k (roleAt W s') :=
              (hρ y) (.slot k s') (by rw [hy]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) hpair)
            rw [hrs] at hsr
            cases sf <;> simp only [SlotRole, Role.owned] at hsr
            exact absurd hsr hk
          all_goals (rw [hy] at hpair; simp [fieldsOf] at hpair)
        · have hm' := regionSub_mem hsub hrm
          simp only [Region.mem, List.contains_iff_mem] at hm'
          obtain ⟨oc, hel⟩ := spineCells_role_elem hok (hρ y) hm'
          rw [hrs] at hel; cases hel
        · have hle : δ.le .grow = true := by cases δ <;> simp_all [Change.le, Change.rank]
          exact .inr (Change.Holds.mono hle hch)
    simp only [entriesAt, hv', Option.bind_some] at hc'
    rcases hsame_or_grow with rfl | hgrow
    · exact .inl (hold loc (by simp only [entriesAt, hv, Option.bind_some]; exact hc'))
    · rcases hgrow with rfl | ⟨ls, ls', rfl, rfl, -, hnew, -⟩ | ⟨_, _, ha'⟩ | ⟨f, b, cs, cs', rfl, rfl, -, hnew⟩
      · exact .inl (hold loc (by simp only [entriesAt, hv, Option.bind_some]; exact hc'))
      · simp only [spineEntries, Option.getD_some] at hc'
        rcases hnew loc hc' with hold' | hge
        · exact .inl (hold loc (by simp [entriesAt, hv, spineEntries, hold']))
        · exact .inr ⟨hge, hloc_lt⟩
      · cases v' <;> simp_all [isArr, spineEntries]
      · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hc'
        obtain ⟨c₀, hc₀, hce⟩ := hc'
        rw [← hce] at hloc_lt ⊢
        rcases hnew c₀ hc₀ with hold' | hge
        · exact .inl (hold c₀ (by simp [entriesAt, hv, spineEntries, hold']))
        · exact .inr ⟨hge, hloc_lt⟩
  simp only [spineCells, List.mem_append] at hl
  rcases hl with hl | hl
  · cases ho : (fieldsOf (ρ x)).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hl
    | some s =>
      rw [ho] at hl
      cases hvx : ρ x
      case objAt fs cc oid =>
        rw [hvx] at ho; simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) :=
          (hρ x) (.slot arraySpineKey s) (by rw [hvx]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; exact hsr.elim
        | some r =>
          cases r with
          | mk b o =>
            cases b with
            | spine sf =>
              exact spine_kept hrs (fun c hc => (hoa x hx).2 c (by
                simp only [spineCells, hvx, fieldsOf, ho, List.mem_append]; exact .inl hc)) hl
            | field _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | cell _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | elem | identity => rw [hrs] at hsr; exact hsr.elim
      all_goals (rw [hvx] at ho; simp [fieldsOf] at ho)
  · cases hd : HeapKnowledge.descriptorSpine (ρ x) with
    | none => simp [hd, entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hvx : ρ x
      case objAt fs cc oid =>
        rw [hvx] at hd
        cases cc with
        | view s' fmt len =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
          subst hd
          have hsr := (hρ x) _ (by rw [hvx]; simp [refs] :
            Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ x))
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact spine_kept hov (fun c hc => (hoa x hx).2 c (by
            simp only [spineCells, hvx, HeapKnowledge.descriptorSpine, List.mem_append]; exact .inr hc)) hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd)

/-! ## Checked per-node confinement transition -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check a step's derivation at the node's claim and step knowledge. -/
def derivChecked (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : ProgramCertificates.Evidence ι) : Bool :=
  (ProgramCertificates.claim deriv).term == node.expression &&
    PromiseCalls.intRefines G c.context (ProgramCertificates.claim deriv).context stepK.indices &&
    (ProgramCertificates.checkTreeUsing G images deriv codes sums ||
      PromiseCalls.requiresTree G images stepK codes sums deriv)

theorem derivChecked_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : ProgramCertificates.Evidence ι) :
    derivChecked (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      derivChecked G images codes sums c node stepK deriv := by
  simp only [derivChecked, Parametricity.checkTree_reassign, Parametricity.requiresTree_reassign,
    Parametricity.intRefines_reassign]

/-- Whether `t` is an object-literal allocation (not an array-object wrapper). -/
def isFreshObjectTerm : Tm → Bool
  | .makeAt .absent ns _ => !ns.contains arraySpineKey
  | .merge _ _ _ => true
  | .makeKey _ _ => true
  | _ => false

/-- Whether `t` is an array-spine literal `.arrLit _`. -/
def isArrLitTerm : Tm → Bool
  | .arrLit _ => true
  | _ => false

/-- Whether `t` is a nullish literal (`null` or `undefined`). -/
def isNullishTerm : Tm → Bool
  | .nul | .undef => true
  | _ => false

/-- Whether `t` is the lowered array-object wrapper `.makeAt .absent [arraySpineKey, proto] [.var si, .var pi]`
whose spine slot `si` is in `ownedSpines`. -/
def isFreshArrObjTerm (width : Nat) (ownedSpines : List Nat) : Tm → Bool
  | .makeAt .absent [k1, k2] [.var si, .var pi] =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && ownedSpines.contains si && pi < width
  | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width
  | _ => false

/-- Whether a step derivation establishes a confined normal frame (either via its
normal `Footprint` or its closed `EffectSpec`). -/
def confinedCallNormal (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match deriv with
  | some d =>
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedEffect d with
      | some eff =>
          frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
          (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)
      | none => false
  | none => false

theorem confinedCallNormal_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    confinedCallNormal (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      confinedCallNormal G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d => simp only [confinedCallNormal, derivChecked_reassign]

/-- Whether `expr` is an element write `x[i] = y` on an `ownedArr` slot `x`
(with variable or numeric-literal index). -/
def isConfArrElemWrite (width : Nat) (pre : NodeConf) : Tm → Bool
  | .writeAt f (.var x) (.setElem (.readAt f' (.var x')) iv (.var y)) =>
      f == arraySpineKey && f' == arraySpineKey && x == x' &&
      x < width && y < width && pre.ownedArr.contains x &&
      match iv with
      | .var i => i < width
      | .num _ => true
      | _ => false
  | _ => false

/-- Whether a step derivation establishes a confined call returning a fresh
array region (`freshRegionResult`) or fresh typed-array view (`freshBufferResult && freshObjectResult`),
so its newly allocated spine and cells can enter `Priv` as `ownedArr`. -/
def freshArrCallNormal (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match deriv with
  | some d =>
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedEffect d with
      | some eff => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) &&
          (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))
      | none => false
  | none => false

theorem freshArrCallNormal_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    freshArrCallNormal (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      freshArrCallNormal G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d => simp only [freshArrCallNormal, derivChecked_reassign]

/-- Whether every step along path `p` from slot `x` (starting at prefix `acc`)
is declared `@stable` under `stableAt`. -/
def pathAllStable (stableAt : Nat → List String → String → Bool) (x : Nat) : List String → List String → Bool
  | _, [] => true
  | acc, f :: rest => stableAt x acc f && pathAllStable stableAt x (acc ++ [f]) rest

/-- Whether `t` is an ordinary object/cell allocation `.makeAt .absent ns args`
with plain-value arguments, safe to allocate into a flat `Priv` (`AllHeapNoPriv`). -/
def isFlatMakeAt : Tm → Bool
  | .makeAt .absent _ args => args.all ProgramTyping.isPlainValTerm
  | _ => false

/-- Graph-independent core of `nodePostN`, factored over `isInert`, `isConfCall`,
`isFreshArrCall`, and `flatPriv`. -/
def nodePostNCore (width : Nat) (expr : Tm) (isInert isConfCall : Bool)
    (pre : NodeConf) (allocIntoPriv : Bool) (isFreshArrCall : Bool := false)
    (flatPriv : Bool := false) : NodeConf :=
  let sh := pre.shift
  let unreach := freeSlotsNotIn width 0 pre.holders expr
  if Purity.inspectTerm expr && checkScope width expr then
    if !flatPriv && isFreshArrObjTerm width pre.ownedSpines expr then
      if allocIntoPriv then
        { sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if isFreshObjectTerm expr && (!flatPriv || (isFlatMakeAt expr && unreach)) then
      if allocIntoPriv then
        { sh with owned := 0 :: sh.owned, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if !flatPriv && isArrLitTerm expr then
      if allocIntoPriv then
        { sh with ownedSpines := 0 :: sh.ownedSpines, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if !flatPriv && isNullishTerm expr && allocIntoPriv then
      { sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr }
    else match expr with
      | .var i =>
          if i < width then
            { owned := if pre.owned.contains i then 0 :: sh.owned else sh.owned
              ownedArr := if pre.ownedArr.contains i then 0 :: sh.ownedArr else sh.ownedArr
              ownedSpines := if pre.ownedSpines.contains i then 0 :: sh.ownedSpines else sh.ownedSpines
              holders := if pre.holders.contains i then 0 :: sh.holders else sh.holders }
          else {}
      | _ =>
          if unreach then sh
          else if flatPriv then
            match expr with
            | .readAt _ (.var i) => if i < width then sh else {}
            | _ => {}
          else if isInert then sh
          else { sh with holders := 0 :: sh.holders }
  else if unreach then
    if !flatPriv && isFreshArrCall && allocIntoPriv then
      { sh with ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }
    else sh
  else if !flatPriv && isConfArrElemWrite width pre expr then
    sh
  else
    match expr with
    | .writeAt f (.var x) (.var y) =>
        if f != arraySpineKey && x < width && y < width &&
            (!pre.holders.contains y || (!flatPriv && pre.owned.contains x)) then
          sh
        else {}
    | _ =>
        if !flatPriv && isConfCall then
          if isInert then sh else { sh with holders := 0 :: sh.holders }
        else {}

/-- Closed `EffectSpec` for calling a `ConfinedClosure` factory: modifies only
module-confined locations (`@state: any`), keeping every non-confined location. -/
def modClosureSpec : CallEffects.EffectSpec :=
  { entries := [(.modState, .any)], dflt := .keep }

/-- Whether an argument term is a pure value expression scoped below `width`. -/
def isPureValArgLocal (width : Nat) : Tm → Bool
  | .var i => i < width
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | _ => false

/-- Whether `e` is a direct call `.invoke (.var fi) .undef args` to a tracked
`ConfinedClosure` slot `fi ∈ modClosure` with pure value arguments. -/
def isModClosureCallTerm (width : Nat) (modClosure : List Nat) : Tm → Bool
  | .invoke (.var fi) .undef args =>
      fi < width && modClosure.contains fi && args.all (isPureValArgLocal width)
  | _ => false

/-- Checked closed `EffectSpec` selected by a call node's step derivation,
falling back to `EffectSpec.ofFootprint (callerFrame ...)` for normal-frame calls
(such as `out.push(...)` on a `freshFields` array). -/
def modCallSpec (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Option CallEffects.EffectSpec :=
  match deriv with
  | some d =>
      if derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d then
        match ExpressionEffects.selectedEffect d with
        | some eff =>
            match PromiseCalls.callerSpec eff node.expression with
            | some sp => some sp
            | none => some (CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff node.expression))
        | none => none
      else none
  | none => none

theorem modCallSpec_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) :
    modCallSpec (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      modCallSpec G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [modCallSpec, derivChecked_reassign]

/-- Checked closed `EffectSpec` of a call node, recognizing direct calls to
tracked `ConfinedClosure` factories (`modClosureSpec`) before falling back to
`modCallSpec`. -/
def modCallSpecWith (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Option CallEffects.EffectSpec :=
  if isModClosureCallTerm c.context.length pre.modClosure node.expression then
    some modClosureSpec
  else
    modCallSpec G images codes sums c node stepK deriv

theorem modCallSpecWith_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    modCallSpecWith (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      modCallSpecWith G images codes sums c node stepK deriv pre := by
  simp only [modCallSpecWith, modCallSpec_reassign]

/-- Checked normal-exit caller frame (`PromiseCalls.callerFrame`) selected by a call node's
step derivation, combined with `modOutsideNodes` via Rule Meet (`Table.callFrameNodes`). -/
def callNormalFrame (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Option Footprint :=
  match deriv with
  | some d =>
      if derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d then
        match ExpressionEffects.selectedEffect d with
        | some eff => some (PromiseCalls.callerFrame eff node.expression)
        | none => none
      else none
  | none => none

theorem callNormalFrame_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) :
    callNormalFrame (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      callNormalFrame G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [callNormalFrame, derivChecked_reassign]

/-- Whether `sp` keeps every `OldPublic W₀ h₀` location unchanged: its default
change is `keep` and every non-`keep` entry is either `.modState` or a local
confined/fresh `.base` region (whose locations lie at or above `h₀.length`). -/
def specKeepsOldPublic (owned ownedArr freshF : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, ch) =>
    ch == .keep || R == .modState ||
    match R with
    | .base r => localRegion owned ownedArr freshF r
    | _ => false

/-- Whether a pure expression allocates an object whose own fields (including
`arraySpineKey`) are all freshly allocated (`h.length ≤ loc`). -/
def isFreshFieldsTerm (width : Nat) : Tm → Bool
  | .makeAt .absent _ _ => true
  | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width
  | _ => false

/-- Post-step `freshFields` (over `push v ρ`, width `width + 1`). Completely
heap-independent: every existing `freshFields` slot survives every step. -/
def freshFieldsPostN (width : Nat) (expr : Tm) (pre : NodeConf) : List Nat :=
  let sh := pre.freshFields.map (· + 1)
  if Purity.inspectTerm expr && checkScope width expr then
    if isFreshFieldsTerm width expr then 0 :: sh
    else match expr with
      | .var i => if i < width && pre.freshFields.contains i then 0 :: sh else sh
      | _ => sh
  else sh

/-- Whether a pure expression reads an entry-old public value from `pub` (or is a primitive literal). -/
def resPubExpr (width : Nat) (pub : List Nat) : Tm → Bool
  | .undef | .nul | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | .var i => i < width && pub.contains i
  | .readAt _ (.var i) => i < width && pub.contains i
  | .elemAt (.var i) (.var j) => i < width && j < width && pub.contains i
  | .indexAt (.var i) (.var j) => i < width && j < width && pub.contains i
  | _ => false

/-- Post-step `publicSlots` (over `push v ρ`, width `width + 1`) when
`pre.publicSlots` is non-empty. Completely orthogonal to `nodePostNCore`. -/
def publicPostNCore (width : Nat) (expr : Tm) (isInert isConfCall : Bool)
    (mSpec : Option CallEffects.EffectSpec) (rhsInert : Nat → Bool)
    (pre : NodeConf) (resRetAliasPub : Bool := false) : List Nat :=
  if pre.publicSlots.isEmpty then []
  else
    let sh := pre.publicSlots.map (· + 1)
    if Purity.inspectTerm expr && checkScope width expr then
      if isInert || resPubExpr width pre.publicSlots expr then 0 :: sh else sh
    else if isConfArrElemWrite width pre expr then
      0 :: sh
    else
      match expr with
      | .writeAt f (.var x) (.var y) =>
          if x < width && y < width &&
              ((f != arraySpineKey && pre.owned.contains x) ||
                pre.freshFields.contains x ||
                pre.publicSlots.contains y || rhsInert y) then
            0 :: sh
          else []
      | _ =>
          let keepsHeap :=
            isConfCall || mSpec.any (specKeepsOldPublic pre.owned pre.ownedArr pre.freshFields)
          if keepsHeap then
            if isInert || resRetAliasPub then 0 :: sh else sh
          else []

/-- Whether a normal frame `frame` touches only local confined/fresh regions
(whose locations lie at or above `h₀.length`), keeping every `OldPublic W₀ h₀`
location unchanged. -/
def frameKeepsOldPublic (owned ownedArr freshF : List Nat) (frame : Footprint) : Bool :=
  frame.all fun (r, ch) => ch == .keep || localRegion owned ownedArr freshF r

/-- Whether a step derivation establishes a normal frame keeping every
`OldPublic W₀ h₀` location unchanged (using `owned`, `ownedArr`, or `freshFields`). -/
def oldPublicCallNormal (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match deriv with
  | some d =>
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedEffect d with
      | some eff => frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields (PromiseCalls.callerFrame eff node.expression)
      | none => false
  | none => false

theorem oldPublicCallNormal_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    oldPublicCallNormal (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      oldPublicCallNormal G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d => simp only [oldPublicCallNormal, derivChecked_reassign]

/-- Checked return-alias slot `a < c.context.length` established by a call's
selected effect (`PromiseCalls.sameLinks`), guaranteeing `v = ρ a` on normal return. -/
def callRetAliasSlot (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Option Nat :=
  match deriv with
  | some d =>
      if derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d then
        match ExpressionEffects.selectedEffect d with
        | some eff =>
            (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
              if lk.value > 0 && lk.value - 1 < c.context.length then some (lk.value - 1) else none
        | none => none
      else none
  | none => none

theorem callRetAliasSlot_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) :
    callRetAliasSlot (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      callRetAliasSlot G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [callRetAliasSlot, derivChecked_reassign]

/-- Whether an `oldPublicCallNormal` step also establishes a return alias to a
slot already in `pre.publicSlots`, keeping `0` (`v = ρ a`) in `publicSlots`. -/
def callRetAliasPub (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  oldPublicCallNormal G images codes sums c node stepK deriv pre &&
  match callRetAliasSlot G images codes sums c node stepK deriv with
  | some a => pre.publicSlots.contains a
  | none => false

theorem callRetAliasPub_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    callRetAliasPub (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      callRetAliasPub G images codes sums c node stepK deriv pre := by
  simp only [callRetAliasPub, oldPublicCallNormal_reassign, callRetAliasSlot_reassign]

def publicPostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (extraSpec : Option CallEffects.EffectSpec := none) : List Nat :=
  publicPostNCore c.context.length node.expression (inertTy G c.type)
    (oldPublicCallNormal G images codes sums c node stepK deriv pre)
    ((modCallSpecWith G images codes sums c node stepK deriv pre).orElse fun _ => extraSpec)
    (fun y => inertTy G (c.context.getD y []))
    pre
    (callRetAliasPub G images codes sums c node stepK deriv pre)

theorem publicPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (extraSpec : Option CallEffects.EffectSpec := none) :
    publicPostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre extraSpec =
      publicPostN G images codes sums node c stepK deriv pre extraSpec := by
  simp only [publicPostN, inertTy_reassign, oldPublicCallNormal_reassign, modCallSpecWith_reassign, callRetAliasPub_reassign]

/-- Post-step `directPublic` (over `push v ρ`, width `c.context.length + 1`).
Heap-independent: every existing `directPublic` slot survives every step;
result slot `0` joins when inert, copied from `directPublic`, read from a
`@stable` field of `directPublic`, or already in `pubPost`. -/
def directPublicPostN (G : NormalGraph ι) (c : PointClaim ι) (expr : Tm)
    (pre : NodeConf) (pubPost : List Nat) : List Nat :=
  if pre.directPublic.isEmpty then []
  else
    let sh := pre.directPublic.map (· + 1)
    let width := c.context.length
    let add0 :=
      inertTy G c.type ||
      pubPost.contains 0 ||
      (Purity.inspectTerm expr && checkScope width expr && match expr with
        | .var i => i < width && pre.directPublic.contains i
        | .readAt (.str f) (.var i) =>
            i < width && pre.directPublic.contains i && HeapExpressionRules.stableAtOf G c.context i [] f
        | _ => false)
    if add0 then 0 :: sh else sh

theorem directPublicPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (c : PointClaim ι) (expr : Tm) (pre : NodeConf) (pubPost : List Nat) :
    directPublicPostN (reassign G η) c expr pre pubPost =
      directPublicPostN G c expr pre pubPost := by
  simp only [directPublicPostN, inertTy_reassign, Parametricity.stableAtOf_reassign]

/-- Whether `t` is a plain value term (`ProgramTyping.isPlainValTerm`) whose free
variable (if any, at depth `d`) satisfies `inNc (i - d)`. -/
def plainValInNc (width : Nat) (inNc : Nat → Bool) (d : Nat) : Tm → Bool
  | .var i => if i < d then true else i - d < width && inNc (i - d)
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | _ => false

/-- Whether `t` is a non-`letE` plain allocation/read/write term whose free
variables (other than `.writeAt` target) lie in `inNc`. -/
def plainAllocFlatInNc (width : Nat) (inNc : Nat → Bool) (d : Nat) : Tm → Bool
  | .var i => if i < d then true else i - d < width && inNc (i - d)
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | .readAt _ a => plainValInNc width inNc d a
  | .makeAt .absent _ args => args.all (plainValInNc width inNc d)
  | .arrLit args => args.all (plainValInNc width inNc d)
  | .setElem a b c => plainAllocFlatInNc width inNc d a && plainValInNc width inNc d b && plainValInNc width inNc d c
  | .writeAt _ a b => ProgramTyping.isPlainValTerm a && checkScope (width + d) a && plainAllocFlatInNc width inNc d b
  | _ => false

/-- Whether `t` is a plain allocation/read/write term (`ProgramTyping.isPlainAllocTerm`)
whose free variables (other than `.writeAt` target) lie in `inNc`. -/
def plainAllocInNc (width : Nat) (inNc : Nat → Bool) (d : Nat) : Tm → Bool
  | .letE a b => plainAllocFlatInNc width inNc d a && plainAllocFlatInNc width inNc (d + 1) b
  | t => plainAllocFlatInNc width inNc d t

/-- Whether a term is a non-trivial plain allocation/write form (not `.var`/literal/`.readAt`,
so `StepYieldsEmpty` applies and `HasTyUsing.sound_plainAlloc` supplies `PlainNew`). -/
def isPlainAllocHead : Tm → Bool
  | .makeAt .absent .. | .arrLit .. | .letE .. | .writeAt .. | .setElem .. => true
  | _ => false

/-- Whether a call's receiver and actual arguments are all plain values in `inNc`. -/
def callOperandsInNc (width : Nat) (inNc : Nat → Bool) (expr : Tm) : Bool :=
  plainValInNc width inNc 0 (ExpressionEffects.receiverOf expr) &&
  (ExpressionEffects.actualsOf expr).all (plainValInNc width inNc 0)

/-- Whether every value of clause `c` in `G` either has no fields (`inertClause`)
or carries field `k` at an inert (`inertTy G`) cell type. -/
def fieldInertClause (G : NormalGraph ι) (k : PropKey) :
    PositiveNormalization.Clause (List ι) → Bool
  | .refs a bs _ _ _ _ _ | .dict a bs _ _ _ _ _ _ _ =>
      let has (fs : List (Stored (List ι))) : Bool := fs.any fun p => p.1 == k && inertTy G p.2.2
      has a || bs.any has
  | cl => inertClause cl

/-- Whether every value of slot `x` in `Γ` either has no fields or carries
field `k` at an inert (`inertTy G`) cell type, so any value stored in that
field's heap cell in any well-typed post-state is `Inert allC`. -/
def fieldInertAt (G : NormalGraph ι) (Γ : List (Ty ι)) (x : Nat) (k : PropKey) : Bool :=
  match Γ[x]? with
  | some A => G.plainTy A && (expand G A).all (fieldInertClause G k)
  | none => false

theorem fieldInertAt_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (Γ : List (Ty ι)) (x : Nat) (k : PropKey) :
    fieldInertAt (reassign G η) Γ x k = fieldInertAt G Γ x k := rfl

private theorem fieldInertClause_sound {G : NormalGraph ι} {k : PropKey}
    {cl : PositiveNormalization.Clause (List ι)} {s : TolerantFrames.IndexedHeap} {v u : Val} {l : Nat}
    (hc : fieldInertClause G k cl = true)
    (hsem : clauseSem G cl s.n s.W v)
    (hlk : (fieldsOf v).lookup k = some l)
    (hget : s.h[l]? = some u) : Inert allC u := by
  have fromRec : ∀ {fs : List (Stored (List ι))},
      fs.any (fun p => p.1 == k && inertTy G p.2.2) = true →
      recT (ReferenceConjunctions.famsOf (meaning G) fs) s.n s.W v → Inert allC u := by
    intro fs hany hrec
    obtain ⟨⟨k', sr, T⟩, hmem, hcond⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hk', hTin⟩ := hcond
    subst hk'
    obtain ⟨flds, oid, rfl, _, hfields⟩ := hrec
    have hmem' : (k', sr, meaning G T) ∈ ReferenceConjunctions.famsOf (meaning G) fs :=
      List.mem_map.mpr ⟨(k', sr, T), hmem, rfl⟩
    obtain ⟨l', c, hfl, hW, _, hag⟩ := hfields k' sr (meaning G T) hmem'
    simp only [fieldsOf] at hlk
    rw [hlk, Option.some.injEq] at hfl; subst hfl
    obtain ⟨u', hu', hmem_c⟩ := s.ok.1.2 l c hW
    rw [hget, Option.some.injEq] at hu'; subst hu'
    have hT0 : meaning G T 0 (trunc 0 (Nat.zero_le _) s.W) u := (hag 0 s.pos _ u).mp (hmem_c 0 s.pos)
    exact inertTy_sound hTin hT0
  cases cl with
  | refs a bs _ _ _ _ _ =>
    simp only [fieldInertClause, Bool.or_eq_true] at hc
    rcases hc with ha | hbs
    · exact fromRec ha hsem.1.1.1
    · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hbs
      exact fromRec hba (hsem.1.1.2.1 _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  | dict a bs _ _ _ _ _ _ _ =>
    simp only [fieldInertClause, Bool.or_eq_true] at hc
    rcases hc with ha | hbs
    · exact fromRec ha hsem.1.1.1
    · obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hbs
      exact fromRec hba (hsem.1.1.2.1 _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  | _ =>
    simp only [fieldInertClause] at hc
    have hi := inertClause_sound hc hsem
    have h0 := hi.1 (.key k)
    simp only [TolerantFrames.Reach.next] at h0
    rw [h0] at hlk; cases hlk

private theorem fieldInertAt_sound {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {x l : Nat} {k : PropKey} {u : Val}
    (hf : fieldInertAt G Γ x k = true)
    (he : EnvOk G Γ ρ s.n s.W)
    (hlk : (fieldsOf (ρ x)).lookup k = some l)
    (hget : s.h[l]? = some u) : Inert allC u := by
  unfold fieldInertAt at hf
  cases hA : Γ[x]? with
  | none => rw [hA] at hf; cases hf
  | some A =>
    rw [hA] at hf
    simp only [Bool.and_eq_true, List.all_eq_true] at hf
    obtain ⟨cl, hcl, hsem⟩ := (expand_sem G A hf.1 s.n s.W (ρ x)).mp (he.2 x A hA)
    exact fieldInertClause_sound (hf.2 cl hcl) hsem hlk hget

/-- Whether an `EffectSpec` keeps `ClosedPublic` across a call: allowing
`.modState`, field writes on module-confined slots `mc`, and field writes on
inert-typed fields (`fieldInertAt G Γ x k`). -/
def specKeepsClosedPublic (G : NormalGraph ι) (Γ : List (Ty ι)) (mc : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep && sp.entries.all fun (R, ch) =>
    ch == .keep || R == .modState ||
    match R with
    | .base (.field x k) => mc.contains x || fieldInertAt G Γ x k
    | .base (.path x [] k) => mc.contains x || fieldInertAt G Γ x k
    | .base (.fields x) => mc.contains x
    | _ => false

theorem specKeepsClosedPublic_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (Γ : List (Ty ι)) (mc : List Nat) (sp : CallEffects.EffectSpec) :
    specKeepsClosedPublic (reassign G η) Γ mc sp = specKeepsClosedPublic G Γ mc sp := by
  simp only [specKeepsClosedPublic, fieldInertAt_reassign]

/-- Post-step `modConfined` (heap-independent `.var` tracking of module-confined slots). -/
def modConfinedPostN (width : Nat) (e : Tm) (pre : NodeConf) : List Nat :=
  if pre.modConfined.isEmpty then []
  else
    let sh := pre.modConfined.map (· + 1)
    match e with
    | .var i => if i < width && pre.modConfined.contains i then 0 :: sh else sh
    | _ => sh

/-- Post-step `modCells` (heap-independent `.var` tracking of module-confined `let` cells). -/
def modCellsPostN (width : Nat) (e : Tm) (pre : NodeConf) : List Nat :=
  if pre.modCells.isEmpty then []
  else
    let sh := pre.modCells.map (· + 1)
    match e with
    | .var i => if i < width && pre.modCells.contains i then 0 :: sh else sh
    | _ => sh

/-- Post-step `modClosure` (heap-independent `.var` tracking of `ConfinedClosure` factories). -/
def modClosurePostN (width : Nat) (e : Tm) (pre : NodeConf) : List Nat :=
  if pre.modClosure.isEmpty then []
  else
    let sh := pre.modClosure.map (· + 1)
    match e with
    | .var i => if i < width && pre.modClosure.contains i then 0 :: sh else sh
    | _ => sh

/-- Whether `e` reads the `.value` field of a module-confined `let` binding cell
in `mc` (`ConfinedKind.cell`), whose stored value is guaranteed `PublicValue`. -/
def readModCell (width : Nat) (mc : List Nat) : Tm → Bool
  | .readAt k (.var i) => k == PropKey.str "value" && i < width && mc.contains i
  | _ => false

/-- Whether a step derivation establishes a non-promise call whose selected effect
guarantees `PreservesClosedPublic` and whose receiver and actuals lie in `noConfined`
(or have inert types). -/
def noConfinedCallPreserves (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      (PromiseCalls.promiseOf G d).isNone &&
      match ExpressionEffects.selectedEffect d with
      | some eff =>
          eff.preservesClosedPublic &&
          callOperandsInNc c.context.length
            (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) node.expression
      | none => false
  | none => false

theorem noConfinedCallPreserves_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    noConfinedCallPreserves (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      noConfinedCallPreserves G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d =>
    simp only [noConfinedCallPreserves, derivChecked_reassign, Parametricity.promiseOf_reassign,
      inertTy_reassign]

/-- Whether a step derivation establishes a non-promise call whose selected effect
guarantees `PublicValue` on normal return (`eff.publicResult = true`),
independent of whether operands lie in `noConfined`. -/
def callReturnsPublic (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      (PromiseCalls.promiseOf G d).isNone &&
      match ExpressionEffects.selectedEffect d with
      | some eff => eff.publicResult ||
          (eff.preservesClosedPublic &&
            callOperandsInNc c.context.length (fun i => inertTy G (c.context.getD i [])) node.expression)
      | none => false
  | none => false

theorem callReturnsPublic_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    callReturnsPublic (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      callReturnsPublic G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d =>
    simp only [callReturnsPublic, derivChecked_reassign, Parametricity.promiseOf_reassign, inertTy_reassign]

/-- Whether a step derivation establishes a non-promise call whose selected effect
guarantees unconditional heap-only `ClosedPublic` preservation
(`eff.preservesClosedPublicHeap = true`), independent of operand confinement. -/
def noConfinedCallPreservesHeap (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      (PromiseCalls.promiseOf G d).isNone &&
      match ExpressionEffects.selectedEffect d with
      | some eff => eff.preservesClosedPublicHeap
      | none => false
  | none => false

theorem noConfinedCallPreservesHeap_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    noConfinedCallPreservesHeap (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      noConfinedCallPreservesHeap G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d =>
    simp only [noConfinedCallPreservesHeap, derivChecked_reassign, Parametricity.promiseOf_reassign]

/-- Whether a field write `.writeAt _ (.var a) b` stores a value that is already
known `DirectIn Cl` (an inert literal, or a variable in `pre.noConfined` or of
inert type), preserving `ClosedPublic` for any target object `a`. -/
def noConfinedWritePublicVal (G : NormalGraph ι) (c : PointClaim ι) (pre : NodeConf) : Tm → Bool
  | .writeAt _ (.var a) b =>
      decide (a < c.context.length) &&
      match b with
      | .var v => decide (v < c.context.length) && (pre.noConfined.contains v || inertTy G (c.context.getD v []))
      | .undef | .nul | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
      | _ => false
  | _ => false

theorem noConfinedWritePublicVal_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (c : PointClaim ι) (pre : NodeConf) (e : Tm) :
    noConfinedWritePublicVal (reassign G η) c pre e = noConfinedWritePublicVal G c pre e := by
  cases e with
  | writeAt f lhs rhs =>
    cases lhs with
    | var a =>
      cases rhs <;> simp only [noConfinedWritePublicVal, inertTy_reassign]
    | _ => rfl
  | _ => rfl

/-- Whether a field write targets a module-confined object (`pre.modConfined`):
writing any plain value into a module-confined location cannot touch any
`ClosedPublic` set (which is disjoint from `isConfined W`). -/
def noConfinedWriteModConfined (width : Nat) (pre : NodeConf) : Tm → Bool
  | .writeAt _ (.var a) b =>
      decide (a < width) && pre.modConfined.contains a &&
      ProgramTyping.isPlainValTerm b && checkScope width b
  | _ => false

/-- Whether a bounded array-element write (`StepEvidence.boundedWrite`) writes a
value lying in `noConfined` (or inert), preserving `ClosedPublic` regardless of
whether the array itself lies in `noConfined`. -/
def noConfinedBoundedWrite (G : NormalGraph ι) (images : InstanceImageCheck G)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) : Bool :=
  deriv.isNone &&
  match effect with
  | some (.boundedWrite a i v sub) =>
      decide (a < c.context.length) && decide (v < c.context.length) &&
      (pre.noConfined.contains v || inertTy G (c.context.getD v [])) &&
      IndexWrites.boundedWriteCheck G images ⟨c.context, node.expression, c.type⟩ stepK a i v sub
  | _ => false

theorem noConfinedBoundedWrite_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    noConfinedBoundedWrite (reassign G η) (images.reassign η) c node stepK deriv pre effect =
      noConfinedBoundedWrite G images c node stepK deriv pre effect := by
  cases effect with
  | none => rfl
  | some eff =>
    cases eff <;> simp only [noConfinedBoundedWrite, inertTy_reassign, Parametricity.boundedWriteCheck_reassign]

/-- Whether a step derivation (or bounded array-element write `StepEvidence.boundedWrite`)
checks a non-trivial plain allocation/write expression whose free variables lie in
`noConfined` (or inert). -/
def noConfinedPlainAlloc (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : Bool :=
  isPlainAllocHead node.expression &&
  plainAllocInNc c.context.length
    (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) 0 node.expression &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      (ProgramCertificates.claim d).term == node.expression &&
      PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
      ProgramCertificates.checkTreeUsing G images d codes sums
  | none =>
      match effect with
      | some (.boundedWrite a i v sub) =>
          IndexWrites.boundedWriteCheck G images ⟨c.context, node.expression, c.type⟩ stepK a i v sub
      | _ => false

theorem noConfinedPlainAlloc_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    noConfinedPlainAlloc (reassign G η) (images.reassign η) codes sums c node stepK deriv pre effect =
      noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect := by
  cases deriv with
  | none =>
    cases effect with
    | none => simp only [noConfinedPlainAlloc, inertTy_reassign]
    | some eff =>
      cases eff <;> simp only [noConfinedPlainAlloc, inertTy_reassign, Parametricity.boundedWriteCheck_reassign]
  | some d =>
    simp only [noConfinedPlainAlloc, inertTy_reassign, Parametricity.intRefines_reassign,
      Parametricity.checkTree_reassign]

/-- Post-step `noConfined` (over `push v ρ`, width `c.context.length + 1`),
returning `some nc` when the step preserves `ClosedPublic` and `none` otherwise
(or when inactive with empty `pre.noConfined`). -/
def noConfinedPostNOpt (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (forceActive : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : Option (List Nat) :=
  if !forceActive && pre.noConfined.isEmpty then
    if callReturnsPublic G images codes sums c node stepK deriv then some [0] else none
  else
    let sh := pre.noConfined.map (· + 1)
    let width := c.context.length
    let isInert := inertTy G c.type
    if noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect then
      some (0 :: sh)
    else if noConfinedWritePublicVal G c pre node.expression then
      some (0 :: sh)
    else if noConfinedWriteModConfined width pre node.expression then
      some (0 :: sh)
    else if noConfinedBoundedWrite G images c node stepK deriv pre effect then
      some (0 :: sh)
    else if Purity.inspectTerm node.expression && checkScope width node.expression then
      some (if isInert || resPubExpr width pre.noConfined node.expression || readModCell width pre.modCells node.expression then 0 :: sh else sh)
    else if noConfinedCallPreserves G images codes sums c node stepK deriv pre then
      some (0 :: sh)
    else if noConfinedCallPreservesHeap G images codes sums c node stepK deriv then
      let aliasOk := match callRetAliasSlot G images codes sums c node stepK deriv with
        | some a => pre.noConfined.contains a
        | none => false
      let pubRes := callReturnsPublic G images codes sums c node stepK deriv
      some (if isInert || aliasOk || pubRes then 0 :: sh else sh)
    else
      match modCallSpecWith G images codes sums c node stepK deriv pre with
      | some sp =>
          if specKeepsClosedPublic G c.context pre.modConfined sp then
            let aliasOk := match callRetAliasSlot G images codes sums c node stepK deriv with
              | some a => pre.noConfined.contains a
              | none => false
            let pubRes := callReturnsPublic G images codes sums c node stepK deriv
            some (if isInert || aliasOk || pubRes then 0 :: sh else sh)
          else none
      | none => none

theorem noConfinedPostNOpt_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (forceActive : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    noConfinedPostNOpt (reassign G η) (images.reassign η) codes sums node c stepK deriv pre forceActive effect =
      noConfinedPostNOpt G images codes sums node c stepK deriv pre forceActive effect := by
  unfold noConfinedPostNOpt
  have hskcp : ∀ sp, specKeepsClosedPublic (reassign G η) c.context pre.modConfined sp =
      specKeepsClosedPublic G c.context pre.modConfined sp := specKeepsClosedPublic_reassign G η c.context pre.modConfined
  rw [inertTy_reassign, noConfinedPlainAlloc_reassign, noConfinedWritePublicVal_reassign, noConfinedBoundedWrite_reassign,
    noConfinedCallPreserves_reassign, noConfinedCallPreservesHeap_reassign,
    modCallSpecWith_reassign, callRetAliasSlot_reassign, callReturnsPublic_reassign]
  simp only [hskcp]

/-- Post-step `noConfined` (over `push v ρ`, width `c.context.length + 1`). -/
def noConfinedPostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (forceActive : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : List Nat :=
  (noConfinedPostNOpt G images codes sums node c stepK deriv pre forceActive effect).getD []

theorem noConfinedPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (forceActive : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    noConfinedPostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre forceActive effect =
      noConfinedPostN G images codes sums node c stepK deriv pre forceActive effect := by
  simp only [noConfinedPostN, noConfinedPostNOpt_reassign]

/-- Whether `sp` keeps every non-confined array spine (`owner = none`) unchanged. -/
def specKeepsPublicSpines (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, c) =>
    c == .keep || R == .modState || R == .fields || R.disjointBase (.cls .arrays)

/-- Whether every entry of `fr` that can touch an array spine permits at most
`.keep` or `.extend` (leaving old element cells in place and appending only
fresh cells at `≥ s.h.length`). -/
def frameSpinesExtendOnly (fr : Footprint) : Bool :=
  fr.all fun (r, δ) =>
    δ == .keep || δ == .extend || (r.bound.inter Footprints.KindSet.arraySpine).isEmpty

/-- Whether a step derivation establishes a non-promise array `push` call
(`eff.plainNewPush = true`) whose normal caller frame only extends array spines
with plain-new (`owner = none`) element cells. -/
def plainNewPushCall (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      (PromiseCalls.promiseOf G d).isNone &&
      match ExpressionEffects.selectedEffect d with
      | some eff => eff.plainNewPush && frameSpinesExtendOnly (PromiseCalls.callerFrame eff node.expression)
      | none => false
  | none => false

theorem plainNewPushCall_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    plainNewPushCall (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      plainNewPushCall G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [plainNewPushCall, derivChecked_reassign, Parametricity.promiseOf_reassign]

/-- Whether a step is a checked bounded array-element write (`StepEvidence.boundedWrite`),
regardless of the stored value (preserving `PlainNew` and only extending array spines). -/
def publicCellsBoundedWrite (G : NormalGraph ι) (images : InstanceImageCheck G)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (effect : Option (HeapExpressionRules.StepEvidence ι)) : Bool :=
  deriv.isNone &&
  match effect with
  | some (.boundedWrite a i v sub) =>
      decide (a < c.context.length) && decide (v < c.context.length) &&
      IndexWrites.boundedWriteCheck G images ⟨c.context, node.expression, c.type⟩ stepK a i v sub
  | _ => false

theorem publicCellsBoundedWrite_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    publicCellsBoundedWrite (reassign G η) (images.reassign η) c node stepK deriv effect =
      publicCellsBoundedWrite G images c node stepK deriv effect := by
  cases effect with
  | none => rfl
  | some eff => cases eff <;> simp only [publicCellsBoundedWrite, Parametricity.boundedWriteCheck_reassign]

/-- Whether a field write targets a non-spine key with a plain-value RHS,
leaving every array spine unchanged. -/
def publicCellsWriteField (width : Nat) : Tm → Bool
  | .writeAt f (.var a) b =>
      f != arraySpineKey && decide (a < width) &&
      ProgramTyping.isPlainValTerm b && checkScope width b
  | _ => false

/-- Whether a term is a lowered array literal
`.letE (.arrLit args) (.makeAt .absent [arraySpineKey, proto] [.var 0, .var pi])`
whose element initializers are plain values (`ProgramTyping.isPlainAllocTerm`). -/
def isFreshPlainArrLit (width : Nat) : Tm → Bool
  | .letE (.arrLit args) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField &&
      decide (0 < pi) && decide (pi - 1 < width) &&
      args.all ProgramTyping.isPlainValTerm
  | _ => false

theorem isFreshPlainArrLit_isPlainAllocTerm {width : Nat} {t : Tm}
    (h : isFreshPlainArrLit width t = true) : ProgramTyping.isPlainAllocTerm t = true := by
  unfold isFreshPlainArrLit at h
  split at h
  · simp only [Bool.and_eq_true] at h
    simp [ProgramTyping.isPlainAllocTerm, ProgramTyping.isPlainValTerm, h.2]
  · cases h

/-- Whether a step is a checked fresh array-literal allocation (`isFreshPlainArrLit`),
allocating a fresh plain-new (`owner = none`) spine and element cells. -/
def publicCellsFreshArr (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  isFreshPlainArrLit c.context.length node.expression &&
  match deriv with
  | some d =>
      (ProgramCertificates.claim d).type == c.type &&
      (ProgramCertificates.claim d).term == node.expression &&
      PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
      ProgramCertificates.checkTreeUsing G images d codes sums
  | none => false

theorem publicCellsFreshArr_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    publicCellsFreshArr (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      publicCellsFreshArr G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d =>
    simp only [publicCellsFreshArr, Parametricity.intRefines_reassign, Parametricity.checkTree_reassign]

/-- Post-step `publicCells` (over `push v ρ`, width `c.context.length + 1`):
survives pure steps, non-spine field writes, bounded array writes, calls whose
`EffectSpec` keeps non-confined array spines, and plain-new array `push` calls;
seeds `0` on nullish literals, fresh plain array literals, and
`PublicValue`-returning calls. -/
def publicCellsPostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : List Nat :=
  if pre.publicCells.isEmpty then
    if callReturnsPublic G images codes sums c node stepK deriv ||
       publicCellsFreshArr G images codes sums c node stepK deriv then [0] else []
  else
    let sh := pre.publicCells.map (· + 1)
    let width := c.context.length
    if Purity.inspectTerm node.expression && checkScope width node.expression then
      if isNullishTerm node.expression || publicCellsFreshArr G images codes sums c node stepK deriv then 0 :: sh
      else match node.expression with
      | .var i => if i < width && pre.publicCells.contains i then 0 :: sh else sh
      | _ => sh
    else if publicCellsWriteField width node.expression then
      sh
    else if publicCellsBoundedWrite G images c node stepK deriv effect then
      sh
    else if plainNewPushCall G images codes sums c node stepK deriv then
      if callReturnsPublic G images codes sums c node stepK deriv then 0 :: sh else sh
    else if (modCallSpecWith G images codes sums c node stepK deriv pre).any specKeepsPublicSpines then
      if callReturnsPublic G images codes sums c node stepK deriv then 0 :: sh else sh
    else if callReturnsPublic G images codes sums c node stepK deriv then
      [0]
    else []

theorem publicCellsPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    publicCellsPostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre effect =
      publicCellsPostN G images codes sums node c stepK deriv pre effect := by
  simp only [publicCellsPostN, publicCellsBoundedWrite_reassign, publicCellsFreshArr_reassign,
    modCallSpecWith_reassign, plainNewPushCall_reassign, callReturnsPublic_reassign]

/-- Post-step `publicSpines` (over `push v ρ`, width `c.context.length + 1`):
unconditionally preserves every prior slot (spine ownership `owner = none` is a
monotone world property of the immutable object value), and seeds `0` on
nullish literals, fresh plain array literals, `PublicValue`-returning calls,
and `.var` copies of prior `publicSpines` slots. -/
def publicSpinesPostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) : List Nat :=
  let sh := pre.publicSpines.map (· + 1)
  let width := c.context.length
  let add0 :=
    callReturnsPublic G images codes sums c node stepK deriv ||
    publicCellsFreshArr G images codes sums c node stepK deriv ||
    (Purity.inspectTerm node.expression && checkScope width node.expression &&
      (isNullishTerm node.expression || match node.expression with
        | .var i => i < width && pre.publicSpines.contains i
        | _ => false))
  if add0 then 0 :: sh else sh

theorem publicSpinesPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    publicSpinesPostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre =
      publicSpinesPostN G images codes sums node c stepK deriv pre := by
  simp only [publicSpinesPostN, callReturnsPublic_reassign, publicCellsFreshArr_reassign]

/-- The post-step normal `NodeConf` (over `push v ρ`, width `c.context.length + 1`)
determined by the checked rule at node `l`. -/
def nodePostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (forceNc : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none)
    (flatPriv : Bool := false) : NodeConf :=
  let isConf := confinedCallNormal G images codes sums c node stepK deriv pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let isFreshArr := freshArrCallNormal G images codes sums c node stepK deriv pre
  let base := nodePostNCore c.context.length node.expression (inertTy G c.type) isConf pre allocIntoPriv isFreshArr flatPriv
  let pub := publicPostN G images codes sums node c stepK deriv pre extraSpec
  { base with
    publicSlots := pub
    freshFields := freshFieldsPostN c.context.length node.expression pre
    directPublic := directPublicPostN G c node.expression pre pub
    noConfined := noConfinedPostN G images codes sums node c stepK deriv pre forceNc effect
    modConfined := modConfinedPostN c.context.length node.expression pre
    publicCells := publicCellsPostN G images codes sums node c stepK deriv pre effect
    modCells := modCellsPostN c.context.length node.expression pre
    modClosure := modClosurePostN c.context.length node.expression pre
    publicSpines := publicSpinesPostN G images codes sums node c stepK deriv pre }

/-- The post-step exceptional `NodeConf`: resets `Priv` to empty on handler
edges, matching the single pass's `dropHeap`. -/
def nodePostE : NodeConf := {}

/-- Whether an edge from `post` (width `srcWidth + 1`, with result at slot `0`)
with `pushed` and `mapping` delivers `dst` (at width `dstWidth`). -/
def edgeOk (post : NodeConf) (srcWidth : Nat) (pushed : Bool) (mapping : Mapping)
    (dstWidth : Nat) (dst : NodeConf) : Bool :=
  let idx := fun i => if pushed then i else i + 1
  dst.owned.all (fun j => j < dstWidth && post.owned.contains (idx (slot mapping j))) &&
  dst.ownedArr.all (fun j => j < dstWidth && post.ownedArr.contains (idx (slot mapping j))) &&
  dst.ownedSpines.all (fun j => j < dstWidth && post.ownedSpines.contains (idx (slot mapping j))) &&
  (List.range dstWidth).all (fun j =>
    dst.holders.contains j || (idx (slot mapping j) < srcWidth + 1 && !post.holders.contains (idx (slot mapping j)))) &&
  dst.publicSlots.all (fun j => j < dstWidth && post.publicSlots.contains (idx (slot mapping j))) &&
  dst.freshFields.all (fun j => j < dstWidth && post.freshFields.contains (idx (slot mapping j))) &&
  dst.directPublic.all (fun j => j < dstWidth && post.directPublic.contains (idx (slot mapping j))) &&
  dst.noConfined.all (fun j => j < dstWidth && post.noConfined.contains (idx (slot mapping j))) &&
  (dst.modConfined.all (fun j => j < dstWidth && post.modConfined.contains (idx (slot mapping j))) &&
   (dst.modCells.all (fun j => j < dstWidth && post.modCells.contains (idx (slot mapping j))) &&
    dst.modClosure.all (fun j => j < dstWidth && post.modClosure.contains (idx (slot mapping j))))) &&
  (dst.publicCells.all (fun j => j < dstWidth && post.publicCells.contains (idx (slot mapping j))) &&
   dst.publicSpines.all (fun j => j < dstWidth && post.publicSpines.contains (idx (slot mapping j))))

/-- Normal exits of a node, matching `SinglePass.Exit.ofNode`. -/
def normalExits (node : Node) : List (Target × Bool) :=
  match node.continuation with
  | .ret => []
  | .bind t => [(t, true)]
  | .effect t => [(t, false)]
  | .branch y m => [(y, false), (m, false)]
  | .branchBind y m => [(y, true), (m, true)]
  | .tagBind _ y m => [(y, true), (m, true)]

/-- Check one visited node `l` of `conf`. -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : Bool :=
  let pre := conf.at l
  let width := c.context.length
  let framedOk := !conf.framedNodes.contains l || freeSlotsNotIn width 0 pre.holders node.expression
  let outsideOk := !conf.outsideNodes.any (·.1 == l) ||
    (conf.outsideNodes.all (fun p => p.1 != l || p.2 == width) &&
      (confinedCallNormal G images codes sums c node stepK deriv pre ||
        isConfArrElemWrite width pre node.expression))
  let modOutsideOk := !conf.modOutsideNodes.any (·.1 == l) ||
    (conf.modHolders.isSome &&
      conf.modOutsideNodes.all fun p =>
        p.1 != l || modCallSpecWith G images codes sums c node stepK deriv pre == some p.2)
  let modPathsOk :=
    (let dpaths := conf.directPathsAt l
    dpaths.isEmpty ||
      (conf.modHolders.isSome &&
        dpaths.all fun (x, p) =>
          x < width && pre.directPublic.contains x && p.length ≤ 2 &&
          pathAllStable (HeapExpressionRules.stableAtOf G c.context) x [] p)) &&
    (!conf.callFrameNodes.any (·.1 == l) ||
      conf.callFrameNodes.all fun p =>
        p.1 != l || callNormalFrame G images codes sums c node stepK deriv == some p.2) &&
    (pre.publicCells.all (fun x => x < width && nonViewTy G (c.context.getD x [])) &&
     pre.publicSpines.all (fun x => x < width && nonViewTy G (c.context.getD x [])))
  let forceNc := conf.preservesPublicParams.isSome
  let ncOpt := noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect
  let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect conf.flatPriv
  let dstW := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let normOk := (normalExits node).all fun (t, pushed) =>
    edgeOk postN width pushed t.mapping (dstW t.label) (conf.at t.label)
  let isThrowOnly := conf.throwOnly.contains l
  let isThrowExpr := match node.expression with | .throw _ => true | _ => false
  let throwOk := !isThrowOnly || (pre.noConfined.isEmpty &&
    (isThrowExpr || (!(node.continuation matches .ret) &&
      (normalExits node).all (fun (t, _) => conf.throwOnly.contains t.label))) &&
    match node.handler with | none => true | some t => conf.throwOnly.contains t.label)
  let handOk := match node.handler with
    | none => true
    | some t =>
        let dst := conf.at t.label
        (!forceNc || conf.throwOnly.contains t.label) &&
        dst.owned.isEmpty && dst.ownedArr.isEmpty && dst.ownedSpines.isEmpty && dst.publicSlots.isEmpty && dst.freshFields.isEmpty && dst.directPublic.isEmpty && dst.noConfined.isEmpty && (dst.modConfined.isEmpty && (dst.modCells.isEmpty && dst.modClosure.isEmpty)) && (dst.publicCells.isEmpty && dst.publicSpines.isEmpty)
  let needRes := match conf.preservesPublicParams with
    | some (_, nr) => nr
    | none => false
  let pubCertOk :=
    throwOk &&
    if !forceNc || isThrowOnly then true
    else
      match ncOpt with
      | none => false
      | some ncPost =>
          match node.continuation with
          | .ret => !needRes || inertTy G c.type || ncPost.contains 0
          | _ => true
  framedOk && outsideOk && modOutsideOk && modPathsOk && normOk && handOk && pubCertOk

/-- Factored body of `checkNode` taking precomputed per-node call/write summaries
so `checkNodeFast` evaluates `derivChecked` and `boundedWriteCheck` at most once. -/
def checkNodeBody (G : NormalGraph ι) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι)
    (extraSpec : Option CallEffects.EffectSpec) (extraConf : Bool)
    (cFrame : Option Footprint) (mSpec : Option CallEffects.EffectSpec)
    (confCall freshArrCall oldPubCall : Bool) (retAlias : Option Nat)
    (pubRes cpHeap pushCall cpCall plainAlloc bwNc bwPc freshArrPc : Bool) : Bool :=
  let pre := conf.at l
  let width := c.context.length
  let isInspect := Purity.inspectTerm node.expression && checkScope width node.expression
  let isInert := inertTy G c.type
  let framedOk := !conf.framedNodes.contains l || freeSlotsNotIn width 0 pre.holders node.expression
  let outsideOk := !conf.outsideNodes.any (·.1 == l) ||
    (conf.outsideNodes.all (fun p => p.1 != l || p.2 == width) &&
      (confCall || isConfArrElemWrite width pre node.expression))
  let modOutsideOk := !conf.modOutsideNodes.any (·.1 == l) ||
    (conf.modHolders.isSome &&
      conf.modOutsideNodes.all fun p => p.1 != l || mSpec == some p.2)
  let modPathsOk :=
    (let dpaths := conf.directPathsAt l
    dpaths.isEmpty ||
      (conf.modHolders.isSome &&
        dpaths.all fun (x, p) =>
          x < width && pre.directPublic.contains x && p.length ≤ 2 &&
          pathAllStable (HeapExpressionRules.stableAtOf G c.context) x [] p)) &&
    (!conf.callFrameNodes.any (·.1 == l) ||
      conf.callFrameNodes.all fun p => p.1 != l || cFrame == some p.2) &&
    (pre.publicCells.all (fun x => x < width && nonViewTy G (c.context.getD x [])) &&
     pre.publicSpines.all (fun x => x < width && nonViewTy G (c.context.getD x [])))
  let forceNc := conf.preservesPublicParams.isSome
  let ncOpt : Option (List Nat) :=
    if !forceNc && pre.noConfined.isEmpty then
      if pubRes then some [0] else none
    else
      let sh := pre.noConfined.map (· + 1)
      if plainAlloc then
        some (0 :: sh)
      else if noConfinedWritePublicVal G c pre node.expression then
        some (0 :: sh)
      else if noConfinedWriteModConfined width pre node.expression then
        some (0 :: sh)
      else if bwNc then
        some (0 :: sh)
      else if isInspect then
        some (if isInert || resPubExpr width pre.noConfined node.expression || readModCell width pre.modCells node.expression then 0 :: sh else sh)
      else if cpCall then
        some (0 :: sh)
      else if cpHeap then
        let aliasOk := match retAlias with | some a => pre.noConfined.contains a | none => false
        some (if isInert || aliasOk || pubRes then 0 :: sh else sh)
      else
        match mSpec with
        | some sp =>
            if specKeepsClosedPublic G c.context pre.modConfined sp then
              let aliasOk := match retAlias with | some a => pre.noConfined.contains a | none => false
              some (if isInert || aliasOk || pubRes then 0 :: sh else sh)
            else none
        | none => none
  let pubPost :=
    publicPostNCore width node.expression isInert oldPubCall (mSpec.orElse fun _ => extraSpec)
      (fun y => inertTy G (c.context.getD y [])) pre
      (oldPubCall && match retAlias with | some a => pre.publicSlots.contains a | none => false)
  let dpubPost :=
    if pre.directPublic.isEmpty then []
    else
      let sh := pre.directPublic.map (· + 1)
      let add0 := isInert || pubPost.contains 0 ||
        (isInspect && match node.expression with
          | .var i => i < width && pre.directPublic.contains i
          | .readAt (.str f) (.var i) =>
              i < width && pre.directPublic.contains i && HeapExpressionRules.stableAtOf G c.context i [] f
          | _ => false)
      if add0 then 0 :: sh else sh
  let pcPost :=
    if pre.publicCells.isEmpty then
      if pubRes || freshArrPc then [0] else []
    else
      let sh := pre.publicCells.map (· + 1)
      if isInspect then
        if isNullishTerm node.expression || freshArrPc then 0 :: sh
        else match node.expression with
        | .var i => if i < width && pre.publicCells.contains i then 0 :: sh else sh
        | _ => sh
      else if publicCellsWriteField width node.expression then sh
      else if bwPc then sh
      else if pushCall then
        if pubRes then 0 :: sh else sh
      else if mSpec.any specKeepsPublicSpines then
        if pubRes then 0 :: sh else sh
      else if pubRes then [0]
      else []
  let psPost :=
    let sh := pre.publicSpines.map (· + 1)
    let add0 := pubRes || freshArrPc ||
      (isInspect && (isNullishTerm node.expression || match node.expression with
        | .var i => i < width && pre.publicSpines.contains i
        | _ => false))
    if add0 then 0 :: sh else sh
  let basePost := nodePostNCore width node.expression isInert
    (confCall || (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))
    pre (conf.allocPriv.contains l) freshArrCall conf.flatPriv
  let postN : NodeConf :=
    { basePost with
      publicSlots := pubPost
      freshFields := freshFieldsPostN width node.expression pre
      directPublic := dpubPost
      noConfined := ncOpt.getD []
      modConfined := modConfinedPostN width node.expression pre
      publicCells := pcPost
      modCells := modCellsPostN width node.expression pre
      modClosure := modClosurePostN width node.expression pre
      publicSpines := psPost }
  let dstW := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let normOk := (normalExits node).all fun (t, pushed) =>
    edgeOk postN width pushed t.mapping (dstW t.label) (conf.at t.label)
  let isThrowOnly := conf.throwOnly.contains l
  let isThrowExpr := match node.expression with | .throw _ => true | _ => false
  let throwOk := !isThrowOnly || (pre.noConfined.isEmpty &&
    (isThrowExpr || (!(node.continuation matches .ret) &&
      (normalExits node).all (fun (t, _) => conf.throwOnly.contains t.label))) &&
    match node.handler with | none => true | some t => conf.throwOnly.contains t.label)
  let handOk := match node.handler with
    | none => true
    | some t =>
        let dst := conf.at t.label
        (!forceNc || conf.throwOnly.contains t.label) &&
        dst.owned.isEmpty && dst.ownedArr.isEmpty && dst.ownedSpines.isEmpty && dst.publicSlots.isEmpty && dst.freshFields.isEmpty && dst.directPublic.isEmpty && dst.noConfined.isEmpty && (dst.modConfined.isEmpty && (dst.modCells.isEmpty && dst.modClosure.isEmpty)) && (dst.publicCells.isEmpty && dst.publicSpines.isEmpty)
  let needRes := match conf.preservesPublicParams with
    | some (_, nr) => nr
    | none => false
  let pubCertOk :=
    throwOk &&
    if !forceNc || isThrowOnly then true
    else
      match ncOpt with
      | none => false
      | some ncPost =>
          match node.continuation with
          | .ret => !needRes || isInert || ncPost.contains 0
          | _ => true
  framedOk && outsideOk && modOutsideOk && modPathsOk && normOk && handOk && pubCertOk

/-- Single-pass equivalent of `checkNode` that evaluates `derivChecked`,
`selectedOperands`, `selectedEffect`, `modCallSpec`, `callNormalFrame`,
`boundedWriteCheck`, and `noConfinedPostNOpt` at most once per visited node
(`checkNodeFast_eq`). -/
def checkNodeFast (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) : Bool :=
  let pre := conf.at l
  let width := c.context.length
  let isCallExpr := match node.expression with | .invoke .. | .construct .. => true | _ => false
  let dOk : Bool := match deriv with
    | some d => derivChecked G images codes sums c node stepK d
    | none => false
  let effOpt : Option CallEffects.Effect := match deriv with
    | some d => if dOk && ExpressionEffects.selectedOperands d then ExpressionEffects.selectedEffect d else none
    | none => none
  let tyEq : Bool := match deriv with
    | some d => (ProgramCertificates.claim d).type == c.type
    | none => false
  let noProm : Bool := match deriv with
    | some d => (PromiseCalls.promiseOf G d).isNone
    | none => false
  let cFrame : Option Footprint := effOpt.map fun eff => PromiseCalls.callerFrame eff node.expression
  let mSpec : Option CallEffects.EffectSpec :=
    if isModClosureCallTerm width pre.modClosure node.expression then some modClosureSpec
    else effOpt.map fun eff =>
      match PromiseCalls.callerSpec eff node.expression with
      | some sp => sp
      | none => CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff node.expression)
  let confCall : Bool := match effOpt with
    | some eff =>
        frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
        (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)
    | none => false
  let freshArrCall : Bool := match effOpt with
    | some eff =>
        frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) &&
        (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))
    | none => false
  let oldPubCall : Bool := match cFrame with
    | some fr => frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields fr
    | none => false
  let retAlias : Option Nat := match effOpt with
    | some eff =>
        (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
          if lk.value > 0 && lk.value - 1 < width then some (lk.value - 1) else none
    | none => none
  let pubRes : Bool := isCallExpr && tyEq && noProm && match effOpt with
    | some eff => eff.publicResult ||
        (eff.preservesClosedPublic && callOperandsInNc width (fun i => inertTy G (c.context.getD i [])) node.expression)
    | none => false
  let cpHeap : Bool := isCallExpr && tyEq && noProm && match effOpt with
    | some eff => eff.preservesClosedPublicHeap
    | none => false
  let pushCall : Bool := isCallExpr && tyEq && noProm && match effOpt with
    | some eff => eff.plainNewPush && frameSpinesExtendOnly (PromiseCalls.callerFrame eff node.expression)
    | none => false
  let inNc := fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])
  let cpCall : Bool := isCallExpr && tyEq && noProm && match effOpt with
    | some eff => eff.preservesClosedPublic && callOperandsInNc width inNc node.expression
    | none => false
  let bwChecked : Bool := match deriv, effect with
    | none, some (.boundedWrite a i v sub) =>
        IndexWrites.boundedWriteCheck G images ⟨c.context, node.expression, c.type⟩ stepK a i v sub
    | _, _ => false
  let plainAlloc : Bool :=
    isPlainAllocHead node.expression && plainAllocInNc width inNc 0 node.expression &&
    match deriv with
    | some d =>
        tyEq && (ProgramCertificates.claim d).term == node.expression &&
        PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
        ProgramCertificates.checkTreeUsing G images d codes sums
    | none => bwChecked
  let bwNc : Bool := match effect with
    | some (.boundedWrite a _ v _) => decide (a < width) && decide (v < width) && inNc v && bwChecked
    | _ => false
  let bwPc : Bool := match effect with
    | some (.boundedWrite a _ v _) => decide (a < width) && decide (v < width) && bwChecked
    | _ => false
  let freshArrPc : Bool :=
    isFreshPlainArrLit width node.expression &&
    match deriv with
    | some d =>
        tyEq && (ProgramCertificates.claim d).term == node.expression &&
        PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
        ProgramCertificates.checkTreeUsing G images d codes sums
    | none => false
  checkNodeBody G claims conf l node c extraSpec extraConf
    cFrame mSpec confCall freshArrCall oldPubCall retAlias pubRes cpHeap pushCall cpCall plainAlloc bwNc bwPc freshArrPc

theorem checkNodeFast_eq (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι) := none) :
    checkNodeFast G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect =
      checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect := by
  let pre := conf.at l
  let width := c.context.length
  let dOk : Bool := match deriv with
    | some d => derivChecked G images codes sums c node stepK d
    | none => false
  let effOpt : Option CallEffects.Effect := match deriv with
    | some d => if dOk && ExpressionEffects.selectedOperands d then ExpressionEffects.selectedEffect d else none
    | none => none
  let tyEq : Bool := match deriv with
    | some d => (ProgramCertificates.claim d).type == c.type
    | none => false
  let noProm : Bool := match deriv with
    | some d => (PromiseCalls.promiseOf G d).isNone
    | none => false
  let isCallExpr := match node.expression with | .invoke .. | .construct .. => true | _ => false
  let bwChecked : Bool := match deriv, effect with
    | none, some (.boundedWrite a i v sub) =>
        IndexWrites.boundedWriteCheck G images ⟨c.context, node.expression, c.type⟩ stepK a i v sub
    | _, _ => false
  have h_bwNc : (match effect with
      | some (.boundedWrite a _ v _) =>
          decide (a < width) && decide (v < width) && (pre.noConfined.contains v || inertTy G (c.context.getD v [])) && bwChecked
      | _ => false) =
      noConfinedBoundedWrite G images c node stepK deriv pre effect := by
    cases deriv <;> cases effect with
    | none => simp [noConfinedBoundedWrite]
    | some ef => cases ef <;> simp [noConfinedBoundedWrite, bwChecked, width, pre]
  have h_bwPc : (match (generalizing := false) effect with
      | some (.boundedWrite a _ v _) => decide (a < width) && decide (v < width) && bwChecked
      | _ => false) =
      publicCellsBoundedWrite G images c node stepK deriv effect := by
    cases deriv <;> cases effect with
    | none => simp [publicCellsBoundedWrite]
    | some ef => cases ef <;> simp [publicCellsBoundedWrite, bwChecked, width]
  have h_cFrame : (effOpt.map fun eff => PromiseCalls.callerFrame eff node.expression) =
      callNormalFrame G images codes sums c node stepK deriv := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOpt, dOk, callNormalFrame]
      split <;> cases ExpressionEffects.selectedEffect d <;> rfl
  have h_mSpec : (if isModClosureCallTerm width pre.modClosure node.expression then some modClosureSpec
      else effOpt.map fun eff =>
        match PromiseCalls.callerSpec eff node.expression with
        | some sp => sp
        | none => CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff node.expression)) =
      modCallSpecWith G images codes sums c node stepK deriv pre := by
    unfold modCallSpecWith
    by_cases hmc : isModClosureCallTerm width pre.modClosure node.expression = true
    · simp [hmc, width, pre]
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte, width, pre]
      cases deriv with
      | none => rfl
      | some d =>
        simp only [effOpt, dOk, modCallSpec]
        by_cases h1 : derivChecked G images codes sums c node stepK d = true
        · by_cases h2 : ExpressionEffects.selectedOperands d = true
          · cases ExpressionEffects.selectedEffect d with
            | none => simp [h1, h2]
            | some eff => cases hcs : PromiseCalls.callerSpec eff node.expression <;> simp [h1, h2, hcs]
          · simp [h1, h2]
        · simp [h1]
  have h_confCall : (match (generalizing := false) effOpt with
      | some eff =>
          frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
          (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)
      | none => false) =
      confinedCallNormal G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOpt, dOk, confinedCallNormal]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have h_freshArr : (match (generalizing := false) effOpt with
      | some eff =>
          frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) &&
          (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))
      | none => false) =
      freshArrCallNormal G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOpt, dOk, freshArrCallNormal]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have h_oldPub : (match effOpt.map (fun eff => PromiseCalls.callerFrame eff node.expression) with
      | some fr => frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields fr
      | none => false) =
      oldPublicCallNormal G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOpt, dOk, oldPublicCallNormal]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have h_retAlias : (match (generalizing := false) effOpt with
      | some eff =>
          (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
            if lk.value > 0 && lk.value - 1 < width then some (lk.value - 1) else none
      | none => none) =
      callRetAliasSlot G images codes sums c node stepK deriv := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOpt, dOk, callRetAliasSlot, width]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have h_pubRes : (isCallExpr && tyEq && noProm && match (generalizing := false) effOpt with
      | some eff => eff.publicResult ||
          (eff.preservesClosedPublic && callOperandsInNc width (fun i => inertTy G (c.context.getD i [])) node.expression)
      | none => false) =
      callReturnsPublic G images codes sums c node stepK deriv := by
    cases deriv with
    | none => simp [callReturnsPublic, tyEq]
    | some d =>
      simp only [effOpt, dOk, tyEq, noProm, isCallExpr, callReturnsPublic]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> cases ((ProgramCertificates.claim d).type == c.type) <;>
            cases (PromiseCalls.promiseOf G d).isNone <;> simp [h1, h2] <;> rfl
        · simp [h1, h2]
      · simp [h1]
  have h_cpHeap : (isCallExpr && tyEq && noProm && match (generalizing := false) effOpt with
      | some eff => eff.preservesClosedPublicHeap
      | none => false) =
      noConfinedCallPreservesHeap G images codes sums c node stepK deriv := by
    cases deriv with
    | none => simp [noConfinedCallPreservesHeap, tyEq]
    | some d =>
      simp only [effOpt, dOk, tyEq, noProm, isCallExpr, noConfinedCallPreservesHeap]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> cases ((ProgramCertificates.claim d).type == c.type) <;>
            cases (PromiseCalls.promiseOf G d).isNone <;> simp [h1, h2] <;> rfl
        · simp [h1, h2]
      · simp [h1]
  have h_pushCall : (isCallExpr && tyEq && noProm && match (generalizing := false) effOpt with
      | some eff => eff.plainNewPush && frameSpinesExtendOnly (PromiseCalls.callerFrame eff node.expression)
      | none => false) =
      plainNewPushCall G images codes sums c node stepK deriv := by
    cases deriv with
    | none => simp [plainNewPushCall, tyEq]
    | some d =>
      simp only [effOpt, dOk, tyEq, noProm, isCallExpr, plainNewPushCall]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> cases ((ProgramCertificates.claim d).type == c.type) <;>
            cases (PromiseCalls.promiseOf G d).isNone <;> simp [h1, h2] <;> rfl
        · simp [h1, h2]
      · simp [h1]
  have h_cpCall : (isCallExpr && tyEq && noProm && match (generalizing := false) effOpt with
      | some eff => eff.preservesClosedPublic &&
          callOperandsInNc width (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) node.expression
      | none => false) =
      noConfinedCallPreserves G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => simp [noConfinedCallPreserves, tyEq]
    | some d =>
      simp only [effOpt, dOk, tyEq, noProm, isCallExpr, noConfinedCallPreserves, width, pre]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · cases ExpressionEffects.selectedEffect d <;> cases ((ProgramCertificates.claim d).type == c.type) <;>
            cases (PromiseCalls.promiseOf G d).isNone <;> simp [h1, h2] <;> rfl
        · simp [h1, h2]
      · simp [h1]
  have h_plainAlloc : (isPlainAllocHead node.expression &&
      plainAllocInNc width (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) 0 node.expression &&
      match deriv with
      | some d =>
          tyEq && (ProgramCertificates.claim d).term == node.expression &&
          PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
          ProgramCertificates.checkTreeUsing G images d codes sums
      | none => bwChecked) =
      noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect := by
    cases deriv with
    | some d => rfl
    | none => cases effect with
      | none => rfl
      | some ef => cases ef <;> rfl
  have h_freshArrPc : (isFreshPlainArrLit width node.expression &&
      match deriv with
      | some d =>
          tyEq && (ProgramCertificates.claim d).term == node.expression &&
          PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
          ProgramCertificates.checkTreeUsing G images d codes sums
      | none => false) =
      publicCellsFreshArr G images codes sums c node stepK deriv := by
    cases deriv <;> rfl
  have h_rhs : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect =
      checkNodeBody G claims conf l node c extraSpec extraConf
        (callNormalFrame G images codes sums c node stepK deriv)
        (modCallSpecWith G images codes sums c node stepK deriv pre)
        (confinedCallNormal G images codes sums c node stepK deriv pre)
        (freshArrCallNormal G images codes sums c node stepK deriv pre)
        (oldPublicCallNormal G images codes sums c node stepK deriv pre)
        (callRetAliasSlot G images codes sums c node stepK deriv)
        (callReturnsPublic G images codes sums c node stepK deriv)
        (noConfinedCallPreservesHeap G images codes sums c node stepK deriv)
        (plainNewPushCall G images codes sums c node stepK deriv)
        (noConfinedCallPreserves G images codes sums c node stepK deriv pre)
        (noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect)
        (noConfinedBoundedWrite G images c node stepK deriv pre effect)
        (publicCellsBoundedWrite G images c node stepK deriv effect)
        (publicCellsFreshArr G images codes sums c node stepK deriv) := rfl
  rw [h_rhs]
  exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg
    (checkNodeBody G claims conf l node c extraSpec extraConf)
    h_cFrame) h_mSpec) h_confCall) h_freshArr) h_oldPub) h_retAlias)
    h_pubRes) h_cpHeap) h_pushCall) h_cpCall) h_plainAlloc) h_bwNc) h_bwPc) h_freshArrPc

theorem nodePostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (forceNc : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι))
    (flatPriv : Bool := false) :
    nodePostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre allocIntoPriv extraSpec extraConf forceNc effect flatPriv =
      nodePostN G images codes sums node c stepK deriv pre allocIntoPriv extraSpec extraConf forceNc effect flatPriv := by
  simp only [nodePostN, inertTy_reassign, confinedCallNormal_reassign, freshArrCallNormal_reassign, publicPostN_reassign, directPublicPostN_reassign, noConfinedPostN_reassign, publicCellsPostN_reassign, publicSpinesPostN_reassign]

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (claims : List (PointClaim ι))
    (conf : Table) (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    checkNode (reassign G η) (images.reassign η) codes sums claims conf l node c stepK deriv extraSpec extraConf effect =
      checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect := by
  simp only [checkNode, nodePostN_reassign, noConfinedPostNOpt_reassign, inertTy_reassign, nonViewTy_reassign,
    confinedCallNormal_reassign, modCallSpecWith_reassign, callNormalFrame_reassign, Parametricity.stableAtOf_reassign]

/-! ## Soundness of `checkNode` -/

/-- Flat-confinement property: no heap location anywhere in `h` (inside or
outside `Priv`) stores a reference into `Priv`. -/
def AllHeapNoPriv (h : Heap) (Priv : Nat → Prop) : Prop :=
  ∀ (loc : Nat) (v : Val), h[loc]? = some v → NoPriv Priv v

theorem allHeapNoPriv_empty (h : Heap) : AllHeapNoPriv h (fun _ => False) :=
  fun _ _ _ _ _ hf => hf

/-- Witnessed local-object confinement invariant at `(l, ρ, h)` for a specific
private set `Priv ⊆ [m₀, h.length)`. -/
def ConfinedWith (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap)
    (Priv : Nat → Prop) : Prop :=
  let nc := conf.at l
  (∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length) ∧
  ClosedOut h Priv ∧
  OwnedFields ρ nc.owned Priv ∧
  OwnedArrays h ρ nc.ownedArr Priv ∧
  OwnedSpines ρ nc.ownedSpines Priv ∧
  HoldersCoverB (width l) ρ nc.holders Priv ∧
  (conf.flatPriv = true → AllHeapNoPriv h Priv)

/-- The semantic confinement invariant at `(l, ρ, h)` relative to entry heap
length `m₀`: there exists a set of private locations `Priv ⊆ [m₀, h.length)`
closed from outside (`ClosedOut h Priv`) containing all owned fields, arrays
and spines of `conf.at l`, and disjoint from every slot `< width` outside
`(conf.at l).holders`. -/
def ConfinedAt (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap) : Prop :=
  ∃ Priv : Nat → Prop, ConfinedWith conf width l ρ m₀ h Priv

/-- Empty confinement holds at every heap and environment (`Priv = ∅`). -/
theorem confinedAt_empty {conf : Table} {width : Nat → Nat} {l : Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (he : conf.at l = {}) : ConfinedAt conf width l ρ m₀ h := by
  refine ⟨fun _ => False, fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => allHeapNoPriv_empty h⟩
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro y _ _ _ _ hf; exact hf

/-- `ConfinedWith` is preserved by an edge passing `edgeOk` with the same `Priv`. -/
theorem confinedWith_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv)
    (hflat : conf.flatPriv = true → AllHeapNoPriv h Priv) :
    ConfinedWith conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h Priv := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hO, hA⟩, hS⟩, hH⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hbd, hcl, ?_, ?_, ?_, ?_, hflat⟩
  · intro x hx
    have h1 := (hO x hx).2
    simp only [mapEnv, hpush]
    exact hof _ h1
  · intro x hx
    have h1 := (hA x hx).2
    simp only [mapEnv, hpush]
    exact hoa _ h1
  · intro x hx
    have h1 := (hS x hx).2
    simp only [mapEnv, hpush]
    exact hos _ h1
  · intro y hy hnm
    rcases hH y hy with hm | ⟨hlt, hnp⟩
    · exact absurd hm hnm
    · simp only [mapEnv, hpush]
      exact hhl _ hlt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnp; cases hnp)

/-- `ConfinedAt` is preserved by an edge passing `edgeOk`. -/
theorem confinedAt_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv)
    (hflat : conf.flatPriv = true → AllHeapNoPriv h Priv) :
    ConfinedAt conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h :=
  ⟨Priv, confinedWith_edge he hbd hcl hof hoa hos hhl hflat⟩

/-- Shifting `OwnedFields` / `OwnedArrays` / `OwnedSpines` / `HoldersCoverB` across `push v ρ`. -/
private theorem shift_ownedFields {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedFields ρ xs Priv) : OwnedFields (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedArrays {hp : Heap} {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedArrays hp ρ xs Priv) : OwnedArrays hp (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedSpines {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedSpines ρ xs Priv) : OwnedSpines (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_holdersCoverB {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (hv : NoPriv Priv v) (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => simpa [push] using hv
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_map.mpr ⟨k, hkm, rfl⟩)
    simpa [push] using h k (by omega) hk

private theorem shift_holdersCoverB_add0 {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (0 :: hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => exact absurd (List.mem_cons_self) hnm
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hkm, rfl⟩))
    simpa [push] using h k (by omega) hk

private theorem noPriv_ext {n : Nat} {W : WorldT n} {h h' : Heap} {Priv : Nat → Prop} {v : Val}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hno : NoPriv Priv v) :
    NoPriv (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) v := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  intro l hl hp'
  rcases hp' with hp | ⟨hge, _⟩
  · exact hno l hl hp
  · have hlt : l < h.length := by
      have htb := refsOk_tmRefsBelow hok hv
      -- Directly from `leaves_lt_of_refsOkN` through `RefsOk` on a value:
      by_cases hi : Inert allC v
      · exact False.elim ((NoPriv.of_inert hi (Priv := fun _ => True)) l hl trivial)
      · exact htb v (vals_all allC _ .empty true false (mem_vals_self hi)) l hl
    omega

/-- Multi-step heap prefix for `Purity.inspectTerm`. -/
private theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → HeapVals h → h.IsPrefix h' := by
  intro k
  induction k with
  | zero =>
    intro h h' t t' hst _ _
    cases hst; exact List.prefix_refl _
  | succ k ih =>
    intro h h' t t' hst hp hh
    cases hst with
    | next hs hrest =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
      exact hpref.trans (ih hrest hp' (step_heapVals hs hh))

private theorem prefix_keep {h h' : Heap} (hp : h.IsPrefix h') :
    h.length ≤ h'.length ∧ ∀ m, m < h.length → h'[m]? = h[m]? := by
  obtain ⟨xs, rfl⟩ := hp
  exact ⟨by simp, fun m hm => List.getElem?_append_left hm⟩



/-- When every location of `Priv` keeps its exact contents from `h` to `h'`,
`OwnedArrays` is preserved. -/
private theorem ownedArrays_of_same {n : Nat} {W : WorldT n} {h h' : Heap} {ρ : Env} {ownedArr : List Nat}
    {Priv : Nat → Prop} (hoa : OwnedArrays h ρ ownedArr Priv) (hρ : ∀ i, RefsOk W (ρ i))
    (hsame : ∀ loc, Priv loc → h'[loc]? = h[loc]?) :
    OwnedArrays h' ρ ownedArr Priv := by
  intro y hy
  refine ⟨(hoa y hy).1, fun loc hl => ?_⟩
  have hsc_eq : spineCells h' (ρ y) = spineCells h (ρ y) := by
    unfold spineCells; congr 1
    · cases ho : (fieldsOf (ρ y)).lookup arraySpineKey with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid => rw [hvx] at ho; simp only [fieldsOf] at ho; simp [HeapKnowledge.elementsOf, ho]
          all_goals (rw [hvx] at ho; simp [fieldsOf] at ho))
        simp [entriesAt, hsame sp hsp]
    · cases hd : HeapKnowledge.descriptorSpine (ρ y) with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid =>
            rw [hvx] at hd
            cases cc with
            | view s' fmt len =>
              simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
              subst hd
              have hsr := (hρ y) _ (by rw [hvx]; simp [refs] :
                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ y))
              have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
              simp [HeapKnowledge.elementsOf, hnone]
            | _ => simp [HeapKnowledge.descriptorSpine] at hd
          all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd))
        simp [entriesAt, hsame sp hsp]
  exact (hoa y hy).2 loc (by rw [← hsc_eq]; exact hl)

theorem inspect_instantiate_vals {w : Nat} {t : Tm} {ρ : Env} {d : Nat}
    (hp : Purity.inspectTerm t = true) (hc : ProgramCertificates.checkScope (w + d) t = true)
    (hvals : ∀ i, i < w → isVal (ρ i) = true) : Purity.inspectTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · rfl
    · have hi : i - d < w := by simp [ProgramCertificates.checkScope] at hc; omega
      exact Purity.inspect_value (hvals (i - d) hi)
  all_goals
    simp only [Purity.inspect_makeAt_iff, Purity.inspect_arrLit_iff, Purity.inspectTerm,
      Purity.inspectTermList_eq_all, instantiate, instantiateArgs_eq_map, List.all_eq_true,
      List.mem_map, Bool.and_eq_true, ProgramCertificates.checkScope, ProgramCertificates.checkScopes_iff] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

private theorem elemWriteKeep_sound {w : Nat}
    {pre : NodeConf} {expr : Tm} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hcw : isConfArrElemWrite w pre expr = true)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hlt : ∀ loc, Priv loc → loc < s.h.length)
    (hoa : OwnedArrays s.h ρ pre.ownedArr Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ expr) s'.h v) :
    (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    OwnedArrays s'.h ρ pre.ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
    v = .nul := by
  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  obtain ⟨x, iv, y, hex, hxlt, hylt, hxmem, hivc⟩ :
      ∃ x iv y, expr = .writeAt arraySpineKey (.var x) (.setElem (.readAt arraySpineKey (.var x)) iv (.var y)) ∧
        x < w ∧ y < w ∧ x ∈ pre.ownedArr ∧
        (match iv with | .var i => decide (i < w) | .num _ => true | _ => false) = true := by
    generalize heq : expr = e at hcw
    unfold isConfArrElemWrite at hcw
    split at hcw
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hcw
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hxlt⟩, hylt⟩, hxmem⟩, hivc⟩ := hcw
      exact ⟨_, _, _, rfl, hxlt, hylt, hxmem, hivc⟩
    · cases hcw
  rw [hex] at hsteps
  have hvx : isVal (ρ x) = true := hval_lt x hxlt
  have hvy : isVal (ρ y) = true := hval_lt y hylt
  have hviv : isVal (instantiate 0 ρ iv) = true := by
    cases iv with
    | var i =>
      simp only [decide_eq_true_eq] at hivc
      simpa [instantiate] using hval_lt i hivc
    | num _ => rfl
    | _ => simp at hivc
  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
  have hrun : ∀ {k' h1 h2}, Steps k' h1 (.writeAt arraySpineKey (ρ x)
      (.setElem (.readAt arraySpineKey (ρ x)) (instantiate 0 ρ iv) (ρ y))) h2 v →
      h1 = s.h → h2 = s'.h →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := by
    intro k' h1 h2 hst hh1 hh2
    subst hh1
    have hnoWrite : ∀ (m : Nat) {hm t0 rx}, isVal rx = true →
        (match rx with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) →
        Steps m hm (.writeAt arraySpineKey rx t0) h2 v → False := by
      intro m
      induction m with
      | zero => intro hm t0 rx _ _ hst'; cases hst'; simp [isVal] at hval
      | succ m ih =>
        intro hm t0 rx hvrx hnone hst'
        cases hst' with
        | next st hrest =>
          cases rx with
          | objAt fs c oid =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx hnone hrest
            | writeField _ hfd _ => simp [hfd] at hnone
          | _ =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx trivial hrest
    obtain ⟨flds, cd, oid, hrx⟩ : ∃ flds cd oid, ρ x = .objAt flds cd oid := by
      have key : ∀ {r : Tm}, (∀ f c o, r ≠ .objAt f c o) →
          (match r with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) := by
        intro r hne; cases r with | objAt f c o => exact (hne f c o rfl).elim | _ => trivial
      exact Classical.byContradiction fun h =>
        hnoWrite _ hvx (key fun f c o heq => h ⟨f, c, o, heq⟩) hst
    rw [hrx] at hst
    cases hst with
    | refl => simp [isVal] at hval
    | next st1 hst1 =>
      cases st1 with
      | writeC1 s1 => exact absurd s1 (value_no_step rfl)
      | writeC2 _ s1 =>
        cases s1 with
        | setC1 s2 =>
          cases s2 with
          | readC s3 => exact absurd s3 (value_no_step rfl)
          | readProto hnone _ _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readMissing hnone _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readField hfd hlu =>
            rename_i u target
            have htargetP : Priv target := (hoa x hxmem).1 target (by
              simp [hrx, HeapKnowledge.elementsOf, hfd])
            cases hst1 with
            | refl => simp [isVal] at hval
            | next st2 hst2 =>
              have huval : isVal u = true := heapVals_of_indexed s target u hlu
              obtain ⟨b', xs, _, rfl, hcase⟩ :=
                ExpressionEffects.elem_set_inv rfl huval hviv hvy st2
              have hlenW : (entries s.W).length = s.h.length := by
                have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
              rcases hcase with ⟨cell, hcell, rfl, rfl⟩ | ⟨idx, _, _, rfl, rfl⟩
              · have hcm : some cell ∈ xs := by
                  unfold elemLoc at hcell
                  cases hi' : indexOfBits b' with
                  | none => simp [hi'] at hcell
                  | some ix =>
                    simp only [hi', Option.bind_some] at hcell
                    cases hq : xs[ix]? with
                    | none => simp [hq] at hcell
                    | some o =>
                      simp only [hq, Option.bind_some] at hcell
                      cases hcell
                      exact List.mem_of_getElem? hq
                have hcell_in_spine : some cell ∈ spineCells s.h (ρ x) := by
                  simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                    Option.bind_some, spineEntries, List.mem_append]
                  exact .inl hcm
                have hcellP : Priv cell := (hoa x hxmem).2 cell hcell_in_spine
                cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr xs) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h.set cell (ρ y)).set target (.arr xs) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc _ hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      have hnc : cell ≠ loc := fun e => hnp (e ▸ hcellP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_set_ne hnc]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_⟩, rfl⟩
                    obtain ⟨ocell, hrole_cell⟩ := spineCells_role_elem s.ok (hρ_ok x) hcell_in_spine
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → ∀ oc, roleAt s.W m ≠ some (.owned oc .elem)) →
                        some loc ∈ entriesAt s'.h sp → some loc ∈ entriesAt s.h sp := by
                      intro sp hne hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < (s.h.set cell (ρ y)).length := by
                            simpa using (List.getElem?_eq_some_iff.mp hlu).1
                          simpa [entriesAt, hh', List.getElem?_set_self hlt0, hlu] using hme
                        · have hnc : cell ≠ m := fun e => hne m rfl ocell (e ▸ hrole_cell)
                          simpa [entriesAt, hh', List.getElem?_set_ne hteq, List.getElem?_set_ne hnc] using hme
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact .inl ((hoa z hz).2 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inl (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            rw [hrz] at hm; simp only [Footprints.fieldsOf] at hm
                            have hsr : SlotRole arraySpineKey (roleAt s.W m) :=
                              (hρ_ok z) (.slot arraySpineKey m) (by
                                rw [hrz]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair hm))
                            rw [hce] at hsr; exact hsr
                          | _ => rw [hrz] at hm; simp [Footprints.fieldsOf] at hm) hl)))
                    · exact .inl ((hoa z hz).2 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inr (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, ov, hov⟩ := hsr.2
                              rw [← hm, hov] at hce; cases hce
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm) hl)))
              · cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr _) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h ++ [ρ y]).set target (.arr (placeAt xs idx s.h.length)) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc hlt0 hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_append_left hlt0]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_⟩, rfl⟩
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → m < s.h.length) →
                        (∀ c, some c ∈ entriesAt s.h sp → Priv c) →
                        some loc ∈ entriesAt s'.h sp → PrivExt loc := by
                      intro sp hspLt hspOld hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < s.h.length := (List.getElem?_eq_some_iff.mp hlu).1
                          have hlt_app : target < (s.h ++ [ρ y]).length := by rw [List.length_append]; omega
                          simp only [entriesAt, hh', List.getElem?_set_self hlt_app,
                            Option.bind_some, spineEntries, Option.getD_some] at hme
                          rcases ExpressionEffects.placeAt_mem hme with hme | rfl
                          · exact .inl ((hoa x hxmem).2 loc (by
                              simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                                Option.bind_some, spineEntries, List.mem_append]
                              exact .inl hme))
                          · exact .inr ⟨Nat.le_refl _, by rw [hh']; simp⟩
                        · have hlt0 : m < s.h.length := hspLt m rfl
                          simp only [entriesAt, hh', List.getElem?_set_ne hteq,
                            List.getElem?_append_left hlt0] at hme
                          exact .inl (hspOld loc hme)
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact hcellIn
                        (fun m hm => hlt m ((hoa z hz).1 m (by
                          cases hrz : ρ z <;> simp_all [HeapKnowledge.elementsOf, Footprints.fieldsOf])))
                        (fun c hc => (hoa z hz).2 c (by simp only [spineCells, List.mem_append]; exact .inl hc))
                        hl
                    · exact hcellIn
                        (fun m hm => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, _, hov⟩ := hsr.2
                              have hltW := roleAt_lt hov
                              omega
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm)
                        (fun c hc => (hoa z hz).2 c (by simp only [spineCells, List.mem_append]; exact .inr hc))
                        hl
        | setC2 _ s2 => exact absurd s2 (value_no_step hviv)
        | setC3 _ _ s2 => exact absurd s2 (value_no_step hvy)
      | writeField hv_bad _ _ => simp [isVal] at hv_bad
  exact hrun hsteps rfl rfl

omit [DecidableEq ι] in
/-- From a safe call returning a fresh array region (`freshRegionResult`) or fresh typed-array view
(`freshBufferResult && freshObjectResult`), its spine and every element cell lie in `[s.h.length, s'.h.length)`. -/
theorem freshArrResult_owned {G : NormalGraph ι} {T : Fam} {eff : CallEffects.Effect}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {t v : Tm}
    (hfr : (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult)) = true)
    (hsafe : SafePost (excOf G) T
      (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf t)
        (ExpressionEffects.actualsOf t) s.h) s.n s.W s.h t)
    (hsteps : Steps k s.h t s'.h v) (hval : isVal v = true) (hkn : k < s.n) :
    (∀ loc, HeapKnowledge.elementsOf v = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
    (∀ loc, some loc ∈ spineCells s'.h v → s.h.length ≤ loc ∧ loc < s'.h.length) := by
  have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
  have hworld : ∀ {j n : Nat} {W : WorldT n} {h1 h2 : Heap} {t1 t2 : Tm} {Q : Post},
      j < n → WorldAdm W → HeapOk n W h1 → Steps j h1 t1 h2 t2 → SafePost (excOf G) T Q n W h1 t1 → isVal t2 = true →
      ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ HeapOk m U h2 ∧ RefsOk U t2 := by
    intro j; induction j with
    | zero =>
      intro n W h1 h2 t1 t2 Q hlt _ hok hst hs hv0
      cases hst; cases n with | zero => omega | succ n => exact ⟨n + 1, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hok, hs.1⟩
    | succ j ih =>
      intro n W h1 h2 t1 t2 Q hlt _ _ hst hs hv0
      cases n with
      | zero => omega
      | succ n =>
        cases hst with
        | next step rest =>
          rcases hs.2 with (⟨hv1, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
          · exact absurd step (value_no_step hv1)
          · exact absurd step hth.no_step
          · obtain ⟨rfl, rfl⟩ := Step_det step step'
            obtain ⟨m, hm, U, hU, hokU, hrefU⟩ := ih (Nat.lt_of_succ_lt_succ hlt) hadm₁ hok₁ rest hs' hv0
            exact ⟨m, Nat.le_trans hm (Nat.le_succ n), U,
              WExt_trans (by simpa [trunc_trunc] using WExt_trunc hm hW₁) hU, hokU, hrefU⟩
  obtain ⟨mU, hmU, U, hWext, hokU, hrefU⟩ := hworld hkn s.adm s.ok hsteps hsafe hval
  have hlenU : s'.h.length = (entries U).length := by simpa using hokU.1.1
  have hcell_lt : ∀ sp loc, sp < s'.h.length → some loc ∈ entriesAt s'.h (some sp) → loc < s'.h.length := by
    intro sp loc hsp_lt hmem
    obtain ⟨r, hr⟩ : ∃ r, roleAt U sp = some r :=
      ⟨(roles U)[sp]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
    obtain ⟨w, hw, _, hrefw⟩ := hokU.2 sp r hr
    simp only [entriesAt, hw, Option.bind_some] at hmem
    cases w with
    | arr ls =>
      simp only [spineEntries, Option.getD_some] at hmem
      have hsr := hrefw (.elem loc) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some loc, hmem, rfl⟩)
      obtain ⟨o, hrc⟩ := hsr; have := roleAt_lt hrc; omega
    | viewSpine f b cs =>
      simp only [spineEntries, Option.getD_some] at hmem
      have hmem_cs : loc ∈ cs := by
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem; cases heq; exact hx
      have hsr := hrefw (.elem loc) (by simp only [refs]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨loc, hmem_cs, rfl⟩))
      obtain ⟨o, hrc⟩ := hsr; have := roleAt_lt hrc; omega
    | _ => simp [spineEntries] at hmem
  rcases Bool.or_eq_true_iff.mp hfr with hreg | hbuf_fo
  · obtain ⟨sp, ls, hsp, hge_sp, hls, hcs⟩ := CallEffects.Effect.callPost_freshRegion hreg hcp
    have hsp_lt : sp < s'.h.length := (List.getElem?_eq_some_iff.mp hls).1
    have hds_none : HeapKnowledge.descriptorSpine v = none := by
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hsp hrefU
        cases cd with
        | view sv f m =>
          have hsr := hrefU _ (by simp [refs] :
            Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
          simp [Footprints.spineOf, Footprints.fieldsOf] at hsp
          simp only [hsp, Option.isNone_some] at hsr
          exact absurd hsr.1 (by decide)
        | _ => rfl
      | _ => rfl
    refine ⟨fun loc hl => ?_, fun loc hl => ?_⟩
    · have heq : loc = sp := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hl
          simp only [Footprints.spineOf, Footprints.fieldsOf] at hsp
          simp only [HeapKnowledge.elementsOf, hsp, Option.some.injEq] at hl
          exact hl.symm
        | _ => rw [hv0] at hsp; simp [Footprints.spineOf, Footprints.fieldsOf] at hsp
      subst heq; exact ⟨hge_sp, hsp_lt⟩
    · simp only [Footprints.spineOf] at hsp
      simp only [spineCells, hds_none, entriesAt, hsp, hls, Option.bind_some, spineEntries, Option.getD_some, List.append_nil] at hl
      exact ⟨hcs loc hl, hcell_lt sp loc hsp_lt (by simp [entriesAt, hls, spineEntries, hl])⟩
  · simp only [Bool.and_eq_true] at hbuf_fo
    obtain ⟨hbuf, hfo⟩ := hbuf_fo
    obtain ⟨⟨bv, hvb, hbv_ge⟩, hcells_ge⟩ := CallEffects.Effect.callPost_freshBuffer hbuf hcp
    obtain ⟨⟨fs, cd, oid, rfl⟩, hown⟩ := CallEffects.Effect.callPost_freshObject hfo hcp
    have hown_lt : ∀ k loc, fs.lookup k = some loc → loc < s'.h.length := by
      intro k loc hlk
      have hsr := hrefU (.slot k loc) (TolerantFrames.Reach.slot_mem_refs (lookup_mem_pair hlk))
      simp only [RefOk, SlotRole] at hsr
      cases hr : roleAt U loc with
      | none => rw [hr] at hsr; cases hsr
      | some _ => have := roleAt_lt hr; omega
    have hds_lt : ∀ sp, HeapKnowledge.descriptorSpine (.objAt fs cd oid) = some sp → sp < s'.h.length := by
      intro sp hds
      cases cd with
      | view sv f m =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
        have hsr := hrefU _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
        obtain ⟨b, o, hrc⟩ := hsr.2
        have := roleAt_lt hrc; omega
      | _ => simp [HeapKnowledge.descriptorSpine] at hds
    have hds_ge : ∀ sp, HeapKnowledge.descriptorSpine (.objAt fs cd oid) = some sp → s.h.length ≤ sp := by
      intro sp hds
      by_cases hlt : sp < s.h.length
      · exfalso
        simp only [HeapKnowledge.viewBufferOf, hds] at hvb
        cases hgs : s'.h[sp]? with
        | none => rw [hgs] at hvb; cases hvb
        | some w =>
          rw [hgs] at hvb
          cases w with
          | viewSpine f' b' cs' =>
            simp only [Option.some.injEq] at hvb; subst hvb
            have hlenS : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
            have hsp_ltW : sp < (roles s.W).length := by simp [roles]; omega
            obtain ⟨r, hrS⟩ : ∃ r, roleAt s.W sp = some r := ⟨(roles s.W)[sp]'hsp_ltW, List.getElem?_eq_getElem hsp_ltW⟩
            have hrU : roleAt U sp = some r := WExt_roleAt hWext (by simpa [roleAt_trunc] using hrS)
            obtain ⟨w₀, hw₀, hcat0, _⟩ := s.ok.2 sp r hrS
            obtain ⟨w₁, hw₁, hcat1, _⟩ := hokU.2 sp r hrU
            rw [hgs] at hw₁; cases hw₁
            cases hbk : r.base with
            | spine sf =>
              cases sf with
              | array => simp only [Cat, hbk] at hcat1; obtain ⟨_, hEq⟩ := hcat1; cases hEq
              | view f0 N0 b0 =>
                simp only [Cat, hbk] at hcat0 hcat1
                obtain ⟨cs0, hEq0, _⟩ := hcat0; subst hEq0
                obtain ⟨_, hEq1, _⟩ := hcat1; cases hEq1
                have hblt := HeapOk.view_buf_lt s.ok hw₀
                omega
            | field _ | cell _ | elem => simp only [Cat, hbk, isSourceVal] at hcat1; cases hcat1
            | identity => simp only [Cat, hbk] at hcat1; cases hcat1
          | _ => cases hvb
      · exact Nat.le_of_not_lt hlt
    refine ⟨fun loc hl => ?_, fun loc hl => ?_⟩
    · simp only [HeapKnowledge.elementsOf] at hl
      cases hlk : fs.lookup arraySpineKey with
      | some sp =>
        rw [hlk] at hl; simp only [Option.some.injEq] at hl; subst hl
        exact ⟨hown sp (List.mem_map.mpr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩), hown_lt _ _ hlk⟩
      | none =>
        rw [hlk] at hl
        cases cd with
        | view sv f m =>
          simp only [Option.some.injEq] at hl; subst hl
          exact ⟨hds_ge sv rfl, hds_lt sv rfl⟩
        | _ => cases hl
    · refine ⟨hcells_ge loc hl, ?_⟩
      simp only [spineCells, Footprints.fieldsOf, List.mem_append] at hl
      rcases hl with hl | hl
      · cases hlk : fs.lookup arraySpineKey with
        | none => rw [hlk] at hl; simp [entriesAt] at hl
        | some sp => rw [hlk] at hl; exact hcell_lt sp loc (hown_lt _ _ hlk) hl
      · cases hds : HeapKnowledge.descriptorSpine (.objAt fs cd oid) with
        | none => rw [hds] at hl; simp [entriesAt] at hl
        | some sp => rw [hds] at hl; exact hcell_lt sp loc (hds_lt sp hds) hl

/-- Evaluating `.readAt f rv` in a heap satisfying `AllHeapNoPriv h Priv` leaves
the heap unchanged and yields a `NoPriv Priv` value. -/
private theorem steps_readAt_allHeapNoPriv {Priv : Nat → Prop} :
    ∀ {k : Nat} {h h' : Heap} {f : PropKey} {rv v : Val},
      HeapVals h → isVal rv = true → isVal v = true → AllHeapNoPriv h Priv →
      Steps k h (.readAt f rv) h' v → h' = h ∧ NoPriv Priv v
  | 0, _, _, _, _, _, _, _, hv, _, hst => by cases hst; simp [isVal] at hv
  | k + 1, h, h', f, rv, v, hh, hrv, hv, hall, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hrv)
      | readField _ hget =>
        cases hr with
        | refl => exact ⟨rfl, hall _ _ hget⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | readProto _ _ hget =>
        exact steps_readAt_allHeapNoPriv hh (hh _ _ hget) hv hall hr
      | readMissing _ _ =>
        cases hr with
        | refl => exact ⟨rfl, NoPriv.of_inert (by exact ⟨fun a => by cases a <;> rfl, rfl⟩)⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Every plain-value term instantiated at values evaluates to a value in `ρ` or
a literal, with `RefsOk W` and `NoPriv Priv` when `freeSlotsNotIn` holds. -/
private theorem instantiate_plainVal_ok {n width : Nat} {W : WorldT n} {ρ : Env}
    {holders : List Nat} {Priv : Nat → Prop} {t : Tm}
    (hpv : ProgramTyping.isPlainValTerm t = true)
    (hun : freeSlotsNotIn width 0 holders t = true)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hρ_ok : ∀ i, RefsOk W (ρ i))
    (hhl : HoldersCoverB width ρ holders Priv) :
    isVal (instantiate 0 ρ t) = true ∧ RefsOk W (instantiate 0 ρ t) ∧ NoPriv Priv (instantiate 0 ρ t) := by
  cases t with
  | var i =>
    simp only [freeSlotsNotIn, Nat.not_lt_zero, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Nat.sub_zero] at hun
    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact ⟨hval_lt i hun.1, hρ_ok i, hhl i hun.1 (fun hm => by rw [List.contains_iff_mem.mpr hm] at hun; cases hun.2)⟩
  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
    refine ⟨rfl, fun _ hr => by simp [instantiate, refs] at hr,
      NoPriv.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩⟩
  | _ => simp [ProgramTyping.isPlainValTerm] at hpv

/-- Evaluating `.makeAt .absent ns args` with plain-value arguments in a heap
satisfying `AllHeapNoPriv h Priv` extends `h` only with those arguments,
preserving `AllHeapNoPriv h' PrivExt`. -/
private theorem steps_flatMakeAt_allHeapNoPriv {n k : Nat} {W : WorldT n} {h h' : Heap}
    {ns : List PropKey} {vs : List Tm} {v : Val} {Priv : Nat → Prop}
    (hok : HeapOk n W h) (hall : AllHeapNoPriv h Priv)
    (hvs : ∀ u ∈ vs, isVal u = true ∧ RefsOk W u ∧ NoPriv Priv u)
    (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent ns vs) h' v) :
    AllHeapNoPriv h' (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hr =>
    cases hs with
    | @makeArg _ _ _ _ _ _ _ _ ha _ hs' =>
      exact absurd hs' (value_no_step (hvs _ (List.mem_of_getElem? ha)).1)
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length ns) .absent (h.length + vs.length)) = true := rfl
      cases hr with
      | refl =>
        intro loc u hu
        by_cases hlt : loc < h.length
        · rw [List.append_assoc, List.getElem?_append_left hlt] at hu
          have hlocW : loc < (entries W).length := by
            have := hok.1.1; simp only [toList, List.length_map] at this; omega
          have ⟨e, he⟩ : ∃ e, (entries W)[loc]? = some e := ⟨(entries W)[loc], List.getElem?_eq_getElem hlocW⟩
          obtain ⟨u', hu', _, hoku⟩ := hok.2 loc e.1 (by simp [roleAt, roles, he])
          rw [hu] at hu'; cases hu'
          exact noPriv_ext hok hoku (hall loc u hu)
        · rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hu
          rcases List.mem_append.mp (List.mem_of_getElem? hu) with hmem | hnul
          · exact noPriv_ext hok (hvs u hmem).2.1 (hvs u hmem).2.2
          · simp only [List.mem_singleton] at hnul; subst hnul
            exact NoPriv.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Updating a heap satisfying `AllHeapNoPriv h Priv` at one location with a
`NoPriv Priv` value preserves `AllHeapNoPriv h' Priv`. -/
private theorem steps_writeAt_allHeapNoPriv {k : Nat} {h h' : Heap} {f : PropKey}
    {lhs rhs v : Val} {Priv : Nat → Prop}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hv : isVal v = true)
    (hall : AllHeapNoPriv h Priv) (hno : NoPriv Priv rhs)
    (hst : Steps k h (.writeAt f lhs rhs) h' v) : AllHeapNoPriv h' Priv := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | @writeField _ _ _ _ loc _ _ _ _ _ =>
      cases hr with
      | refl =>
        unfold AllHeapNoPriv
        intro m u hu
        by_cases hml : m = loc
        · subst hml
          rw [List.getElem?_set_self'] at hu
          cases hh : h[m]? with
          | none => rw [hh] at hu; cases hu
          | some _ => rw [hh] at hu; simp at hu; subst hu; exact hno
        · rw [List.getElem?_set_ne (Ne.symm hml)] at hu
          exact hall m u hu
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-- **Witnessed single-node soundness of `checkNode`** (normal exits and framed
return): tracks the exact private location set `Priv ↦ Priv'`, abstracting the
typing assumptions on `ρ` (`hval_lt`, `hscoped`, `hinert_v`, `hCallKeep`) so
both ordinary (`EnvOk`) and masked scoped-callback runs can discharge it. -/
theorem checkNode_sound_normal_with_gen {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hCallKeep : confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)))
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ wp : CallEffects.WorldPreds, sp.Holds wp ρ s.h s'.h)
    (hFreshArr : freshArrCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
      (∀ loc, HeapKnowledge.elementsOf v = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, some loc ∈ spineCells s'.h v → s.h.length ≤ loc ∧ loc < s'.h.length)) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' := by
  let widthFn : Nat → Nat := fun (lbl : Nat) => ((claims[lbl]?).map fun (pc : PointClaim ι) => pc.context.length).getD 0
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hfrOk, houtOk⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨hbd, hcl, hof, hoa, hos, hhl, hflat⟩ := hconf
  dsimp only at hhl; rw [hwl] at hhl
  have hge : ∀ loc, Priv loc → m₀ ≤ loc := fun loc hp => (hbd loc hp).1
  have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
  have hlen : s.h.length ≤ s'.h.length := by
    have key : ∀ {j h₁ h₂ t₁ t₂}, Steps j h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length := by
      intro j h₁ h₂ t₁ t₂ hst
      induction hst with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key hsteps

  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  have hElemWriteKeep : isConfArrElemWrite c.context.length pre node.expression = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := fun hcw =>
    elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
  have unreach_run : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      (∀ loc, Priv loc → s'.h[loc]? = s.h[loc]?) ∧ ClosedOut s'.h Priv ∧ NoPriv Priv v := by
    intro hun
    have hhlv : ∀ y, y < c.context.length → y ∉ pre.holders → isVal (ρ y) = true ∧ NoPriv Priv (ρ y) :=
      fun y hy hnm => ⟨hval_lt y hy, hhl y hy hnm⟩
    have hf := freeSlotsNotIn_sound hhlv node.expression 0 hun
    have hroots := instantiate_noPriv_empty hge htb hf
    obtain ⟨hsame, hcl', hr'⟩ := steps_confined_unreachable (heapVals_of_indexed s) hsteps hlt hcl hroots
    exact ⟨hsame, hcl', noPriv_of_val hr'⟩
  have hframed : l ∈ conf.framedNodes →
      Supported (confinedFootprint pre.owned pre.ownedArr) ρ s.h s'.h := by
    intro hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfrOk
    rcases hfrOk with hnm | hun
    · rw [List.contains_iff_mem.mpr hmem] at hnm; cases hnm
    · exact confinedFootprint_supported hof hoa (unreach_run hun).1
  have houtside : ∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w pre.holders).Supported ρ s.h s'.h := by
    intro w hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at houtOk
    rcases houtOk with hno | ⟨hwAll, hcc⟩
    · have hany : conf.outsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, w), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hweq : w = c.context.length := by
        have h1 := List.all_eq_true.mp hwAll (l, w) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      subst hweq
      rcases hcc with hcc | hcw
      · exact outside_supported hcl hhl (hCallKeep hcc).1
      · exact outside_supported hcl hhl (hElemWriteKeep hcw).1
  refine ⟨hframed, houtside, fun hcw => (hElemWriteKeep hcw).1, fun hcc => (hCallKeep hcc).1, ?_⟩
  let canExtend : Bool :=
    (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
    isConfArrElemWrite c.context.length pre node.expression ||
    confinedCallNormal G images codes sums c node stepK deriv pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf false none conf.flatPriv
  suffices hpost : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) postN.owned Priv' ∧
      OwnedArrays s'.h (push v ρ) postN.ownedArr Priv' ∧
      OwnedSpines (push v ρ) postN.ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) postN.holders Priv' ∧
      (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') by
    obtain ⟨Priv', hsub, h1, h2, h3, h4, h5, h6, h7⟩ := hpost
    exact ⟨Priv', hsub, fun t pushed hmem =>
      confinedWith_edge (width := widthFn) (List.all_eq_true.mp hnormOk (t, pushed) hmem) h1 h2 h3 h4 h5 h6 h7⟩
  have hsub_priv : ∀ loc, Priv loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun _ hp => .inl hp
  have hsub_ext : canExtend = true → ∀ loc, PrivExt loc →
      Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun hc _ hp => hp.imp id (fun h => ⟨hc, h⟩)
  have hbd_ext : ∀ loc, PrivExt loc → m₀ ≤ loc ∧ loc < s'.h.length := by
    intro loc hp
    rcases hp with hp | ⟨h1, h2⟩
    · exact ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩
    · exact ⟨Nat.le_trans hm₀ h1, h2⟩
  have hof_ext : OwnedFields (push v ρ) pre.shift.owned PrivExt :=
    fun x hx loc hl => .inl (shift_ownedFields hof x hx loc hl)
  have hos_ext : OwnedSpines (push v ρ) pre.shift.ownedSpines PrivExt := by
    intro x hx
    obtain ⟨ls, hls, hall⟩ := shift_ownedSpines hos x hx
    exact ⟨ls, hls, fun loc hl => .inl (hall loc hl)⟩
  have hhl_ext : HoldersCoverB c.context.length ρ pre.holders PrivExt :=
    fun y hy hnm => noPriv_ext s.ok (hρ_ok y) (hhl y hy hnm)
  have hEmpty : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) ({} : NodeConf).owned Priv' ∧
      OwnedArrays s'.h (push v ρ) ({} : NodeConf).ownedArr Priv' ∧
      OwnedSpines (push v ρ) ({} : NodeConf).ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) ({} : NodeConf).holders Priv' ∧
      (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') :=
    ⟨fun _ => False, fun _ h => False.elim h, fun _ h => False.elim h, ClosedOut.empty _,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ h => h),
      fun _ => allHeapNoPriv_empty _⟩
  have hShiftUnreach : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      ∃ Priv' : Nat → Prop,
        (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
        (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
        ClosedOut s'.h Priv' ∧
        OwnedFields (push v ρ) pre.shift.owned Priv' ∧
        OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv' ∧
        OwnedSpines (push v ρ) pre.shift.ownedSpines Priv' ∧
        HoldersCoverB (c.context.length + 1) (push v ρ) pre.shift.holders Priv' ∧
        (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') := by
    intro hun
    obtain ⟨hsame, hcl', hnov⟩ := unreach_run hun
    refine ⟨Priv, hsub_priv, fun loc hp => ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩, hcl',
      shift_ownedFields hof, shift_ownedArrays (ownedArrays_of_same hoa hρ_ok hsame),
      shift_ownedSpines hos, shift_holdersCoverB hnov hhl, fun hfp => ?_⟩
    intro loc u hu
    by_cases hp : Priv loc
    · rw [hsame loc hp] at hu; exact hflat hfp loc u hu
    · exact hcl' loc (List.getElem?_eq_some_iff.mp hu).1 hp u hu
  dsimp only [postN, nodePostN, nodePostNCore]
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · have hce_insp : canExtend = true := by simp [canExtend, hinsp]
    simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := prefix_keep hpref
    have hcl_ext : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl (fun m hm _ => hkeep m hm)
    have hoa_ext : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := by
      have hoa' := ownedArrays_of_same hoa hρ_ok (fun loc hp => hkeep loc (hlt loc hp))
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨fun loc hl => .inl ((hoa' y hy).1 loc (by simpa [push] using hl)),
             fun loc hl => .inl ((hoa' y hy).2 loc (by simpa [push] using hl))⟩
    by_cases hfarr : (!conf.flatPriv && isFreshArrObjTerm c.context.length pre.ownedSpines node.expression) = true
    · simp only [hfarr, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfarr
      obtain ⟨hfpF, hfarr⟩ := hfarr
      by_cases halloc : conf.allocPriv.contains l = true
      · simp only [halloc, ↓reduceIte]
        cases hex : node.expression with
        | makeAt cc ns args =>
          rw [hex] at hfarr
          cases cc with
          | bound _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | graph _ _ _ _ _ _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | view _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | absent =>
          cases ns with
          | nil => simp [isFreshArrObjTerm] at hfarr
          | cons k1 ns' =>
            cases ns' with
            | nil => simp [isFreshArrObjTerm] at hfarr
            | cons k2 ns'' =>
              cases ns'' with
              | cons _ _ => simp [isFreshArrObjTerm] at hfarr
              | nil =>
                cases args with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons a1 args' =>
                  cases args' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons a2 args'' =>
                    cases args'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases a1 with
                      | var si =>
                        cases a2 with
                        | var pi =>
                      simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
                        decide_eq_true_eq] at hfarr
                      obtain ⟨⟨⟨rfl, rfl⟩, hsi⟩, hpi⟩ := hfarr
                      obtain ⟨ls, hls, hls_priv⟩ := hos si hsi
                      rw [hex] at hsteps
                      simp only [instantiate, instantiateArgs, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hls] at hsteps
                      obtain ⟨hff, hfe, hfc⟩ := steps_makeArrObj_fresh (hval_lt pi hpi) hval hsteps
                      refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                        · exact hof_ext x hx
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                            fun loc hl => .inl (hls_priv loc (hfc loc (by simpa [push] using hl)))⟩
                        · exact hoa_ext x hx
                        | _ => simp [isFreshArrObjTerm] at hfarr
                      | _ => simp [isFreshArrObjTerm] at hfarr
        | letE a b =>
          rw [hex] at hfarr hsteps
          cases a with
          | arrLit args =>
            cases b with
            | makeAt cc ns bargs =>
              cases cc with
              | absent =>
                cases ns with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons k1 ns' =>
                  cases ns' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons k2 ns'' =>
                    cases ns'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases bargs with
                      | nil => simp [isFreshArrObjTerm] at hfarr
                      | cons a1 bargs' =>
                        cases bargs' with
                        | nil => simp [isFreshArrObjTerm] at hfarr
                        | cons a2 bargs'' =>
                          cases bargs'' with
                          | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                          | nil =>
                            cases a1 with
                            | var z =>
                              cases z with
                              | succ _ => simp [isFreshArrObjTerm] at hfarr
                              | zero =>
                                cases a2 with
                                | var pi =>
                                  simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfarr
                                  obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hfarr
                                  have hpi_not_lt : ¬(pi < 1) := by omega
                                  simp only [instantiate, instantiateArgs, ↓reduceIte,
                                    show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                  obtain ⟨hff, hfe, hfc⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi)
                                    (hscoped (pi - 1)) hval hsteps
                                  refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                                    · exact hof_ext x hx
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                                        fun loc hl => .inr (hfc loc (by simpa [push] using hl))⟩
                                    · exact hoa_ext x hx
                                | _ => simp [isFreshArrObjTerm] at hfarr
                            | _ => simp [isFreshArrObjTerm] at hfarr
              | _ => simp [isFreshArrObjTerm] at hfarr
            | _ => simp [isFreshArrObjTerm] at hfarr
          | _ => simp [isFreshArrObjTerm] at hfarr
        | _ => rw [hex] at hfarr; simp [isFreshArrObjTerm] at hfarr
      · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
        by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
        · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
        · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
    · simp only [hfarr, Bool.false_eq_true, ↓reduceIte]
      by_cases hfobj : (isFreshObjectTerm node.expression && (!conf.flatPriv || (isFlatMakeAt node.expression && freeSlotsNotIn c.context.length 0 pre.holders node.expression))) = true
      · simp only [hfobj, ↓reduceIte]
        simp only [Bool.and_eq_true] at hfobj
        obtain ⟨hfobj, hfp_ok⟩ := hfobj
        by_cases halloc : conf.allocPriv.contains l = true
        · simp only [halloc, ↓reduceIte]
          have hff : ∀ loc ∈ fieldLocs v, s.h.length ≤ loc ∧ loc < s'.h.length := by
            cases hex : node.expression with
            | makeAt cc ns args =>
              rw [hex] at hfobj hsteps
              cases cc <;> try simp [isFreshObjectTerm] at hfobj
              simp only [instantiate] at hsteps
              exact steps_makeAt_fresh hsteps hval
            | merge d a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_merge_fresh hsteps hval
            | makeKey a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_makeKey_fresh hsteps hval
            | _ => rw [hex] at hfobj; simp [isFreshObjectTerm] at hfobj
          have hflat_ext : conf.flatPriv = true → AllHeapNoPriv s'.h PrivExt := by
            intro hfp
            simp only [hfp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hfp_ok
            obtain ⟨hfm, hun⟩ := hfp_ok
            cases hex : node.expression with
            | makeAt cc ns args =>
              cases cc with
              | absent =>
                rw [hex] at hfm hun hsteps
                simp only [isFlatMakeAt, List.all_eq_true] at hfm
                simp only [freeSlotsNotIn] at hun
                simp only [instantiate] at hsteps
                have hvs : ∀ u ∈ instantiateArgs 0 ρ args, isVal u = true ∧ RefsOk s.W u ∧ NoPriv Priv u := by
                  intro u hu
                  have hmap : instantiateArgs 0 ρ args = args.map (instantiate 0 ρ) := by
                    clear hu hsteps hun hfm hex; induction args with | nil => rfl | cons a as ih => simp [instantiateArgs]
                  rw [hmap] at hu
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
                  have huna : freeSlotsNotIn c.context.length 0 pre.holders a = true := by
                    clear hu hmap hsteps hfm hex; revert hun ha; induction args with
                    | nil => intro _ ha; cases ha
                    | cons x xs ih =>
                      intro hun ha
                      simp only [freeSlotsNotInAll, Bool.and_eq_true] at hun
                      rcases List.mem_cons.mp ha with rfl | ha'
                      · exact hun.1
                      · exact ih hun.2 ha'
                  exact instantiate_plainVal_ok (hfm a ha) huna hval_lt hρ_ok hhl
                exact steps_flatMakeAt_allHeapNoPriv s.ok (hflat hfp) hvs hval hsteps
              | _ => rw [hex] at hfm; simp [isFlatMakeAt] at hfm
            | _ => rw [hex] at hfm; simp [isFlatMakeAt] at hfm
          refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, hoa_ext, hos_ext, shift_holdersCoverB_add0 hhl_ext, hflat_ext⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
          · exact hof_ext x hx
        · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
          by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
          · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
          · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
      · simp only [hfobj, Bool.false_eq_true, ↓reduceIte]
        by_cases harr : (!conf.flatPriv && isArrLitTerm node.expression) = true
        · simp only [harr, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at harr
          obtain ⟨hfpF, harr⟩ := harr
          by_cases halloc : conf.allocPriv.contains l = true
          · simp only [halloc, ↓reduceIte]
            cases hex : node.expression with
            | arrLit args =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := steps_arrLit_fresh hsteps hval
              refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, ?_, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨ls, rfl, fun loc hl => .inr (hls loc hl)⟩
              · exact hos_ext x hx
            | _ => rw [hex] at harr; simp [isArrLitTerm] at harr
          · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
            · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
        · simp only [harr, Bool.false_eq_true, ↓reduceIte]
          by_cases hnu : (!conf.flatPriv && isNullishTerm node.expression && conf.allocPriv.contains l) = true
          · simp only [hnu, ↓reduceIte]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnu
            obtain ⟨⟨hfpF, hnu_is⟩, _⟩ := hnu
            have hv_nu : v = .nul ∨ v = .undef := by
              cases hex : node.expression <;> rw [hex] at hnu_is hsteps <;> simp [isNullishTerm] at hnu_is
              · exact .inl (PromiseCalls.steps_value rfl hsteps)
              · exact .inr (PromiseCalls.steps_value rfl hsteps)
            have hni : Inert allC v := by
              rcases hv_nu with rfl | rfl <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
            refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext,
              shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · intro loc hl; rcases hv_nu with rfl | rfl <;> simp [push, fieldLocs, fieldsOf] at hl
              · exact hof_ext x hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · rcases hv_nu with rfl | rfl <;>
                  exact ⟨fun loc hl => by simp [push, HeapKnowledge.elementsOf] at hl,
                    fun loc hl => by simp [push, spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt] at hl⟩
              · exact hoa_ext x hx
          simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          cases hex : node.expression with
          | var i =>
            by_cases hilt : i < c.context.length
            · simp only [hilt, ↓reduceIte]
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hilt) hsteps
              have hheq : s'.h = s.h := by
                generalize s'.h = h1 at hsteps ⊢
                cases hsteps with
                | refl => rfl
                | next hs _ => exact absurd hs (value_no_step (hval_lt i hilt))
              subst hveq
              refine ⟨Priv, hsub_priv, hheq ▸ hbd, hheq ▸ hcl, ?_, ?_, ?_, ?_, fun hfp => hheq ▸ hflat hfp⟩
              · intro x hx
                by_cases hi : pre.owned.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · intro loc hl; exact hof i (List.contains_iff_mem.mp hi) loc (by simpa [push] using hl)
                  · exact shift_ownedFields hof x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedFields hof x hx
              · intro x hx
                by_cases hi : pre.ownedArr.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · have h0 := (hheq ▸ hoa) i (List.contains_iff_mem.mp hi)
                    simpa [push] using h0
                  · exact shift_ownedArrays (hheq ▸ hoa) x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedArrays (hheq ▸ hoa) x hx
              · intro x hx
                by_cases hi : pre.ownedSpines.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · have h0 := hos i (List.contains_iff_mem.mp hi)
                    simpa [push] using h0
                  · exact shift_ownedSpines hos x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedSpines hos x hx
              · by_cases hi : pre.holders.contains i = true
                · simp only [hi, ↓reduceIte]; exact shift_holdersCoverB_add0 hhl
                · simp only [hi, Bool.false_eq_true, ↓reduceIte]
                  exact shift_holdersCoverB (hhl i hilt (fun hm => hi (List.contains_iff_mem.mpr hm))) hhl
            · simp only [hilt, ↓reduceIte]; exact hEmpty
          | readAt f a =>
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hex] at hun; simp only [hun, ↓reduceIte]; exact hShiftUnreach (hex ▸ hun)
            · simp only [hex] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
              by_cases hfp : conf.flatPriv = true
              · simp only [hfp, ↓reduceIte]
                cases a with
                | var i =>
                  by_cases hilt : i < c.context.length
                  · simp only [hilt, ↓reduceIte]
                    rw [hex] at hsteps
                    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                    obtain ⟨hheq, hnov⟩ := steps_readAt_allHeapNoPriv (heapVals_of_indexed s) (hval_lt i hilt) hval (hflat hfp) hsteps
                    exact ⟨Priv, hsub_priv, hheq ▸ hbd, hheq ▸ hcl, shift_ownedFields hof,
                      shift_ownedArrays (hheq ▸ hoa), shift_ownedSpines hos,
                      shift_holdersCoverB hnov hhl, fun _ => hheq ▸ hflat hfp⟩
                  · simp only [hilt, ↓reduceIte]; simpa [hfp] using hEmpty
                | _ => simpa [hfp] using hEmpty
              · simp only [hfp, Bool.false_eq_true, ↓reduceIte]
                by_cases hinert : inertTy G c.type = true
                · simp only [hinert, ↓reduceIte]
                  have hni : Inert allC v := hinert_v hinert
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => False.elim h⟩
                · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB_add0 hhl_ext, fun h => False.elim h⟩
          | _ =>
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hex] at hun; simp only [hun, ↓reduceIte]; exact hShiftUnreach (hex ▸ hun)
            · simp only [hex] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
              by_cases hfp : conf.flatPriv = true
              · simp only [hfp, ↓reduceIte]; simpa [hfp] using hEmpty
              · simp only [hfp, Bool.false_eq_true, ↓reduceIte]
                by_cases hinert : inertTy G c.type = true
                · simp only [hinert, ↓reduceIte]
                  have hni : Inert allC v := hinert_v hinert
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => False.elim h⟩
                · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB_add0 hhl_ext, fun h => False.elim h⟩
  · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
    · simp only [hun, ↓reduceIte]
      by_cases hfa : (!conf.flatPriv && freshArrCallNormal G images codes sums c node stepK deriv pre && conf.allocPriv.contains l) = true
      · simp only [hfa, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfa
        obtain ⟨⟨hfpF, hfac⟩, _⟩ := hfa
        have hcc : confinedCallNormal G images codes sums c node stepK deriv pre = true := by
          cases hd : deriv with
          | none => rw [hd] at hfac; simp [freshArrCallNormal] at hfac
          | some d =>
            rw [hd] at hfac; simp only [freshArrCallNormal, Bool.and_eq_true] at hfac
            cases he0 : ExpressionEffects.selectedEffect d with
            | none => rw [he0] at hfac; simp at hfac
            | some eff =>
              rw [he0] at hfac; simp only [Bool.and_eq_true] at hfac
              simp only [confinedCallNormal, hfac.1.1, hfac.1.2, he0, hfac.2.1, Bool.true_or, Bool.and_self]
        have hce_fa : canExtend = true := by simp [canExtend, hcc]
        obtain ⟨hkeep_out, hoa_c, hel_v, hcells_v⟩ := hFreshArr hfac
        have hcl_ext : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl hkeep_out
        have hoa_v : OwnedArrays s'.h (push v ρ) (0 :: pre.shift.ownedArr) PrivExt := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun loc hl => .inr (hel_v loc hl), fun loc hl => .inr (hcells_v loc hl)⟩
          · exact shift_ownedArrays hoa_c x hx
        exact ⟨PrivExt, hsub_ext hce_fa, hbd_ext, hcl_ext, hof_ext, hoa_v, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
      · simp only [hfa, Bool.false_eq_true, ↓reduceIte]; exact hShiftUnreach hun
    · simp only [hun, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : (!conf.flatPriv && isConfArrElemWrite c.context.length pre node.expression) = true
      · simp only [hcw, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcw
        obtain ⟨hfpF, hcw⟩ := hcw
        have hce_cw : canExtend = true := by simp [canExtend, hcw]
        obtain ⟨hkeep_out, hoa_c, rfl⟩ := hElemWriteKeep hcw
        exact ⟨PrivExt, hsub_ext hce_cw, hbd_ext, closedOut_of_keep_outside s.ok hcl hkeep_out, hof_ext,
          shift_ownedArrays hoa_c, hos_ext, shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
        have hExtraKeep : (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)) = true →
            (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
            OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
          intro hxc
          simp only [Bool.and_eq_true] at hxc
          obtain ⟨hec, hsp_any⟩ := hxc
          cases hxs : extraSpec with
          | none => rw [hxs] at hsp_any; cases hsp_any
          | some sp =>
            rw [hxs] at hsp_any
            simp only [Option.any_some, specConfined] at hsp_any
            cases hconv : specToFootprint sp with
            | none => rw [hconv] at hsp_any; cases hsp_any
            | some Φ =>
              rw [hconv] at hsp_any
              obtain ⟨wp, hholds⟩ := hextra_conf hec sp hxs
              exact frameConfined_sound hsp_any (specToFootprint_post hconv hholds) s.ok s'.ok hof hoa hρ_ok hρ'_ok
        have hCallCase : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
              (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true →
            ∃ Priv' : Nat → Prop,
              (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
              (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
              ClosedOut s'.h Priv' ∧
              OwnedFields (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).owned Priv' ∧
              OwnedArrays s'.h (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedArr Priv' ∧
              OwnedSpines (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedSpines Priv' ∧
              HoldersCoverB (c.context.length + 1) (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).holders Priv' ∧
              (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') := by
          intro hcc0
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcc0
          obtain ⟨hfpF, hcc⟩ := hcc0
          have hce_cc : canExtend = true := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · simp [canExtend, h1]
            · simp [canExtend, h2]
          obtain ⟨hkeep_out, hoa_c⟩ : (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
              OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · exact hCallKeep h1
            · exact hExtraKeep h2
          have hcl_c : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl hkeep_out
          have hoa_sh : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := shift_ownedArrays hoa_c
          by_cases hinert : inertTy G c.type = true
          · simp only [hinert, ↓reduceIte]
            have hni : Inert allC v := hinert_v hinert
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext,
              shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
          · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext,
              shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
        cases hex : node.expression with
        | writeAt f a b =>
          cases a with
          | var x =>
            cases b with
            | var y =>
              by_cases hwc : (f != arraySpineKey && x < c.context.length && y < c.context.length &&
                  (!pre.holders.contains y || (!conf.flatPriv && pre.owned.contains x))) = true
              · simp only [hwc, ↓reduceIte]
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
                  Bool.not_eq_true', List.contains_iff_mem] at hwc
                obtain ⟨⟨⟨hfne, hxlt⟩, hylt⟩, hy_or_x⟩ := hwc
                rw [hex] at hsteps; simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                have hcond : NoPriv Priv (ρ y) ∨ ∀ loc ∈ fieldLocs (ρ x), Priv loc :=
                  hy_or_x.imp (fun hnm => hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)) (fun h => hof x h.2)
                obtain ⟨hlenw, hcl', -, hsp⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval hfne (hρ_ok x) hcl hcond hsteps
                have hbd' : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < s'.h.length := by
                  intro loc hp; rw [hlenw]; exact hbd loc hp
                have hoa' : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv := by
                  intro z hz
                  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
                  refine ⟨fun loc hl => (hoa z₀ hz₀).1 loc (by simpa [push] using hl), fun loc hl => ?_⟩
                  have := hsp (ρ z₀) (hρ_ok z₀)
                  exact (hoa z₀ hz₀).2 loc (by simpa [push, this] using hl)
                have hflat' : conf.flatPriv = true → AllHeapNoPriv s'.h Priv := by
                  intro hfp
                  have hnoy : NoPriv Priv (ρ y) := by
                    rcases hy_or_x with hnm | ⟨hfpF, _⟩
                    · exact hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)
                    · rw [hfp] at hfpF; cases hfpF
                  exact steps_writeAt_allHeapNoPriv (hval_lt x hxlt) (hval_lt y hylt) hval (hflat hfp) hnoy hsteps
                have hvnul : v = .nul := by
                  have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hx : ρ x = rx at hsteps hvx
                  generalize hy : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ _ _ =>
                      cases hr with
                      | refl => rfl
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                subst hvnul
                exact ⟨Priv, hsub_priv, hbd', hcl', shift_ownedFields hof, hoa', shift_ownedSpines hos,
                  shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl, hflat'⟩
              · simp only [hwc, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
            | _ =>
              by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
                  (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
              · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
              · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty
          | _ =>
            by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
                (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
            · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
            · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty
        | _ =>
          by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
              (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
          · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
          · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty

theorem checkNode_sound_normal_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ wp : CallEffects.WorldPreds, sp.Holds wp ρ s.h s'.h) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' :=
  checkNode_sound_normal_with_gen hchk hwl
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    he.1 (fun hinert => inertTy_sound hinert (he'.2 0 c.type rfl))
    hρ_ok hρ'_ok hm₀ htb hconf hval hsteps
    (fun hcc => by
      unfold confinedCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          rcases Bool.or_eq_true_iff.mp hfc with hfr | hsp
          · have hpf : Post (PromiseCalls.callerFrame eff node.expression) ρ s.h s'.h :=
              PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
            exact frameConfined_sound hfr hpf s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok
          · cases hcs : PromiseCalls.callerSpec eff node.expression with
            | none => rw [hcs] at hsp; cases hsp
            | some sp =>
              rw [hcs] at hsp
              simp only [Option.any_some, specConfined] at hsp
              cases hconv : specToFootprint sp with
              | none => rw [hconv] at hsp; cases hsp
              | some Φ =>
                rw [hconv] at hsp
                have hholds := PromiseCalls.callerSpec_holds hcs hcp
                exact frameConfined_sound hsp (specToFootprint_post hconv hholds) s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok)
    hextra_conf
    (fun hfac => by
      unfold freshArrCallNormal at hfac
      cases hd : deriv with
      | none => rw [hd] at hfac; cases hfac
      | some d =>
        rw [hd] at hfac
        simp only [Bool.and_eq_true] at hfac
        obtain ⟨⟨hdc, hops⟩, hfc_fr⟩ := hfac
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc_fr; cases hfc_fr
        | some eff =>
          rw [heff] at hfc_fr
          simp only [Bool.and_eq_true] at hfc_fr
          obtain ⟨hfc, hfr⟩ := hfc_fr
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf : Post (PromiseCalls.callerFrame eff node.expression) ρ s.h s'.h :=
            PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          obtain ⟨hkeep_out, hoa_c⟩ := frameConfined_sound hfc hpf s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok
          obtain ⟨hel_v, hcells_v⟩ := freshArrResult_owned hfr hsafe hsteps hval hkn
          exact ⟨hkeep_out, hoa_c, hel_v, hcells_v⟩)

/-- **Single-node soundness of `checkNode`** (normal exits and framed return):
wrapper over `checkNode_sound_normal_with`. -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
        t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h := by
  obtain ⟨Priv, hcw⟩ := hconf
  obtain ⟨h1, h2, _, _, Priv', _, hex⟩ :=
    checkNode_sound_normal_with hchk hcodes hsums hwl he he' hρ_ok hρ'_ok hkS hm₀ htb hcw hval href hsteps hkn
      (fun h => by cases h)
  exact ⟨h1, h2, fun t pushed hmem => ⟨Priv', hex t pushed hmem⟩⟩

/-- **Single-node soundness of `checkNode` on the handler edge** with `Priv = ∅`. -/
theorem checkNode_sound_handler_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h (fun _ => False) := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ho⟩, ha⟩, hs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩ := hchk
  refine ⟨fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => allHeapNoPriv_empty h⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

/-- **Single-node soundness of `checkNode` on the handler edge**: the handler
target's `owned`, `ownedArr`, `ownedSpines` are empty, so `ConfinedAt` holds
at `Priv = ∅` for every heap and environment. -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h :=
  ⟨fun _ => False, checkNode_sound_handler_with hchk hh⟩

/-! ## Entry-old public heap closure and caller-side `@state` framing -/

/-- Entry-old publicness and fresh-field invariant at `(l, ρ, h)`:
1. When `(conf.at l).publicSlots` is non-empty, `OldPublicClosed W₀ h₀ h` holds
   and every slot in `(conf.at l).publicSlots` holds a `DirectOldPublic W₀ h₀` value.
2. Every slot in `(conf.at l).freshFields` has all own field locations (including
   `arraySpineKey`) at or above `h₀.length`. -/
def OldPublicAt {k₀ : Nat} (conf : Table) (l : Nat) (ρ : Env) (W₀ : WorldT k₀) (h₀ h : Heap) : Prop :=
  ((conf.at l).publicSlots ≠ [] →
    ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
    ∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) ∧
  (∀ x ∈ (conf.at l).freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)

theorem oldPublicAt_empty {k₀ : Nat} {conf : Table} {l : Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : (conf.at l).publicSlots = []) (hf : (conf.at l).freshFields = []) : OldPublicAt conf l ρ W₀ h₀ h :=
  ⟨fun hne => absurd he hne, fun _ hx => by rw [hf] at hx; cases hx⟩

theorem oldPublicAt_edge {k₀ : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : post.publicSlots ≠ [] →
      ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
      ∀ x ∈ post.publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x))
    (hfresh : ∀ x ∈ post.freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc) :
    OldPublicAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W₀ h₀ h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hP := he.1.1.1.1.1.2
  have hF := he.1.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨fun hne => ?_, fun x hx fk loc hfl => ?_⟩
  · cases hd : (conf.at t).publicSlots with
    | nil => exact absurd hd hne
    | cons y ys =>
      have hy : y ∈ (conf.at t).publicSlots := by rw [hd]; exact List.mem_cons_self
      have hy_in := (hP y hy).2
      have hne_post : post.publicSlots ≠ [] := fun hp => by rw [hp] at hy_in; cases hy_in
      obtain ⟨hcl, hpub⟩ := hpost hne_post
      refine ⟨hcl, fun x hx => ?_⟩
      simp only [mapEnv, hpush]
      exact hpub _ (hP x (hd ▸ hx)).2
  · simp only [mapEnv, hpush] at hfl
    exact hfresh _ (hF x hx).2 fk loc hfl

/-- Every location selected by a `localRegion owned ownedArr freshF` lies at or
above `m₀`. -/
theorem localRegion_mem_ge {m₀ : Nat} {h : Heap} {ρ : Env} {owned ownedArr freshF : List Nat} {Priv : Nat → Prop}
    (hbd : ∀ l, Priv l → m₀ ≤ l)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → m₀ ≤ loc)
    {r : Region} (hlr : localRegion owned ownedArr freshF r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    m₀ ≤ l := by
  cases r with
  | field x fk =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, beq_iff_eq] at hm
    rcases hlr with hfx | hloc
    · exact hff x hfx fk l (lookup_mem_pair hm)
    · split at hloc
      · rename_i heq
        have hfk : fk = arraySpineKey := by simpa using heq
        subst hfk
        have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
        have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
          cases hρx : ρ x with
          | objAt fs c oid =>
            rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
            simp [HeapKnowledge.elementsOf, hm]
          | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
        exact hbd l ((hoa x hx).1 l hel)
      · rename_i hne
        have hfk : fk ≠ arraySpineKey := by simpa using hne
        have hx : x ∈ owned := List.contains_iff_mem.mp hloc
        have hfl : l ∈ fieldLocs (ρ x) := by
          simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
          exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
        exact hbd l (hof x hx l hfl)
  | fields x =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    rcases hlr with hfx | hox
    · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
      exact hff x hfx fk l' hmem
    · exact hbd l (hof x hox l hm)
  | cells x =>
    simp only [localRegion, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact hbd l ((hoa x hlr).2 l hm)
  | spine x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      exact hbd l ((hoa x hlr).1 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | path x p fk =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      rcases hlr with hfx | hloc
      · exact hff x hfx fk l (lookup_mem_pair hm)
      · split at hloc
        · rename_i heq
          have hfk : fk = arraySpineKey := by simpa using heq
          subst hfk
          have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
          have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
            cases hρx : ρ x with
            | objAt fs c oid =>
              rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
              simp [HeapKnowledge.elementsOf, hm]
            | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
          exact hbd l ((hoa x hx).1 l hel)
        · rename_i hne
          have hfk : fk ≠ arraySpineKey := by simpa using hne
          have hx : x ∈ owned := List.contains_iff_mem.mp hloc
          have hfl : l ∈ fieldLocs (ρ x) := by
            simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
            exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
          exact hbd l (hof x hx l hfl)
    | cons _ _ => simp [localRegion] at hlr
  | pathFields x p =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      rcases hlr with hfx | hox
      · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
        exact hff x hfx fk l' hmem
      · exact hbd l (hof x hox l hm)
    | cons _ _ => simp [localRegion] at hlr
  | pathCells x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      exact hbd l ((hoa x hlr).2 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | _ => cases hlr

/-- Soundness of `modCallSpec`: recovers `sp.wf` and `sp.Holds (CallEffects.WorldPreds.ofWorld s.W)`. -/
theorem modCallSpec_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {sp : CallEffects.EffectSpec} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hms : modCallSpec G images codes sums c node stepK deriv = some sp)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    sp.wf = true ∧ sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
  unfold modCallSpec at hms
  cases hd : deriv with
  | none => rw [hd] at hms; cases hms
  | some d =>
    rw [hd] at hms
    dsimp only at hms
    by_cases hcond : (derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d) = true
    · simp only [hcond, ↓reduceIte] at hms
      obtain ⟨hdc, hops⟩ := Bool.and_eq_true_iff.mp hcond
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hms; cases hms
      | some eff =>
        rw [heff] at hms
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        dsimp only at hms
        cases hcs : PromiseCalls.callerSpec eff node.expression with
        | some sp' =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          exact ⟨PromiseCalls.callerSpec_wf hcs, PromiseCalls.callerSpec_holds hcs hcp⟩
        | none =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          refine ⟨by simp [CallEffects.EffectSpec.ofFootprint, CallEffects.EffectSpec.wf, CallEffects.EffectRegion.wf], ?_⟩
          exact (CallEffects.EffectSpec.holds_base_keep_iff _ _ _ _ _).mpr
            (PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp))
    · simp only [hcond] at hms; cases hms

/-- `ConfinedClosure` factory invariant at `(l, ρ, W, h)`: every slot in
`(conf.at l).modClosure` holds a factory closure whose direct call from any
heap `h1` at least as long as `h` modifies only locations `loc` with
`isConfined W loc = true`. -/
def ModClosureAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  ∀ x ∈ (conf.at l).modClosure,
    ∀ {k : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
      h.length ≤ h1.length →
      (∀ a ∈ args, isVal a = true) →
      Steps k h1 (.invoke (ρ x) .undef args) h2 u →
      isVal u = true →
      ∀ loc, loc < h1.length → isConfined W loc = false → h2[loc]? = h1[loc]?

theorem modClosureAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (he : (conf.at l).modClosure = []) : ModClosureAt conf l ρ W h := by
  intro x hx; rw [he] at hx; cases hx

private theorem isConfined_false_of_admissible {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') {loc : Nat} (hnc : isConfined s'.W loc = false) :
    isConfined s.W loc = false := by
  cases h : isConfined s.W loc with
  | false => rfl
  | true =>
    exfalso
    simp only [isConfined, Option.any_eq_true] at h
    obtain ⟨r, hr, ho⟩ := h
    have hr' : roleAt s'.W loc = some r := by
      have ht : roleAt (trunc s'.n ha.1 s.W) loc = some r := by rwa [roleAt_trunc]
      exact WExt_roleAt ha.2 ht
    simp [isConfined, hr', ho] at hnc

theorem modClosureAt_transfer_le {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hle : s.h.length ≤ s'.h.length)
    (hmc : ModClosureAt conf l ρ s.W s.h) :
    ModClosureAt conf l ρ s'.W s'.h := by
  intro x hx k h1 h2 u args h1le hargs hst hv loc hlt hnc
  exact hmc x hx (Nat.le_trans hle h1le) hargs hst hv loc hlt (isConfined_false_of_admissible ha hnc)

theorem modClosureAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h) (hmc : ModClosureAt conf l ρ s.W s.h) :
    ModClosureAt conf l ρ s'.W s'.h :=
  modClosureAt_transfer_le ha (by rw [hh]; exact Nat.le_refl _) hmc

theorem modClosureAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modClosure,
      ∀ {k : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
        h.length ≤ h1.length →
        (∀ a ∈ args, isVal a = true) →
        Steps k h1 (.invoke (push v ρ x) .undef args) h2 u →
        isVal u = true →
        ∀ loc, loc < h1.length → isConfined W loc = false → h2[loc]? = h1[loc]?) :
    ModClosureAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.2.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k h1 h2 u args h1le hargs hst hv loc hlt hnc
  simp only [mapEnv, hpush] at hst
  exact hpost _ (hM x hx).2 h1le hargs hst hv loc hlt hnc

omit [DecidableEq ι] in
private theorem instantiateArgs_isVal_of_pureVal {G : NormalGraph ι} {ctx : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n}
    (he : EnvOk G ctx ρ n W) :
    ∀ {args : List Tm}, args.all (isPureValArgLocal ctx.length) = true →
      ∀ a ∈ instantiateArgs 0 ρ args, isVal a = true
  | [], _, _, ha => by cases ha
  | e :: es, hall, a, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [instantiateArgs, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · cases e with
      | var i =>
        simp only [isPureValArgLocal, decide_eq_true_eq] at hall
        obtain ⟨A, hA⟩ : ∃ A, ctx[i]? = some A := ⟨ctx[i], List.getElem?_eq_getElem hall.1⟩
        simpa [instantiate] using (meaning_value (he.2 i A hA)).1
      | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
      | _ => simp [isPureValArgLocal] at hall
    · exact instantiateArgs_isVal_of_pureVal he hall.2 a hmem

private theorem steps_len_le {k : Nat} {h h' : Heap} {t t' : Tm} (hst : Steps k h t h' t') :
    h.length ≤ h'.length := by
  induction hst with
  | refl => exact Nat.le_refl _
  | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih

/-- Soundness of `modCallSpecWith`: recovers `sp.wf` and `sp.Holds (CallEffects.WorldPreds.ofWorld s.W)`,
discharging `modClosureSpec` from `ModClosureAt`. -/
theorem modCallSpecWith_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {conf : Table} {l : Nat}
    {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {sp : CallEffects.EffectSpec} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    sp.wf = true ∧ sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
  unfold modCallSpecWith at hms
  by_cases hmc : isModClosureCallTerm c.context.length (conf.at l).modClosure node.expression = true
  · simp only [hmc, ↓reduceIte, Option.some.injEq] at hms; subst hms
    refine ⟨rfl, steps_len_le hsteps, fun loc u hu => ?_⟩
    cases hex : node.expression with
    | invoke fn recv args =>
      rw [hex] at hmc hsteps
      cases fn with
      | var fi =>
        cases recv with
        | undef =>
          simp only [isModClosureCallTerm, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hmc
          obtain ⟨⟨_, hfimem⟩, hargs_ok⟩ := hmc
          have hargs_v := instantiateArgs_isVal_of_pureVal he hargs_ok
          have hst' : Steps k s.h (.invoke (ρ fi) .undef (instantiateArgs 0 ρ args)) s'.h v := by
            simpa [instantiate] using hsteps
          have hlt : loc < s.h.length := (List.getElem?_eq_some_iff.mp hu).1
          cases hc : isConfined s.W loc with
          | true =>
            have hlt' : loc < s'.h.length := Nat.lt_of_lt_of_le hlt (steps_len_le hsteps)
            refine ⟨s'.h[loc]'hlt', List.getElem?_eq_getElem hlt', ?_⟩
            simp [modClosureSpec, CallEffects.EffectSpec.bnd, CallEffects.EffectSpec.cov,
              CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hc,
              CallEffects.maxChanges, Footprints.Change.Holds]
          | false =>
            have hkeep := hmcl fi hfimem (Nat.le_refl _) hargs_v hst' hval loc hlt hc
            refine ⟨u, by rw [hkeep, hu], ?_⟩
            simp [modClosureSpec, CallEffects.EffectSpec.bnd, CallEffects.EffectSpec.cov,
              CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hc,
              Footprints.Change.Holds]
        | _ => simp [isModClosureCallTerm] at hmc
      | _ => simp [isModClosureCallTerm] at hmc
    | _ => rw [hex] at hmc; simp [isModClosureCallTerm] at hmc
  · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hms
    exact modCallSpec_sound hms hcodes hsums he hkS hval href hsteps hkn

theorem callNormalFrame_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {fr : Footprint} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hcf : callNormalFrame G images codes sums c node stepK deriv = some fr)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    Footprints.Post fr ρ s.h s'.h := by
  unfold callNormalFrame at hcf
  cases hd : deriv with
  | none => rw [hd] at hcf; cases hcf
  | some d =>
    rw [hd] at hcf
    dsimp only at hcf
    by_cases hcond : (derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d) = true
    · simp only [hcond, ↓reduceIte] at hcf
      obtain ⟨hdc, hops⟩ := Bool.and_eq_true_iff.mp hcond
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hcf; cases hcf
      | some eff =>
        rw [heff] at hcf
        simp only [Option.some.injEq] at hcf; subst hcf
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        exact PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
    · simp only [hcond] at hcf; cases hcf

/-- Soundness of `callFrameNodes`: every `(l, fr) ∈ conf.callFrameNodes` yields
a valid `FrameSpec.modSpec (EffectSpec.ofFootprint fr) []` for Rule Meet. -/
theorem checkNode_sound_callFrame {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ fr, (l, fr) ∈ conf.callFrameNodes →
      (FrameSpec.modSpec (CallEffects.EffectSpec.ofFootprint fr) []).SupportedIn stepK ρ s.h s'.h := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, hcfOk⟩, _⟩⟩, _⟩, _⟩, _⟩ := hchk
  intro fr hmem
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcfOk
    rcases hcfOk with hno | hall
    · have hany : conf.callFrameNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, fr), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hcf : callNormalFrame G images codes sums c node stepK deriv = some fr := by
        have h1 := List.all_eq_true.mp hall (l, fr) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      have hpost := callNormalFrame_sound hcf hcodes hsums he hkS hval href hsteps hkn
      have hwf : (CallEffects.EffectSpec.ofFootprint fr).wf = true := by
        simp [CallEffects.EffectSpec.ofFootprint, CallEffects.EffectSpec.wf, CallEffects.EffectRegion.wf]
      have hsp := (CallEffects.EffectSpec.holds_base_keep_iff fr (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h).mpr hpost
      intro q hq T hs
      exact specKeepsFootprint_supported_gen hwf hs hsp hkS s.ok hρ_ok
        (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
        (fun _ _ _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h) hq

/-- Soundness of `specKeepsOldPublic`: every `OldPublic W₀ h₀` location keeps
its contents across a call meeting `sp.Holds wp` for any `wp` agreeing
with `isConfined W₀` below `h₀.length`. -/
private theorem specKeepsOldPublic_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {ρ : Env}
    {owned ownedArr freshF : List Nat} {Priv : Nat → Prop} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds}
    (hbd : ∀ loc, Priv loc → h₀.length ≤ loc ∧ loc < s.h.length)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays s.h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)
    (hmod : ∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m)
    (hm₀ : h₀.length ≤ s.h.length)
    (hkop : specKeepsOldPublic owned ownedArr freshF sp = true)
    (hsp : sp.Holds wp ρ s.h h') :
    ∀ m, ModuleOwnership.OldPublic W₀ h₀ m → h'[m]? = s.h[m]? := by
  simp only [specKeepsOldPublic, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hkop
  obtain ⟨hdflt, hall⟩ := hkop
  intro m hm
  have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm.1 hm₀
  obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
  have hnc : wp.modLoc m = false := by
    rw [hmod m hm.1]
    exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hm
  have hcov_keep : ∀ c ∈ sp.cov wp ρ s.h m, c = .keep := by
    intro c hc
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with (hk | rfl) | hloc
    · exact hk
    · simp only [CallEffects.EffectRegion.mem, hnc] at hrm; cases hrm
    · cases R with
      | base r =>
        have hge := localRegion_mem_ge (fun l hp => (hbd l hp).1) hof hoa hff hloc hrm
        exact absurd hm.1 (Nat.not_lt.mpr hge)
      | reach _ _ | modState | fields => simp at hloc
  have hbnd : sp.bnd wp ρ s.h m = .keep := by
    unfold CallEffects.EffectSpec.bnd
    cases hcs : sp.cov wp ρ s.h m with
    | nil => exact hdflt
    | cons c cs =>
      have hmax : CallEffects.maxChanges (c :: cs) ∈ sp.cov wp ρ s.h m := by
        rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
      exact hcov_keep _ hmax
  obtain ⟨u', hu', hch⟩ := hsp.2 m u hu
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  rw [hu', hch, hu]

/-- Soundness of `callRetAliasSlot`: when a checked call's selected effect
establishes a return-alias link to slot `a`, the normal return value equals `ρ a`. -/
theorem callRetAliasSlot_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {c : PointClaim ι} {node : Node} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {a : Nat}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val}
    (hret : callRetAliasSlot G images codes sums c node stepK deriv = some a)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    v = ρ a := by
  unfold callRetAliasSlot at hret
  cases hd : deriv with
  | none => rw [hd] at hret; cases hret
  | some d =>
    rw [hd] at hret; dsimp only at hret
    split at hret
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hdc, hops⟩ := hok
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hret; cases hret
      | some eff =>
        rw [heff] at hret
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        have hsl := PromiseCalls.sameLinks_holds hcp
        obtain ⟨lk, hlk_mem, hlk_some⟩ := List.exists_of_findSome?_eq_some hret
        split at hlk_some
        · rename_i hlt
          simp only [Option.some.injEq] at hlk_some
          have hholds := hsl lk hlk_mem
          -- `sameLinks` produces `⟨0, b + 1, true, .str "", false⟩`, so `lk.cell = 0`, `lk.alias = true`, `lk.value = b + 1`
          have hlk_shape : lk.cell = 0 ∧ lk.alias = true := by
            cases hex : node.expression with
            | invoke fn r args =>
              rw [hex] at hlk_mem
              simp only [PromiseCalls.sameLinks] at hlk_mem
              obtain ⟨F, _, hFm⟩ := List.mem_filterMap.mp hlk_mem
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hFm
              obtain ⟨p, _, b, _, rfl⟩ := hFm
              exact ⟨rfl, rfl⟩
            | _ => rw [hex] at hlk_mem; simp [PromiseCalls.sameLinks] at hlk_mem
          simp only [hlk_shape.1, hlk_shape.2, ↓reduceIte] at hholds
          have hpos_val : lk.value > 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt; exact hlt.1
          have hval_eq : lk.value = a + 1 := by omega
          rw [hval_eq] at hholds
          simpa [push] using hholds
        · cases hlk_some
    · cases hret

/-- Generalized single-node soundness of `publicSlots` and `modOutsideNodes`,
abstracting typing assumptions on `ρ` so both ordinary and masked scoped runs apply. -/
theorem checkNode_sound_oldPublic_extra_gen {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hwrite_inert : ∀ f x y, node.expression = .writeAt f (.var x) (.var y) →
      x < c.context.length → y < c.context.length → inertTy G (c.context.getD y []) = true → Inert allC (ρ y))
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (holdPubCall : oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ s.h → ModuleOwnership.OldPublicClosed W₀ h₀ s'.h)
    (hmodCall : ∀ sp, modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp →
      specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields sp = true →
      sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ wp : CallEffects.WorldPreds, (∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m) ∧ sp.Holds wp ρ s.h s'.h)
    (hretAliasPub : callRetAliasPub G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, hcl_priv, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  have hfreshPost : ∀ x ∈ freshFieldsPostN c.context.length node.expression (conf.at l),
      ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
    have hsh_ff : ∀ x ∈ (conf.at l).freshFields.map (· + 1),
        ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
      intro x hx fk loc hfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hff y hy fk loc (by simpa [push] using hfl)
    unfold freshFieldsPostN
    by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
    · simp only [hinsp, ↓reduceIte]
      by_cases hft : isFreshFieldsTerm c.context.length node.expression = true
      · simp only [hft, ↓reduceIte]
        intro x hx fk loc hfl
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [push] at hfl
          cases hex : node.expression with
          | makeAt cc ns args =>
            rw [hex] at hft hsteps
            cases cc <;> try simp [isFreshFieldsTerm] at hft
            exact Nat.le_trans hm₀ (steps_makeAt_fresh_all hsteps hval fk loc hfl).1
          | letE a b =>
            rw [hex] at hft hsteps
            cases a with
            | arrLit args =>
              cases b with
              | makeAt cc ns bargs =>
                cases cc with
                | absent =>
                  cases ns with
                  | nil => simp [isFreshFieldsTerm] at hft
                  | cons k1 ns' =>
                    cases ns' with
                    | nil => simp [isFreshFieldsTerm] at hft
                    | cons k2 ns'' =>
                      cases ns'' with
                      | cons _ _ => simp [isFreshFieldsTerm] at hft
                      | nil =>
                        cases bargs with
                        | nil => simp [isFreshFieldsTerm] at hft
                        | cons a1 bargs' =>
                          cases bargs' with
                          | nil => simp [isFreshFieldsTerm] at hft
                          | cons a2 bargs'' =>
                            cases bargs'' with
                            | cons _ _ => simp [isFreshFieldsTerm] at hft
                            | nil =>
                              cases a1 with
                              | var z =>
                                cases z with
                                | succ _ => simp [isFreshFieldsTerm] at hft
                                | zero =>
                                  cases a2 with
                                  | var pi =>
                                    simp only [isFreshFieldsTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hft
                                    obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hft
                                    have hpi_not_lt : ¬(pi < 1) := by omega
                                    simp only [instantiate, instantiateArgs, ↓reduceIte,
                                      show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                    exact Nat.le_trans hm₀ (steps_letArrObj_fresh_all hval hsteps fk loc hfl).1
                                  | _ => simp [isFreshFieldsTerm] at hft
                              | _ => simp [isFreshFieldsTerm] at hft
                | _ => simp [isFreshFieldsTerm] at hft
              | _ => simp [isFreshFieldsTerm] at hft
            | _ => simp [isFreshFieldsTerm] at hft
          | _ => rw [hex] at hft; simp [isFreshFieldsTerm] at hft
        · exact hsh_ff x hx fk loc hfl
      · simp only [hft, Bool.false_eq_true, ↓reduceIte]
        cases hex : node.expression with
        | var i =>
          rw [hex] at hsteps
          by_cases hvi : (decide (i < c.context.length) && (conf.at l).freshFields.contains i) = true
          · simp only [hvi, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvi
            intro x hx fk loc hfl
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [push] at hfl
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hv_eq : v = ρ i := by
                generalize hh' : s'.h = h' at hsteps
                cases hsteps with
                | refl => rfl
                | next hs _ => exact absurd hs (value_no_step (hval_lt i hvi.1))
              rw [hv_eq] at hfl; exact hff i hvi.2 fk loc hfl
            · exact hsh_ff x hx fk loc hfl
          · simp only [hvi, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
        | _ => exact hsh_ff
    · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  apply oldPublicAt_edge hedge ?_ hfreshPost
  intro hne_post
  have hne_pre : (conf.at l).publicSlots ≠ [] := by
    intro hemp
    simp only [nodePostN, publicPostN, publicPostNCore, List.isEmpty_iff.mpr hemp, ↓reduceIte] at hne_post
    exact hne_post rfl
  obtain ⟨hcl, hpub⟩ := hold_pub hne_pre
  have hsh_pub : ∀ x ∈ (conf.at l).publicSlots.map (· + 1), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa [push] using hpub y hy
  have hres_inert : inertTy G c.type = true → ModuleOwnership.DirectOldPublic W₀ h₀ v := fun hi =>
    ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
  have hemp_false : (conf.at l).publicSlots.isEmpty = false := by
    cases h : (conf.at l).publicSlots with
    | nil => exact absurd h hne_pre
    | cons _ _ => rfl
  simp only [nodePostN, publicPostN, publicPostNCore, hemp_false, Bool.false_eq_true, ↓reduceIte] at hne_post ⊢
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := prefix_keep hpref
    have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
      hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀)
    refine ⟨hcl', fun x hx => ?_⟩
    by_cases hres : (inertTy G c.type || resPubExpr c.context.length (conf.at l).publicSlots node.expression) = true
    · simp only [hres, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · change ModuleOwnership.DirectOldPublic W₀ h₀ v
        simp only [Bool.or_eq_true] at hres
        rcases hres with hi | he_case
        · exact hres_inert hi
        · cases hex : node.expression with
          | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
            rw [hex] at hsteps; simp only [instantiate] at hsteps
            rw [PromiseCalls.steps_value (by rfl) hsteps]
            exact ⟨fun _ _ h => by simp [fieldsOf] at h, fun _ h => by simp [HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [spineEntries] at h⟩
          | var i =>
            rw [hex] at he_case hsteps
            simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
            have hv_eq : v = ρ i := by
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step (hval_lt i he_case.1))
            rw [hv_eq]; exact hpub i he_case.2
          | readAt fk e1 =>
            cases e1 with
            | var i =>
              rw [hex] at he_case hsteps
              simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              exact ModuleOwnership.steps_readAt_oldPublic (heapVals_of_indexed s) (hval_lt i he_case.1)
                hval hcl (hpub i he_case.2) hsteps
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | elemAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_elemAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | indexAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_indexAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
      · exact hsh_pub x hx
    · simp only [hres] at hx
      exact hsh_pub x hx
  · simp only [hinsp] at hne_post ⊢
    by_cases hcw : isConfArrElemWrite c.context.length (conf.at l) node.expression = true
    · simp only [hcw, ↓reduceIte]
      have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
      obtain ⟨hkeep, _, rfl⟩ := elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
      have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
        hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀) (fun hp => Nat.not_lt.mpr (hbd m hp).1 hm)
      refine ⟨hcl', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ModuleOwnership.DirectOldPublic.of_nul
      · exact hsh_pub x hx
    · simp only [hcw] at hne_post ⊢
      have hcallBranch :
          (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
             if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
               0 :: (conf.at l).publicSlots.map (· + 1)
             else (conf.at l).publicSlots.map (· + 1)
           else []) ≠ [] →
          ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧
            ∀ x ∈ (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
              if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
                0 :: (conf.at l).publicSlots.map (· + 1)
              else (conf.at l).publicSlots.map (· + 1)
            else []), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
        intro hne_c
        by_cases hkh : (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
            ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
              (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true
        · simp only [hkh, ↓reduceIte]
          have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h := by
            simp only [Bool.or_eq_true] at hkh
            rcases hkh with hcc | hms_any
            · exact holdPubCall hcc hcl
            · cases hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) with
              | none =>
                rw [hms] at hms_any
                cases hes : extraSpec with
                | none => rw [hes] at hms_any; cases hms_any
                | some sp =>
                  rw [hes] at hms_any; simp only [Option.orElse_none, Option.any_some] at hms_any
                  obtain ⟨wp, hmod, hsp⟩ := hextra sp hes
                  exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff hmod hm₀ hms_any hsp)
              | some sp =>
                rw [hms] at hms_any; simp only [Option.orElse_some, Option.any_some] at hms_any
                have hsp := hmodCall sp hms hms_any
                exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff
                  (fun m hm => by simp [CallEffects.WorldPreds.ofWorld, isConfined, hroles m hm]) hm₀ hms_any hsp)
          split
          · rename_i hi
            refine ⟨hcl', fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · rcases Bool.or_eq_true_iff.mp hi with hi | hra
              · exact hres_inert hi
              · exact hretAliasPub hra hpub
            · exact hsh_pub x hx
          · exact ⟨hcl', hsh_pub⟩
        · simp only [hkh] at hne_c; exact absurd rfl hne_c
      cases hex : node.expression with
      | writeAt f e1 e2 =>
        cases e1 with
        | var x =>
          cases e2 with
          | var y =>
            rw [hex] at hne_post hsteps
            dsimp only at hne_post ⊢
            by_cases hwc : (decide (x < c.context.length) && decide (y < c.context.length) &&
                (f != arraySpineKey && (conf.at l).owned.contains x || (conf.at l).freshFields.contains x ||
                  (conf.at l).publicSlots.contains y || inertTy G (c.context.getD y []))) = true
            · simp only [hwc, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
                List.contains_iff_mem] at hwc
              obtain ⟨⟨hxlt, hylt⟩, hcase⟩ := hwc
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hcl_vnul : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧ v = .nul := by
                rcases hcase with ((⟨hfne, hxown⟩ | hxfresh) | hypub) | hyinert
                · obtain ⟨_, _, hkeep, _⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval
                    hfne (hρ_ok x) hcl_priv (.inr fun loc hl => hof x hxown loc hl) hsteps
                  have hvnul : v = .nul := by
                    have hvx := hval_lt x hxlt
                    have hvy := hval_lt y hylt
                    generalize hh' : s'.h = h' at hsteps
                    generalize hrx : ρ x = rx at hsteps hvx
                    generalize hry : ρ y = ry at hsteps hvy
                    cases hsteps with
                    | refl => simp [isVal] at hval
                    | next hs hr =>
                      cases hs with
                      | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                      | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                      | writeField _ _ _ =>
                        cases hr with
                        | refl => rfl
                        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                  refine ⟨hcl.of_keep_below fun m hm => hkeep m fun xl hxl hmeq => ?_, hvnul⟩
                  subst hmeq
                  exact Nat.not_lt.mpr (hbd m (hof x hxown m hxl)).1 hm
                · have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hrx : ρ x = rx at hsteps hvx
                  generalize hry : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ hlk _ =>
                      cases hr with
                      | refl =>
                        have hge := hff x hxfresh f _ (by rw [hrx]; exact lookup_mem_pair hlk)
                        exact ⟨hcl.of_keep_below fun m hm => List.getElem?_set_ne (by omega), rfl⟩
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (hpub y hypub) hsteps
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (ModuleOwnership.DirectOldPublic.of_inert (hwrite_inert f x y hex hxlt hylt hyinert)) hsteps
              obtain ⟨hcl', rfl⟩ := hcl_vnul
              refine ⟨hcl', fun z hz => ?_⟩
              rcases List.mem_cons.mp hz with rfl | hz
              · exact ModuleOwnership.DirectOldPublic.of_nul
              · exact hsh_pub z hz
            · simp only [hwc] at hne_post; exact absurd rfl hne_post
          | _ => rw [hex] at hne_post; exact hcallBranch hne_post
        | _ => rw [hex] at hne_post; exact hcallBranch hne_post
      | _ => rw [hex] at hne_post; exact hcallBranch hne_post

/-- **Single-node soundness of `publicSlots` and `modOutsideNodes`** (normal exits
and `@state`-framed returns): preserves `OldPublicAt` on every normal exit and
discharges `FrameSpec.modSpec` at every `(l, sp) ∈ conf.modOutsideNodes`. -/
theorem checkNode_sound_oldPublic_extra {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (_hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ wp : CallEffects.WorldPreds, (∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m) ∧ sp.Holds wp ρ s.h s'.h) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  have hchk' := hchk
  simp only [checkNode, Bool.and_eq_true] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, _⟩, _⟩, _⟩, _⟩ := hchk'
  have hconf_orig := hconf
  have hold_orig := hold
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  refine ⟨?_, checkNode_sound_oldPublic_extra_gen hchk
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    (fun hi => inertTy_sound hi (he'.2 0 c.type rfl))
    (fun _ _ y _ _ hylt hyinert => by
      have hget : c.context[y]? = some (c.context.getD y []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hylt]; rfl
      exact inertTy_sound hyinert (he.2 y _ hget))
    hρ_ok hm₀ hroles hconf_orig hold_orig hval hsteps
    (fun hcc hcl => by
      unfold oldPublicCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          refine hcl.of_keep_below fun m hm => ?_
          have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm hm₀
          obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
          obtain ⟨u', hu', hch⟩ := hpf.2 m u hu
          rcases hch with rfl | ⟨⟨r', ch'⟩, hmem', hrm', hch'⟩
          · rw [hu', hu]
          · have h1 := List.all_eq_true.mp hfc (r', ch') hmem'
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with rfl | hlr
            · simp only [Change.Holds] at hch'; rw [hu', hch', hu]
            · exact absurd hm (Nat.not_lt.mpr (localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm')))
    (fun sp hms _ => (modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn).2)
    hextra
    (fun hra hpub => by
      simp only [callRetAliasPub, Bool.and_eq_true] at hra
      cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
      | none => rw [hslot] at hra; cases hra.2
      | some a =>
        rw [hslot] at hra
        have hv_eq := callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn
        rw [hv_eq]
        exact hpub a (List.contains_iff_mem.mp hra.2))⟩
  intro sp hmem hne
  obtain ⟨hcl, hpub⟩ := hold_pub hne
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
  rcases hmodOk with hno | ⟨_, hall⟩
  · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
      List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
    rw [hany] at hno; cases hno
  · have hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
      have h1 := List.all_eq_true.mp hall (l, sp) hmem
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
      exact h1.resolve_left (fun h => h rfl)
    obtain ⟨hwf, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
    intro q hq T hT
    exact specKeepsFootprint_supported_gen hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
      (fun x r loc hpx hr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
      (fun x acc loc hpx _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
      (fun x r r' loc hpx hr hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))
      (fun x acc r' loc hpx hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))
      hq

theorem checkNode_sound_oldPublic {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv none false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h :=
  checkNode_sound_oldPublic_extra hchk hcodes hsums he he' hρ_ok hρ'_ok hkS hm₀ hroles hconf hold hmcl hval href hsteps hkn
    (fun _ h => by cases h)

/-- Handler target has empty `publicSlots` and `freshFields`, so `OldPublicAt` holds vacuously. -/
theorem checkNode_sound_oldPublic_handler {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    OldPublicAt conf t.label ρ W₀ h₀ h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact oldPublicAt_empty hchk.1.2.1.1.1.1.1.2 hchk.1.2.1.1.1.1.2

/-! ## Heap-independent direct-public slots and `@stable` paths -/

/-- Heap-independent direct-public invariant at `(l, ρ)` relative to `(W₀, h₀)`:
whenever `(conf.at l).directPublic` is non-empty, `OldPublicClosed W₀ h₀ h₀`
holds at entry and every slot in `(conf.at l).directPublic` holds a
`DirectOldPublic W₀ h₀` value. -/
def DirectPublicAt {k₀ : Nat} (conf : Table) (l : Nat) (ρ : Env) (W₀ : WorldT k₀) (h₀ : Heap) : Prop :=
  (conf.at l).directPublic ≠ [] →
    ModuleOwnership.OldPublicClosed W₀ h₀ h₀ ∧
    ∀ x ∈ (conf.at l).directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)

theorem directPublicAt_empty {k₀ : Nat} {conf : Table} {l : Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (he : (conf.at l).directPublic = []) : DirectPublicAt conf l ρ W₀ h₀ :=
  fun hne => absurd he hne

theorem directPublicAt_edge {k₀ : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W₀ : WorldT k₀} {h₀ : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : post.directPublic ≠ [] →
      ModuleOwnership.OldPublicClosed W₀ h₀ h₀ ∧
      ∀ x ∈ post.directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x)) :
    DirectPublicAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hD := he.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro hne
  cases hd : (conf.at t).directPublic with
  | nil => exact absurd hd hne
  | cons y ys =>
    have hy : y ∈ (conf.at t).directPublic := by rw [hd]; exact List.mem_cons_self
    have hy_in := (hD y hy).2
    have hne_post : post.directPublic ≠ [] := fun hp => by rw [hp] at hy_in; cases hy_in
    obtain ⟨hcl₀, hdir⟩ := hpost hne_post
    refine ⟨hcl₀, fun x hx => ?_⟩
    simp only [mapEnv, hpush]
    exact hdir _ (hD x (hd ▸ hx)).2

/-- A `@stable` field read along path `p` (`p.length < s.n`) at an entry-old
location `l < h₀.length` has identical contents in `s.h` and `h₀`. -/
private theorem stableField_eq_h0 {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s : TolerantFrames.IndexedHeap}
    {x l : Nat} {p : List String} {f : String} {fs : List (PropKey × Nat)} {cd : CallCode} {o : Nat}
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hst : HeapExpressionRules.stableAtOf G Γ x p f = true)
    (hp_lt : p.length < s.n)
    (hrp : HeapKnowledge.readPath s.h (ρ x) p = some (.objAt fs cd o))
    (hlk : fs.lookup (.str f) = some l)
    (hlt0 : l < h₀.length) :
    s.h[l]? = h₀[l]? := by
  simp only [HeapExpressionRules.stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨_, hst⟩ := hst
  cases hT : HeapExpressionRules.pathTys G Γ x p with
  | none => rw [hT] at hst; cases hst
  | some Us =>
    rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
    obtain ⟨B, hB, hvB⟩ := HeapExpressionRules.pathTys_sound he s.ok (Nat.le_of_lt hp_lt) hT hrp
    obtain hv' | hv' | ⟨flds, oid, hv', hS⟩ := HeapExpressionRules.stableFieldPresent_at (hst.2 B hB) hvB
    · cases hv'
    · cases hv'
    cases hv'
    obtain ⟨c, value, hlk_tr, hc_st⟩ := hS.present hlk
    have hle_tr : s.n - p.length ≤ s.n := Nat.sub_le _ _
    have hpos_tr : 0 < s.n - p.length := by omega
    obtain ⟨c_s, hlk_s, rfl⟩ := lookup_trunc_inv hle_tr s.W l c hlk_tr
    have hc_s_zero : ∀ w u, c_s 0 s.pos w u → u = value :=
      fun w u hu => hc_st 0 hpos_tr w u hu
    obtain ⟨u_s, hu_s, hm_s⟩ := s.ok.1.2 l c_s hlk_s
    have hu_s_eq : u_s = value := hc_s_zero _ u_s (hm_s 0 s.pos)
    have hlen₀ : h₀.length = (entries W₀).length := by simpa using hok₀.1.1
    have hlW₀ : l < (toList W₀).length := by simp [toList_length]; omega
    obtain ⟨c₀, hlk₀⟩ : ∃ c₀, lookup W₀ l = some c₀ :=
      ⟨(toList W₀)[l]'hlW₀, List.getElem?_eq_getElem hlW₀⟩
    have hlk_s' := WExt_lookup hwext (lookup_trunc hle W₀ l c₀ hlk₀)
    rw [hlk_s] at hlk_s'; cases hlk_s'
    obtain ⟨u₀, hu₀, hm₀⟩ := hok₀.1.2 l c₀ hlk₀
    have hu₀_eq : u₀ = value := hc_s_zero _ u₀ (hm₀ 0 (Nat.lt_of_lt_of_le s.pos hle))
    rw [hu_s, hu₀, hu_s_eq, hu₀_eq]

/-- Following a `@stable` path `p` (depth `≤ 2`, with `p.length ≤ s.n` when `p.length ≤ 1` or `2 ≤ s.n`)
from a `DirectOldPublic W₀ h₀` root yields a `DirectOldPublic W₀ h₀` value. -/
private theorem stablePath_directOldPublic {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s : TolerantFrames.IndexedHeap}
    {x : Nat} {p : List String} {v : Val}
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hcl₀ : ModuleOwnership.OldPublicClosed W₀ h₀ h₀)
    (hdir : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x))
    (hp_len : p.length ≤ 2) (hsn : p.length ≤ 1 ∨ 2 ≤ s.n)
    (hst : pathAllStable (HeapExpressionRules.stableAtOf G Γ) x [] p = true)
    (hrp : HeapKnowledge.readPath s.h (ρ x) p = some v) :
    ModuleOwnership.DirectOldPublic W₀ h₀ v := by
  have step1 : ∀ {f : String} {u : Val},
      HeapExpressionRules.stableAtOf G Γ x [] f = true →
      HeapKnowledge.readPath s.h (ρ x) [f] = some u →
      ModuleOwnership.DirectOldPublic W₀ h₀ u := by
    intro f u hst1 hr1
    cases hrx : ρ x with
    | objAt fs cd oid =>
      rw [hrx] at hr1
      simp only [HeapKnowledge.readPath] at hr1
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr1
      | some loc =>
        simp only [hlk] at hr1
        have hop : ModuleOwnership.OldPublic W₀ h₀ loc := hdir.1 (.str f) loc (by rw [hrx]; exact lookup_mem_pair hlk)
        have heq := stableField_eq_h0 hok₀ hle hwext he hst1 s.pos
          (hrp := (by simp [HeapKnowledge.readPath, hrx] : HeapKnowledge.readPath s.h (ρ x) [] = some (.objAt fs cd oid)))
          hlk hop.1
        rw [heq] at hr1
        exact hcl₀ loc hop u (by cases hg0 : h₀[loc]? <;> simp [hg0] at hr1 ⊢; exact hr1)
    | _ => rw [hrx] at hr1; simp [HeapKnowledge.readPath] at hr1
  cases p with
  | nil =>
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp; exact hdir
  | cons f1 rest =>
    cases rest with
    | nil =>
      simp only [pathAllStable, Bool.and_true] at hst
      exact step1 hst hrp
    | cons f2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hp_len
      | nil =>
        have hsn2 : 2 ≤ s.n := hsn.resolve_left (by simp)
        simp only [pathAllStable, List.nil_append, Bool.and_true, Bool.and_eq_true] at hst
        obtain ⟨hst1, hst2⟩ := hst
        cases hrx : ρ x with
        | objAt fs1 cd1 oid1 =>
          rw [hrx] at hrp
          simp only [HeapKnowledge.readPath] at hrp
          cases hlk1 : fs1.lookup (.str f1) with
          | none => simp [hlk1] at hrp
          | some l1 =>
            simp only [hlk1] at hrp
            cases hg1 : s.h[l1]? with
            | none => rw [hg1] at hrp; cases hrp
            | some v1 =>
              rw [hg1] at hrp; dsimp only at hrp
              have hr1 : HeapKnowledge.readPath s.h (ρ x) [f1] = some v1 := by
                simp [HeapKnowledge.readPath, hrx, hlk1, hg1]
              have hd1 : ModuleOwnership.DirectOldPublic W₀ h₀ v1 := step1 hst1 hr1
              cases hv1 : v1 with
              | objAt fs2 cd2 oid2 =>
                rw [hv1] at hrp
                simp only [HeapKnowledge.readPath] at hrp
                cases hlk2 : fs2.lookup (.str f2) with
                | none => simp [hlk2] at hrp
                | some l2 =>
                  simp only [hlk2] at hrp
                  have hop2 : ModuleOwnership.OldPublic W₀ h₀ l2 :=
                    hd1.1 (.str f2) l2 (by rw [hv1]; exact lookup_mem_pair hlk2)
                  have heq2 := stableField_eq_h0 hok₀ hle hwext he hst2 (by show 1 < s.n; omega)
                    (hrp := (by rw [hr1, hv1] : HeapKnowledge.readPath s.h (ρ x) [f1] = some (.objAt fs2 cd2 oid2)))
                    hlk2 hop2.1
                  rw [heq2] at hrp
                  exact hcl₀ l2 hop2 v (by cases hg0 : h₀[l2]? <;> simp [hg0] at hrp ⊢; exact hrp)
              | _ => rw [hv1] at hrp; simp [HeapKnowledge.readPath] at hrp
        | _ => rw [hrx] at hrp; simp [HeapKnowledge.readPath] at hrp

/-- Every location selected by `directPublicRegion dpaths` (when every `(x, p) ∈ dpaths`
resolves to a `DirectOldPublic W₀ h₀` value in `s.h`) satisfies `OldPublic W₀ h₀`. -/
private theorem oldPublic_of_directPublicRegion {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {dpaths : List (Nat × List String)} {r : Region} {l : Nat}
    (hd : ∀ x p, (x, p) ∈ dpaths → ∀ v, HeapKnowledge.readPath h (ρ x) p = some v →
      ModuleOwnership.DirectOldPublic W₀ h₀ v)
    (hdr : directPublicRegion dpaths r = true)
    (hm : r.mem ρ h l = true) :
    ModuleOwnership.OldPublic W₀ h₀ l := by
  cases r with
  | field x fk =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem, beq_iff_eq] at hm
    exact (hd x [] hdr (ρ x) rfl).1 fk l (lookup_mem_pair hm)
  | fields x =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hm
    obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
    exact (hd x [] hdr (ρ x) rfl).1 fk l' hmem
  | path x p fk =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm; simp only [beq_iff_eq] at hm
      exact (hd x p hdr v hrp).1 fk l (lookup_mem_pair hm)
  | pathFields x p =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm
      simp only [List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
      exact (hd x p hdr v hrp).1 fk l' hmem
  | spine x p =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm; simp only [beq_iff_eq] at hm
      cases hv : v with
      | objAt fs cd oid =>
        rw [hv] at hm; simp only [HeapKnowledge.elementsOf] at hm
        cases hlk : fs.lookup arraySpineKey with
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact (hd x p hdr v hrp).1 arraySpineKey l' (by rw [hv]; exact lookup_mem_pair hlk)
        | none =>
          rw [hlk] at hm
          cases cd with
          | view sv fmt len =>
            simp only [Option.some.injEq] at hm; subst hm
            exact (hd x p hdr v hrp).2.1 sv (by rw [hv]; rfl)
          | _ => simp at hm
      | _ => rw [hv] at hm; simp [HeapKnowledge.elementsOf] at hm
  | _ => simp [directPublicRegion] at hdr

/-- **`modOutsideNodes` soundness with `directPathsAt`**, generalized over
optional `extraSpec`/`extraConf`. -/
theorem checkNode_sound_directPublic_mod {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l)).SupportedIn
        stepK ρ s.h s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, ⟨⟨hpathsOk, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  intro sp hmem hne
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    have hsn2 : 2 ≤ s.n := by omega
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
    rcases hmodOk with hno | ⟨_, hall⟩
    · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
        have h1 := List.all_eq_true.mp hall (l, sp) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      obtain ⟨hwf, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
      have hdpaths_ok : ∀ x p, (x, p) ∈ conf.directPathsAt l → ∀ u,
          HeapKnowledge.readPath s.h (ρ x) p = some u → ModuleOwnership.DirectOldPublic W₀ h₀ u := by
        intro x p hxp u hrp
        have hne_dp : conf.directPathsAt l ≠ [] := fun h => by rw [h] at hxp; cases hxp
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hpathsOk
        rcases hpathsOk with hemp | ⟨_, hallp⟩
        · exact absurd hemp hne_dp
        · have h1 := hallp (x, p) hxp
          simp only [decide_eq_true_eq, List.contains_iff_mem] at h1
          obtain ⟨⟨⟨_, hxdir⟩, hplen⟩, hst⟩ := h1
          have hne_dir : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hxdir; cases hxdir
          obtain ⟨hcl₀, hdir⟩ := hdirAt hne_dir
          exact stablePath_directOldPublic hok₀ hle hwext he hcl₀ (hdir x hxdir) hplen (.inr hsn2) hst hrp
      intro q hq T hT
      exact specKeepsFootprint_supported_gen_direct hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun x r loc hpx hr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
        (fun x acc loc hpx _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
        (fun x r r' loc hpx hr hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun x acc r' loc hpx hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        hq
        (fun r loc hdr _ hm =>
          ModuleOwnership.oldPublic_not_isConfined hroles (oldPublic_of_directPublicRegion hdpaths_ok hdr hm))
        (fun r r' loc hdr hlr _ hm => by
          have hlt0 := (oldPublic_of_directPublicRegion hdpaths_ok hdr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun _ _ _ h => by simp at h)
        (fun r _ h => by cases r with | pathCells _ p => cases p <;> simp [publicCellsRegion, publicSpinesRegion] at h | spine _ p => cases p <;> simp [publicCellsRegion, publicSpinesRegion] at h | path _ p _ => cases p <;> simp [publicCellsRegion, publicSpinesRegion] at h | _ => simp [publicCellsRegion, publicSpinesRegion] at h)

/-- **Normal-exit propagation of `DirectPublicAt`**, generalized over optional
`extraSpec`/`extraConf` and unmasked environments (`TolerantFramesPoly`). -/
theorem checkNode_sound_directPublic_exits_gen {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hretAliasPub : callRetAliasPub G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v)
    (hreadStable : ∀ f i, node.expression = .readAt (.str f) (.var i) →
      i < c.context.length → i ∈ (conf.at l).directPublic →
      HeapExpressionRules.stableAtOf G c.context i [] f = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ h₀ →
      (∀ y ∈ (conf.at l).directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ y)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      DirectPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨hold_pub, _⟩ := hold
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  apply directPublicAt_edge hedge
  intro hne_post
  dsimp only [nodePostN, directPublicPostN] at hne_post ⊢
  cases hde : (conf.at l).directPublic.isEmpty with
  | true => simp [hde] at hne_post
  | false =>
    have hne_pre : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hde; simp at hde
    obtain ⟨hcl₀, hdir⟩ := hdirAt hne_pre
    refine ⟨hcl₀, fun z hz => ?_⟩
    have hsh_dir : ∀ y ∈ (conf.at l).directPublic.map (· + 1), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ y) := by
      intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      exact hdir y₀ hy₀
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    have hite : ∀ (b : Bool) (a : Nat) (xs : List Nat), z ∈ (if b = true then a :: xs else xs) → (b = true ∧ z = a) ∨ z ∈ xs :=
      fun b _ _ h => by cases b <;> simpa using h
    rcases hite _ _ _ hz with ⟨hadd0, rfl⟩ | hz
    · simp only [Bool.or_eq_true, List.contains_iff_mem] at hadd0
      rcases hadd0 with (hinert | hpub0) | hmatch
      · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hinert)
      · cases hpe : (conf.at l).publicSlots.isEmpty with
          | true => simp [publicPostN, publicPostNCore, hpe] at hpub0
          | false =>
            have hne_p : (conf.at l).publicSlots ≠ [] := fun h => by rw [h] at hpe; simp at hpe
            obtain ⟨hcl, hpub⟩ := hold_pub hne_p
            simp only [publicPostN, publicPostNCore, hpe, Bool.false_eq_true, ↓reduceIte] at hpub0
            by_cases hpi : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
            · simp only [hpi, ↓reduceIte] at hpub0
              split at hpub0
              · rename_i hor
                rcases Bool.or_eq_true_iff.mp hor with hi | hrp
                · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
                · cases hex : node.expression with
                  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
                    rw [hex] at hsteps; simp only [instantiate] at hsteps
                    rw [PromiseCalls.steps_value (by rfl) hsteps]
                    exact ⟨fun _ _ h => by simp [push, fieldsOf] at h, fun _ h => by simp [push, HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [push, spineEntries] at h⟩
                  | var i =>
                    rw [hex] at hrp hsteps
                    simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                    have hv_eq : v = ρ i := by
                      generalize hh' : s'.h = h' at hsteps
                      cases hsteps with
                      | refl => rfl
                      | next hs _ => exact absurd hs (value_no_step (hval_lt i hrp.1))
                    rw [hv_eq]; exact hpub i hrp.2
                  | readAt fk e1 =>
                    cases e1 with
                    | var i =>
                      rw [hex] at hrp hsteps
                      simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                      simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                      exact ModuleOwnership.steps_readAt_oldPublic (heapVals_of_indexed s) (hval_lt i hrp.1)
                        hval hcl (hpub i hrp.2) hsteps
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | elemAt e1 e2 =>
                    cases e1 with
                    | var i =>
                      cases e2 with
                      | var j =>
                        rw [hex] at hrp hsteps
                        simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        exact ModuleOwnership.steps_elemAt_oldPublic (heapVals_of_indexed s)
                          (hval_lt i hrp.1.1) (hval_lt j hrp.1.2) hval hcl (hpub i hrp.2) hsteps
                      | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | indexAt e1 e2 =>
                    cases e1 with
                    | var i =>
                      cases e2 with
                      | var j =>
                        rw [hex] at hrp hsteps
                        simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        exact ModuleOwnership.steps_indexAt_oldPublic (heapVals_of_indexed s)
                          (hval_lt i hrp.1.1) (hval_lt j hrp.1.2) hval hcl (hpub i hrp.2) hsteps
                      | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
              · obtain ⟨y, _, hy⟩ := List.mem_map.mp hpub0; omega
            · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hpub0
              by_cases hcw : isConfArrElemWrite c.context.length (conf.at l) node.expression = true
              · simp only [hcw, ↓reduceIte] at hpub0
                have hvnul : v = .nul := by
                  cases hex : node.expression with
                  | writeAt f obj rhs =>
                    cases obj with
                    | var x =>
                      cases rhs with
                      | setElem rd iv val =>
                        cases rd with
                        | readAt f' obj' =>
                          cases obj' with
                          | var x' =>
                            cases val with
                            | var y =>
                              rw [hex] at hcw hsteps
                              simp only [isConfArrElemWrite, Bool.and_eq_true, decide_eq_true_eq] at hcw
                              have hst_w : Steps k s.h (.writeAt f (ρ x) (.setElem (.readAt f' (ρ x')) (instantiate 0 ρ iv) (ρ y))) s'.h v := by
                                simpa [instantiate] using hsteps
                              have hxval := hval_lt x hcw.1.1.1.2
                              generalize hrx : ρ x = rx at hst_w hxval
                              have hres : ∀ {j h1 h2 t2}, Steps j h1 (.writeAt f rx t2) h2 v → isVal v = true → v = .nul := by
                                intro j; induction j with
                                | zero => intro _ _ _ h hv0; cases h; simp [isVal] at hv0
                                | succ j' ih =>
                                  intro _ _ _ h hv0
                                  cases h with
                                  | next hs hr =>
                                    cases hs with
                                    | writeC1 hs' => exact absurd hs' (value_no_step hxval)
                                    | writeC2 _ _ => exact ih hr hv0
                                    | writeField _ _ _ =>
                                      cases hr with
                                      | refl => rfl
                                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                              exact hres hst_w hval
                            | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                          | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                        | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                      | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                    | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                  | _ => rw [hex] at hcw; simp [isConfArrElemWrite] at hcw
                rw [hvnul]; exact ModuleOwnership.DirectOldPublic.of_nul
              · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hpub0
                have hcall_only : (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                    ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                      (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields))
                    then if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l))
                         then 0 :: (conf.at l).publicSlots.map (· + 1)
                         else (conf.at l).publicSlots.map (· + 1)
                    else []).contains 0 = true → ModuleOwnership.DirectOldPublic W₀ h₀ v := by
                  intro hc0
                  split at hc0
                  · split at hc0
                    · rename_i hi
                      rcases Bool.or_eq_true_iff.mp hi with hi | hra
                      · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
                      · exact hretAliasPub hra hpub
                    · simp only [List.contains_iff_mem, List.mem_map] at hc0; obtain ⟨_, _, h0⟩ := hc0; omega
                  · simp at hc0
                cases hex : node.expression with
                | writeAt f e1 e2 =>
                  cases e1 with
                  | var x =>
                    cases e2 with
                    | var y =>
                      rw [hex] at hpub0 hsteps
                      dsimp only at hpub0
                      split at hpub0
                      · rename_i hwc
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc
                        have hvx := hval_lt x hwc.1.1
                        have hvy := hval_lt y hwc.1.2
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        have hvnul : v = .nul := by
                          generalize hh' : s'.h = h' at hsteps
                          generalize hrx : ρ x = rx at hsteps hvx
                          generalize hry : ρ y = ry at hsteps hvy
                          cases hsteps with
                          | refl => simp [isVal] at hval
                          | next hs hr =>
                            cases hs with
                            | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                            | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                            | writeField _ _ _ =>
                              cases hr with
                              | refl => rfl
                              | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                        rw [hvnul]; exact ModuleOwnership.DirectOldPublic.of_nul
                      · cases hpub0
                    | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
                  | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
                | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
      · simp only [Bool.and_eq_true] at hmatch
        obtain ⟨⟨_, _⟩, hexp⟩ := hmatch
        cases hex : node.expression with
        | var i =>
          rw [hex] at hexp hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hexp
          simp only [instantiate] at hsteps
          have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hexp.1) hsteps
          subst hveq; exact hdir i hexp.2
        | readAt fk e =>
          cases fk with
          | str f =>
            cases e with
            | var i =>
              rw [hex] at hexp
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hexp
              exact hreadStable f i hex hexp.1.1 hexp.1.2 hexp.2 hcl₀ hdir
            | _ => rw [hex] at hexp; cases hexp
          | _ => rw [hex] at hexp; cases hexp
        | _ => rw [hex] at hexp; cases hexp
    · exact hsh_dir z hz

/-- Helper proving `hreadStable` for `checkNode_sound_directPublic_exits_gen`
when `ρ` is typed under `he : EnvOk G c.context ρ s.n s.W`. -/
theorem readStable_directOldPublic {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s s' : TolerantFrames.IndexedHeap}
    {k i : Nat} {f : String} {v : Val}
    (hok₀ : HeapOk k₀ W₀ h₀) (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hilt : i < Γ.length) (hst : HeapExpressionRules.stableAtOf G Γ i [] f = true)
    (hcl₀ : ModuleOwnership.OldPublicClosed W₀ h₀ h₀)
    (hdiri : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ i))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ (.readAt (.str f) (.var i))) s'.h v) :
    ModuleOwnership.DirectOldPublic W₀ h₀ v := by
  have hvi : isVal (ρ i) = true := (meaning_value (he.2 i (Γ[i]'hilt) (List.getElem?_eq_getElem hilt))).1
  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
  have hres_read : ∀ {h2}, Steps k s.h (.readAt (.str f) (ρ i)) h2 v → ModuleOwnership.DirectOldPublic W₀ h₀ v := by
    intro h2 hst_r
    generalize hri : ρ i = ri at hst_r hvi
    cases hst_r with
    | refl => simp [isVal] at hval
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hvi)
      | readField hlk hget =>
        have hveq := PromiseCalls.steps_value (heapVals_of_indexed s _ _ hget) hr
        subst hveq
        have hrp : HeapKnowledge.readPath s.h (ρ i) [f] = some v := by
          simp [HeapKnowledge.readPath, hri, hlk, hget]
        exact stablePath_directOldPublic hok₀ hle hwext he hcl₀ hdiri (by simp) (.inl (by simp))
          (by simp [pathAllStable, hst]) hrp
      | readProto hmiss hproto _ =>
        simp only [HeapExpressionRules.stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
        cases hT : HeapExpressionRules.pathTys G Γ i [] with
        | none => rw [hT] at hst; cases hst.2
        | some Us =>
          rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
          obtain ⟨B, hB, hvB⟩ := HeapExpressionRules.pathTys_sound he s.ok (Nat.zero_le _) hT
            (show HeapKnowledge.readPath s.h (ρ i) [] = some (ρ i) by rfl)
          obtain hv' | hv' | ⟨_, _, hv', hS⟩ := HeapExpressionRules.stableFieldPresent_at (hst.2.2 B hB) hvB
          · rw [hri] at hv'; cases hv'
          · rw [hri] at hv'; cases hv'
          · rw [hri] at hv'; cases hv'
            simp only [StableAt, hmiss] at hS
            rw [hS] at hproto; cases hproto
      | readMissing _ _ =>
        have hveq : v = .undef := PromiseCalls.steps_value (by rfl : isVal .undef = true) hr
        subst hveq; exact ModuleOwnership.DirectOldPublic.of_undef
  exact hres_read hsteps

/-- **Single-node soundness of `directPublic` and `modOutsidePaths`** (normal exits
and `@state`-framed returns using `FrameSpec.modSpec ... (conf.directPathsAt l)`). -/
theorem checkNode_sound_directPublic {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv none false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (_hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (_hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l)).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      DirectPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  refine ⟨checkNode_sound_directPublic_mod hchk hcodes hsums hok₀ hle hwext he hρ_ok hkS hroles hconf hold hdirAt hmcl hval href hsteps hkn,
    checkNode_sound_directPublic_exits_gen hchk
      (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
      (fun hi => inertTy_sound hi (he'.2 0 c.type rfl)) hold hdirAt hval hsteps
      (fun hra hpub => by
        simp only [callRetAliasPub, Bool.and_eq_true] at hra
        cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
        | none => rw [hslot] at hra; cases hra.2
        | some a =>
          rw [hslot] at hra
          rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
          exact hpub a (List.contains_iff_mem.mp hra.2))
      (fun f i hex hilt hidir hst hcl₀ hdir =>
        readStable_directOldPublic hok₀ hle hwext he hilt hst hcl₀ (hdir i hidir) hval (hex ▸ hsteps))⟩

theorem checkNode_sound_directPublic_handler {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    DirectPublicAt conf t.label ρ W₀ h₀ := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact directPublicAt_empty hchk.1.2.1.1.1.2

/-! ## Closed-public (`noConfined`) heap closure and caller-side `@state` framing -/

/-- Heap-independent module-confined slot invariant at `(l, ρ, W)`: every slot
in `(conf.at l).modConfined` has every own field location module-confined in `W`. -/
def ModConfinedAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).modConfined, ∀ k loc, (k, loc) ∈ fieldsOf (ρ x) → isConfined W loc = true

theorem modConfinedAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).modConfined = []) : ModConfinedAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem modConfinedAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hmc : ModConfinedAt conf l ρ s.W) :
    ModConfinedAt conf l ρ s'.W := by
  intro x hx k loc hkl
  have h1 := hmc x hx k loc hkl
  simp only [isConfined] at h1 ⊢
  cases hr : roleAt s.W loc with
  | none => rw [hr] at h1; cases h1
  | some r =>
    rw [hr] at h1
    have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hr]
    rw [WExt_roleAt ha.2 htr]; exact h1

theorem modConfinedAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modConfined, ∀ k loc, (k, loc) ∈ fieldsOf (push v ρ x) → isConfined W loc = true) :
    ModConfinedAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k loc hkl
  simp only [mapEnv, hpush] at hkl
  exact hpost _ (hM x hx).2 k loc hkl

/-- Heap-independent module-confined `let` cell invariant at `(l, ρ, W)`: every
slot in `(conf.at l).modCells` owns `PropKey.str "value"` whose stored value
is always a `PublicValue` in every future extending world and typed heap. -/
def ModCellsAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).modCells,
    ∀ {k' : Nat} (hk' : k' ≤ n) (W' : WorldT k') (h' : Heap),
      WExt (trunc k' hk' W) W' → HeapOk k' W' h' →
      ∃ loc, (fieldsOf (ρ x)).lookup (PropKey.str "value") = some loc ∧
        ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u

theorem modCellsAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).modCells = []) : ModCellsAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem modCellsAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hmc : ModCellsAt conf l ρ s.W) :
    ModCellsAt conf l ρ s'.W := by
  intro x hx k' hk' W' h' hw' hok'
  exact hmc x hx (Nat.le_trans hk' ha.1) W' h'
    (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hk' ha.2) hw') hok'

theorem modCellsAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modCells,
      ∀ {k' : Nat} (hk' : k' ≤ n) (W' : WorldT k') (h' : Heap),
        WExt (trunc k' hk' W) W' → HeapOk k' W' h' →
        ∃ loc, (fieldsOf (push v ρ x)).lookup (PropKey.str "value") = some loc ∧
          ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u) :
    ModCellsAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k' hk' W' h' hw' hok'
  simp only [mapEnv, hpush]
  exact hpost _ (hM x hx).2 hk' W' h' hw' hok'

/-- Closed-public invariant at `(l, ρ, W, h)` extending an entry closed public set
`Cl₀`: whenever `conf.preservesPublicParams` is set or `(conf.at l).noConfined`
is non-empty, there exists a closed set of public locations `Cl ⊇ Cl₀`
(`ClosedPublic W h Cl`) containing all direct references of every slot in
`(conf.at l).noConfined`. -/
def NoConfinedAt {n : Nat} (Cl₀ : Nat → Prop) (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  l ∉ conf.throwOnly →
  (conf.preservesPublicParams.isSome = true ∨ (conf.at l).noConfined ≠ []) →
    ∃ Cl : Nat → Prop, (∀ m, Cl₀ m → Cl m) ∧ ModuleOwnership.ClosedPublic W h Cl ∧
      ∀ x ∈ (conf.at l).noConfined, ModuleOwnership.DirectIn Cl (ρ x)

theorem noConfinedAt_empty {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (hnp : conf.preservesPublicParams = none) (he : (conf.at l).noConfined = []) :
    NoConfinedAt Cl₀ conf l ρ W h := by
  intro _ hne
  rcases hne with h1 | h2
  · rw [hnp] at h1; cases h1
  · exact absurd he h2

theorem noConfinedAt_throwOnly {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (ht : l ∈ conf.throwOnly) :
    NoConfinedAt Cl₀ conf l ρ W h :=
  fun hnot => absurd ht hnot

theorem noConfinedAt_transfer {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hnc : NoConfinedAt Cl₀ conf l ρ s.W s.h) :
    NoConfinedAt Cl₀ conf l ρ s'.W s'.h := by
  intro hnt hne
  obtain ⟨Cl, hsub, hcl, hall⟩ := hnc hnt hne
  refine ⟨Cl, hsub, ?_, hall⟩
  rw [hh]
  refine ⟨fun loc hloc => ?_, hcl.2.1, hcl.2.2⟩
  obtain ⟨r, hr, ho⟩ := hcl.1 loc hloc
  have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hr]
  exact ⟨r, WExt_roleAt ha.2 htr, ho⟩

theorem noConfinedAt_edge {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : (conf.preservesPublicParams.isSome = true ∨ post.noConfined ≠ []) →
      ∃ Cl : Nat → Prop, (∀ m, Cl₀ m → Cl m) ∧ ModuleOwnership.ClosedPublic W h Cl ∧
        ∀ x ∈ post.noConfined, ModuleOwnership.DirectIn Cl (push v ρ x)) :
    NoConfinedAt Cl₀ conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hN := he.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro _ hne
  have hne_post : conf.preservesPublicParams.isSome = true ∨ post.noConfined ≠ [] := by
    rcases hne with h1 | h2
    · exact .inl h1
    · cases hd : (conf.at t).noConfined with
      | nil => exact absurd hd h2
      | cons y ys =>
        have hy : y ∈ (conf.at t).noConfined := by rw [hd]; exact List.mem_cons_self
        have hy_in := (hN y hy).2
        exact .inr fun hp => by rw [hp] at hy_in; cases hy_in
  obtain ⟨Cl, hsub, hcl, hall⟩ := hpost hne_post
  refine ⟨Cl, hsub, hcl, fun x hx => ?_⟩
  simp only [mapEnv, hpush]
  exact hall _ (hN x hx).2

/-- An array value whose own spine location (if any) and every element cell listed
by that spine carry `owner = none` (`isConfined W loc = false`). -/
def PublicCellsVal {n : Nat} (W : WorldT n) (h : Heap) (v : Val) : Prop :=
  ∀ s, (fieldsOf v).lookup arraySpineKey = some s →
    isConfined W s = false ∧
    ∀ ls l, h[s]?.bind spineEntries = some ls → some l ∈ ls → isConfined W l = false

/-- Per-node invariant for `publicCells`. -/
def PublicCellsAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  ∀ x ∈ (conf.at l).publicCells, PublicCellsVal W h (ρ x)

theorem publicCellsAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (he : (conf.at l).publicCells = []) : PublicCellsAt conf l ρ W h := by
  intro x hx; rw [he] at hx; cases hx

theorem publicCellsVal_of_inert {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hi : Inert allC v) : PublicCellsVal W h v := by
  intro s hs
  have h0 := hi.1 (.key arraySpineKey)
  simp only [TolerantFrames.Reach.next] at h0
  rw [h0] at hs; cases hs

theorem publicCellsVal_of_publicValue {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hp : ModuleOwnership.PublicValue W h v) : PublicCellsVal W h v := by
  obtain ⟨Cl, ⟨hnc, _, hcl⟩, hdir⟩ := hp
  intro sp hlk
  have hsp_in : Cl sp := hdir.1 arraySpineKey sp (lookup_mem_pair hlk)
  obtain ⟨r, hr, ho⟩ := hnc sp hsp_in
  refine ⟨by simp [isConfined, hr, ho], fun ls loc hget hmem => ?_⟩
  obtain ⟨u, hu, hse⟩ := Option.bind_eq_some_iff.mp hget
  have hloc_in : Cl loc := (hcl sp hsp_in u hu).2.2 ls loc hse hmem
  obtain ⟨rl, hrl, hol⟩ := hnc loc hloc_in
  simp [isConfined, hrl, hol]

theorem publicCellsAt_transfer {conf : Table} {l : Nat} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hp : PublicCellsAt conf l ρ s.W s.h) : PublicCellsAt conf l ρ s'.W s'.h := by
  intro x hx sp hsp
  obtain ⟨hsp_nc, hcells⟩ := hp x hx sp hsp
  have hlt_w : ∀ m, isConfined s.W m = false → m < s.h.length → isConfined s'.W m = false := by
    intro m hm hmlt
    have hlenW : (entries s.W).length = s.h.length := by
      have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    have htr : isConfined (trunc s'.n ha.1 s.W) m = false := by simpa [isConfined_trunc] using hm
    rw [WExt_isConfined ha.2 (by simp [hlenW, hmlt]), htr]
  refine ⟨?_, fun ls loc hget hmem => ?_⟩
  · by_cases hlt : sp < s.h.length
    · exact hlt_w sp hsp_nc hlt
    · have hlenW : (entries s'.W).length = s'.h.length := by
        have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rw [hh] at hlenW
      have hnone : roleAt s'.W sp = none := List.getElem?_eq_none (by rw [roles_length, hlenW]; omega)
      simp [isConfined, hnone]
  · rw [hh] at hget
    have hloc_nc := hcells ls loc hget hmem
    have hloc_lt : loc < s.h.length := (s.ok.entries_cells hget hmem).2
    exact hlt_w loc hloc_nc hloc_lt

theorem publicCellsAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.publicCells, PublicCellsVal W h (push v ρ x)) :
    PublicCellsAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hPC := he.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx
  simp only [mapEnv, hpush]
  exact hpost _ (hPC x hx).2

/-- Monotone world property for `publicSpines`: if `v` has an own array spine
at `s`, then `isConfined W s = false`. -/
def PublicSpinesVal {n : Nat} (W : WorldT n) (v : Val) : Prop :=
  ∀ s, (fieldsOf v).lookup arraySpineKey = some s → isConfined W s = false

/-- Per-node invariant for `publicSpines`. -/
def PublicSpinesAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).publicSpines, PublicSpinesVal W (ρ x)

theorem publicSpinesAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).publicSpines = []) : PublicSpinesAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem publicSpinesVal_of_publicCells {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hp : PublicCellsVal W h v) : PublicSpinesVal W v :=
  fun sp hlk => (hp sp hlk).1

theorem publicSpinesAt_transfer {conf : Table} {l : Nat} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hp : PublicSpinesAt conf l ρ s.W) : PublicSpinesAt conf l ρ s'.W := by
  intro x hx sp hsp
  have hsp_nc := hp x hx sp hsp
  by_cases hlt : sp < s.h.length
  · have hlenW : (entries s.W).length = s.h.length := by
      have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    have htr : isConfined (trunc s'.n ha.1 s.W) sp = false := by simpa [isConfined_trunc] using hsp_nc
    rw [WExt_isConfined ha.2 (by simp [hlenW, hlt]), htr]
  · have hlenW : (entries s'.W).length = s'.h.length := by
      have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    rw [hh] at hlenW
    have hnone : roleAt s'.W sp = none := List.getElem?_eq_none (by rw [roles_length, hlenW]; omega)
    simp [isConfined, hnone]

theorem publicSpinesAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.publicSpines, PublicSpinesVal W (push v ρ x)) :
    PublicSpinesAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hPS := he.2.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx
  simp only [mapEnv, hpush]
  exact hpost _ (hPS x hx).2

/-- **`modOutsideNodes` soundness with `directPathsAt`, `noConfined`, `publicCells`, and `publicSpines`**,
for non-polymorphic confined runs (`Table.framedFull`). -/
theorem checkNode_sound_mod_nc {k₀ : Nat} {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hncAt : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
      NoConfinedAt Cl₀ conf l ρ s.W s.h)
    (hpcells : PublicCellsAt conf l ρ s.W s.h)
    (hpspines : PublicSpinesAt conf l ρ s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      let ncList := if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l).noConfined else []
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ [] ∨ ncList ≠ [] ∨ (conf.at l).publicCells ≠ [] ∨ (conf.at l).publicSpines ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr
        (conf.at l).freshFields (conf.directPathsAt l) ncList (conf.at l).publicCells (conf.at l).publicSpines).SupportedIn
        stepK ρ s.h s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, ⟨⟨hpathsOk, _⟩, ⟨hpcNv, hpsNv⟩⟩⟩, _⟩, _⟩, ⟨hthrowOk, _⟩⟩ := hchk
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  intro sp hmem
  dsimp only
  intro hne
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    have hsn2 : 2 ≤ s.n := by omega
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
    rcases hmodOk with hno | ⟨_, hall⟩
    · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
        have h1 := List.all_eq_true.mp hall (l, sp) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      obtain ⟨hwf, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
      have hdpaths_ok : ∀ x p, (x, p) ∈ conf.directPathsAt l → ∀ u,
          HeapKnowledge.readPath s.h (ρ x) p = some u → ModuleOwnership.DirectOldPublic W₀ h₀ u := by
        intro x p hxp u hrp
        have hne_dp : conf.directPathsAt l ≠ [] := fun h => by rw [h] at hxp; cases hxp
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hpathsOk
        rcases hpathsOk with hemp | ⟨_, hallp⟩
        · exact absurd hemp hne_dp
        · have h1 := hallp (x, p) hxp
          simp only [decide_eq_true_eq, List.contains_iff_mem] at h1
          obtain ⟨⟨⟨_, hxdir⟩, hplen⟩, hst⟩ := h1
          have hne_dir : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hxdir; cases hxdir
          obtain ⟨hcl₀, hdir⟩ := hdirAt hne_dir
          exact stablePath_directOldPublic hok₀ hle hwext he hcl₀ (hdir x hxdir) hplen (.inr hsn2) hst hrp
      intro q hq T hT
      exact specKeepsFootprint_supported_gen_direct hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun x r loc hpx hr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
        (fun x acc loc hpx _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
        (fun x r r' loc hpx hr hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun x acc r' loc hpx hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        hq
        (fun r loc hdr _ hm =>
          ModuleOwnership.oldPublic_not_isConfined hroles (oldPublic_of_directPublicRegion hdpaths_ok hdr hm))
        (fun r r' loc hdr hlr _ hm => by
          have hlt0 := (oldPublic_of_directPublicRegion hdpaths_ok hdr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun x r loc hnx hr _ hm => by
          have hxm : x ∈ (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then pre.noConfined else []) := List.contains_iff_mem.mp hnx
          cases hmh : conf.modHolders.isSome with
          | false => simp [hmh] at hxm
          | true =>
            cases hme : conf.modConfinedEntry.isEmpty with
            | false => simp [hmh, hme] at hxm
            | true =>
              simp only [hmh, hme, Bool.and_self, ↓reduceIte] at hxm
              have hne_nc : pre.noConfined ≠ [] := fun h => by rw [h] at hxm; cases hxm
              have hnt : l ∉ conf.throwOnly := fun htl => by
                simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.isEmpty_iff] at hthrowOk
                rcases hthrowOk with h1 | h2
                · rw [List.contains_iff_mem.mpr htl] at h1; cases h1
                · exact hne_nc h2.1.1
              obtain ⟨Cl, _, hcl, hnc⟩ := hncAt hmh hme hnt (.inr hne_nc)
              have hr' : ModuleOwnership.rootOf r = some x := by
                cases r <;> first | exact hr | simp [regionRootOf, ModuleOwnership.rootOf] at hr
              exact ModuleOwnership.closedPublic_region_disjoint hcl (hnc x hxm) r hr' hm)
        (fun r loc hpc _ hm => by
          have hcase :
              (∃ x, (x ∈ pre.publicCells ∨ x ∈ pre.publicSpines) ∧ (fieldsOf (ρ x)).lookup arraySpineKey = some loc) ∨
              (∃ x, (x ∈ pre.publicCells ∨ x ∈ pre.publicSpines) ∧ HeapKnowledge.elementsOf (ρ x) = some loc) ∨
              (∃ x ∈ pre.publicCells, some loc ∈ spineCells s.h (ρ x)) := by
            simp only [Bool.or_eq_true] at hpc
            rcases hpc with hpc | hps
            · cases r with
              | field x k =>
                simp only [publicCellsRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpc
                obtain ⟨rfl, hx⟩ := hpc
                simp only [Region.mem, beq_iff_eq] at hm
                exact .inl ⟨x, .inl hx, hm⟩
              | path x p k =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpc
                  obtain ⟨rfl, hx⟩ := hpc
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inl ⟨x, .inl hx, hm⟩
                | cons _ _ => simp [publicCellsRegion] at hpc
              | spine x p =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inr (.inl ⟨x, .inl hpc, hm⟩)
                | cons _ _ => simp [publicCellsRegion] at hpc
              | cells x =>
                simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                simp only [Region.mem, List.contains_iff_mem] at hm
                exact .inr (.inr ⟨x, hpc, hm⟩)
              | pathCells x p =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                  simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
                  exact .inr (.inr ⟨x, hpc, hm⟩)
                | cons _ _ => simp [publicCellsRegion] at hpc
              | _ => simp [publicCellsRegion] at hpc
            · cases r with
              | field x k =>
                simp only [publicSpinesRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hps
                obtain ⟨rfl, hx⟩ := hps
                simp only [Region.mem, beq_iff_eq] at hm
                exact .inl ⟨x, .inr hx, hm⟩
              | path x p k =>
                cases p with
                | nil =>
                  simp only [publicSpinesRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hps
                  obtain ⟨rfl, hx⟩ := hps
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inl ⟨x, .inr hx, hm⟩
                | cons _ _ => simp [publicSpinesRegion] at hps
              | spine x p =>
                cases p with
                | nil =>
                  simp only [publicSpinesRegion, List.contains_iff_mem] at hps
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inr (.inl ⟨x, .inr hps, hm⟩)
                | cons _ _ => simp [publicSpinesRegion] at hps
              | _ => simp [publicSpinesRegion] at hps
          rcases hcase with ⟨x, hx, hlk⟩ | ⟨x, hx, hel⟩ | ⟨x, hx, hsc⟩
          · rcases hx with hx | hx
            · exact (hpcells x hx loc hlk).1
            · exact hpspines x hx loc hlk
          · have hnv : x < c.context.length ∧ nonViewTy G (c.context.getD x []) = true := by
              rcases hx with hx | hx
              · simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hpcNv x hx
              · simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hpsNv x hx
            obtain ⟨A, hA⟩ : ∃ A, c.context[x]? = some A := ⟨c.context[x], List.getElem?_eq_getElem hnv.1⟩
            have hA' : c.context.getD x [] = A := by simp [List.getD_eq_getElem?_getD, hA]
            have hds := nonViewTy_sound (hA' ▸ hnv.2) (he.2 x A hA)
            cases hvx : ρ x with
            | objAt fs cd oid =>
              rw [hvx] at hel hds
              cases hlk : fs.lookup arraySpineKey with
              | some sp =>
                simp only [HeapKnowledge.elementsOf, hlk, Option.some.injEq] at hel
                subst hel
                rcases hx with hx | hx
                · exact (hpcells x hx sp (by simpa [hvx, fieldsOf] using hlk)).1
                · exact hpspines x hx sp (by simpa [hvx, fieldsOf] using hlk)
              | none =>
                cases cd with
                | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds
                | _ => simp [HeapKnowledge.elementsOf, hlk] at hel
            | _ => rw [hvx] at hel; simp [HeapKnowledge.elementsOf] at hel
          · have hnv := List.all_eq_true.mp hpcNv x hx
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hnv
            obtain ⟨A, hA⟩ : ∃ A, c.context[x]? = some A := ⟨c.context[x], List.getElem?_eq_getElem hnv.1⟩
            have hA' : c.context.getD x [] = A := by simp [List.getD_eq_getElem?_getD, hA]
            have hds := nonViewTy_sound (hA' ▸ hnv.2) (he.2 x A hA)
            simp only [spineCells, hds, entriesAt, List.append_nil] at hsc
            cases hlk : (fieldsOf (ρ x)).lookup arraySpineKey with
            | none => rw [hlk] at hsc; simp at hsc
            | some sp =>
              rw [hlk] at hsc
              dsimp only at hsc
              cases hget : s.h[sp]?.bind spineEntries with
              | none => rw [hget] at hsc; cases hsc
              | some ls =>
                rw [hget] at hsc
                exact (hpcells x hx sp hlk).2 ls loc hget hsc)

theorem plainValInNc_isPlainValTerm {width d : Nat} {inNc : Nat → Bool} {t : Tm}
    (h : plainValInNc width inNc d t = true) : ProgramTyping.isPlainValTerm t = true := by
  cases t <;> simp [plainValInNc, ProgramTyping.isPlainValTerm] at h ⊢

theorem plainAllocFlatInNc_isPlainAllocTerm {width : Nat} {inNc : Nat → Bool} :
    ∀ {d : Nat} {t : Tm}, plainAllocFlatInNc width inNc d t = true → ProgramTyping.isPlainAllocTerm t = true := by
  intro d t
  induction t using Tm.induct generalizing d with
  | var _ | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    intro _; rfl
  | read _ a _ =>
    intro h; exact plainValInNc_isPlainValTerm h
  | alloc _ args _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm] at h ⊢
    exact List.all_eq_true.mpr fun a ha => plainValInNc_isPlainValTerm (List.all_eq_true.mp h a ha)
  | arrLit args _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm] at h ⊢
    exact List.all_eq_true.mpr fun a ha => plainValInNc_isPlainValTerm (List.all_eq_true.mp h a ha)
  | setElem a b c iha _ _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, plainValInNc_isPlainValTerm (width := width) (inNc := inNc) (d := d) h.1.2⟩,
      plainValInNc_isPlainValTerm (width := width) (inNc := inNc) (d := d) h.2⟩
  | write _ a b _ ihb =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, ihb h.2⟩
  | _ => intro h; simp [plainAllocFlatInNc] at h

theorem plainAllocInNc_isPlainAllocTerm {width d : Nat} {inNc : Nat → Bool} {t : Tm}
    (h : plainAllocInNc width inNc d t = true) : ProgramTyping.isPlainAllocTerm t = true := by
  cases t with
  | letE a b =>
    simp only [plainAllocInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨plainAllocFlatInNc_isPlainAllocTerm h.1, plainAllocFlatInNc_isPlainAllocTerm h.2⟩
  | _ => exact plainAllocFlatInNc_isPlainAllocTerm (width := width) (inNc := inNc) (d := d) h

/-- Structurally recursive closed-term invariant for non-`letE` plain allocations/reads/writes. -/
private def PlainClosedFlat (Cl : Nat → Prop) : Tm → Prop
  | .readAt _ a => isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .makeAt .absent _ args => ∀ a ∈ args, isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .arrLit args => ∀ a ∈ args, isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .setElem a b c => PlainClosedFlat Cl a ∧ PlainClosedFlat Cl b ∧ PlainClosedFlat Cl c
  | .writeAt _ a b => isVal a = true ∧ PlainClosedFlat Cl b
  | t => isVal t = true ∧ ModuleOwnership.DirectIn Cl t

/-- Closed-term invariant for plain allocations/reads/writes (with top-level `letE`) over `Cl`. -/
private def PlainClosed (Cl : Nat → Prop) : Tm → Prop
  | .letE a b => PlainClosedFlat Cl a ∧
      ∀ Cl', (∀ l, Cl l → Cl' l) → ∀ v, isVal v = true → ModuleOwnership.DirectIn Cl' v →
        PlainClosedFlat Cl' (subst 0 v b)
  | t => PlainClosedFlat Cl t

private theorem PlainClosedFlat.mono {Cl₁ Cl₂ : Nat → Prop} (hsub : ∀ l, Cl₁ l → Cl₂ l) :
    ∀ {t : Tm}, PlainClosedFlat Cl₁ t → PlainClosedFlat Cl₂ t := by
  intro t
  induction t using Tm.induct with
  | read _ _ _ => rintro ⟨hv, hd⟩; exact ⟨hv, hd.mono hsub⟩
  | alloc _ _ _ => intro h a ha; exact ⟨(h a ha).1, (h a ha).2.mono hsub⟩
  | arrLit _ _ => intro h a ha; exact ⟨(h a ha).1, (h a ha).2.mono hsub⟩
  | setElem _ _ _ iha ihb ihc => rintro ⟨ha, hb, hc⟩; exact ⟨iha ha, ihb hb, ihc hc⟩
  | write _ _ _ _ ihb => rintro ⟨ha, hb⟩; exact ⟨ha, ihb hb⟩
  | _ => rintro ⟨hv, hd⟩; exact ⟨hv, hd.mono hsub⟩

private theorem plainClosedFlat_of_isVal {Cl : Nat → Prop} {v : Tm}
    (hv : isVal v = true) (hp : PlainClosedFlat Cl v) : ModuleOwnership.DirectIn Cl v := by
  cases v <;> simp [isVal] at hv
  all_goals exact hp.2

private theorem plainClosed_of_isVal {Cl : Nat → Prop} {v : Tm}
    (hv : isVal v = true) (hp : PlainClosed Cl v) : ModuleOwnership.DirectIn Cl v := by
  cases v <;> simp [isVal] at hv
  all_goals exact hp.2

private theorem plainVal_eval_directIn {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {σ : Env} {d : Nat} {t : Tm}
    (hp : plainValInNc width inNc d t = true)
    (hlo : ∀ i, i < d → isVal (σ i) = true ∧ ModuleOwnership.DirectIn Cl (σ i))
    (hhi : ∀ i, i < width → inNc i = true → isVal (σ (i + d)) = true ∧ ModuleOwnership.DirectIn Cl (σ (i + d))) :
    isVal (instantiate 0 σ t) = true ∧ ModuleOwnership.DirectIn Cl (instantiate 0 σ t) := by
  cases t with
  | var i =>
    simp only [plainValInNc] at hp
    simp only [instantiate, Nat.sub_zero]
    split at hp
    · rename_i hlt; exact hlo i hlt
    · rename_i hge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have heq : i - d + d = i := by omega
      have h := hhi (i - d) hp.1 hp.2
      rwa [heq] at h
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    refine ⟨rfl, ModuleOwnership.DirectIn.of_inert ?_⟩
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  | _ => simp [plainValInNc] at hp

private theorem isVal_of_plainVal_scope {width : Nat} {σ : Env} {t : Tm}
    (hval : ∀ i, i < width → isVal (σ i) = true)
    (hp : ProgramTyping.isPlainValTerm t = true) (hsc : checkScope width t = true) :
    isVal (instantiate 0 σ t) = true := by
  cases t with
  | var i =>
    simp only [checkScope, decide_eq_true_eq] at hsc
    simpa [instantiate] using hval i hsc
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
  | _ => simp [ProgramTyping.isPlainValTerm] at hp

private theorem plainClosedFlat_of_flat {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {σ : Env} {d : Nat} {t : Tm}
    (hp : plainAllocFlatInNc width inNc d t = true)
    (hval : ∀ i, i < width + d → isVal (σ i) = true)
    (hlo : ∀ i, i < d → isVal (σ i) = true ∧ ModuleOwnership.DirectIn Cl (σ i))
    (hhi : ∀ i, i < width → inNc i = true → isVal (σ (i + d)) = true ∧ ModuleOwnership.DirectIn Cl (σ (i + d))) :
    PlainClosedFlat Cl (instantiate 0 σ t) := by
  induction t using Tm.induct with
  | var i =>
    have h := plainVal_eval_directIn (t := .var i) hp hlo hhi
    cases hv : σ i <;> simp only [instantiate, Nat.sub_zero, hv] at h ⊢
    all_goals first | exact h | simp [isVal] at h
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    exact plainVal_eval_directIn hp hlo hhi
  | read f a _ =>
    simp only [plainAllocFlatInNc] at hp
    simpa only [instantiate, PlainClosedFlat] using plainVal_eval_directIn hp hlo hhi
  | alloc ns args _ =>
    simp only [plainAllocFlatInNc, List.all_eq_true] at hp
    simp only [instantiate, instantiateArgs_eq_map, PlainClosedFlat, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact plainVal_eval_directIn (hp a ha) hlo hhi
  | arrLit args _ =>
    simp only [plainAllocFlatInNc, List.all_eq_true] at hp
    simp only [instantiate, instantiateArgs_eq_map, PlainClosedFlat, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact plainVal_eval_directIn (hp a ha) hlo hhi
  | setElem a b c iha _ _ =>
    simp only [plainAllocFlatInNc, Bool.and_eq_true] at hp
    have hb := plainVal_eval_directIn hp.1.2 hlo hhi
    have hc := plainVal_eval_directIn hp.2 hlo hhi
    refine ⟨iha hp.1.1, ?_, ?_⟩
    · cases hbe : instantiate 0 σ b <;> simp only [hbe] at hb ⊢
      all_goals first | exact hb | simp [isVal] at hb
    · cases hce : instantiate 0 σ c <;> simp only [hce] at hc ⊢
      all_goals first | exact hc | simp [isVal] at hc
  | write f a b _ ihb =>
    simp only [plainAllocFlatInNc, Bool.and_eq_true] at hp
    exact ⟨isVal_of_plainVal_scope hval hp.1.1 hp.1.2, ihb hp.2⟩
  | _ => simp [plainAllocFlatInNc] at hp

private theorem plainClosed_of_plainAllocInNc {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {ρ : Env} {t : Tm}
    (hp : plainAllocInNc width inNc 0 t = true)
    (hsc : ∀ i, Scoped 0 (ρ i))
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hnc : ∀ i, i < width → inNc i = true → ModuleOwnership.DirectIn Cl (ρ i)) :
    PlainClosed Cl (instantiate 0 ρ t) := by
  cases t with
  | letE a b =>
    simp only [plainAllocInNc, Bool.and_eq_true] at hp
    simp only [instantiate, PlainClosed]
    refine ⟨plainClosedFlat_of_flat (d := 0) hp.1 (by simpa using hval) (fun _ hi => by omega)
        (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩), ?_⟩
    intro Cl' hsub v hv hdv
    rw [instantiate_beta ρ hsc v b 0]
    refine plainClosedFlat_of_flat (d := 1) hp.2 ?_ ?_ ?_
    · intro i hi
      cases i with
      | zero => simpa [push] using hv
      | succ j => simpa [push] using hval j (by omega)
    · intro i hi
      cases i with
      | zero => exact ⟨hv, hdv⟩
      | succ j => omega
    · intro i hi hni
      simpa [push] using ⟨hval i hi, (hnc i hi hni).mono hsub⟩
  | _ =>
    have hf : PlainClosedFlat Cl (instantiate 0 ρ _) :=
      plainClosedFlat_of_flat (d := 0) hp (by simpa using hval) (fun _ hi => by omega)
        (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩)
    cases h : instantiate 0 ρ _ <;> simp only [h] at hf ⊢
    all_goals first | exact hf | (simp [PlainClosedFlat, isVal] at hf)

/-- Extended closed-public location predicate: original `Cl` plus every fresh
location in `[m_base, len)`. -/
private def ExtCl (Cl : Nat → Prop) (m_base len : Nat) : Nat → Prop :=
  fun l => Cl l ∨ (m_base ≤ l ∧ l < len)

private theorem ExtCl.mono {Cl : Nat → Prop} {m_base len₁ len₂ : Nat} (hle : len₁ ≤ len₂) :
    ∀ l, ExtCl Cl m_base len₁ l → ExtCl Cl m_base len₂ l := fun _ h =>
  h.elim .inl (fun ⟨h1, h2⟩ => .inr ⟨h1, Nat.lt_of_lt_of_le h2 hle⟩)

private theorem mem_slots_range {base : Nat} {ns : List PropKey} {k : PropKey} {l : Nat}
    (h : (k, l) ∈ slots base ns) : base ≤ l ∧ l < base + ns.length := by
  induction ns generalizing base with
  | nil => cases h
  | cons f fs ih =>
    simp only [slots, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | htl
    · simp
    · obtain ⟨h1, h2⟩ := ih htl
      simp only [List.length_cons]; omega

private theorem mem_elemSlots_range {base n l : Nat}
    (h : some l ∈ elemSlots base n) : base ≤ l ∧ l < base + n := by
  simp only [elemSlots, List.mem_map, List.mem_range, Option.some.injEq] at h
  obtain ⟨i, hi, rfl⟩ := h
  omega

private theorem mem_placeAt_cases {ls : List (Option Nat)} {k loc l : Nat}
    (h : some l ∈ placeAt ls k loc) : some l ∈ ls ∨ l = loc := by
  unfold placeAt at h
  rcases List.mem_or_eq_of_mem_set h with h1 | h2
  · rcases List.mem_append.mp h1 with hls | hrep
    · exact .inl hls
    · simp [List.mem_replicate] at hrep
  · cases h2; exact .inr rfl

private theorem closedPublic_append_directIn {n : Nat} {W : WorldT n} {h vs : Heap}
    {Cl : Nat → Prop} {m_base : Nat}
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < (h ++ vs).length → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hvs : ∀ v ∈ vs, ModuleOwnership.DirectIn (ExtCl Cl m_base (h ++ vs).length) v) :
    ModuleOwnership.ClosedPublic W (h ++ vs) (ExtCl Cl m_base (h ++ vs).length) := by
  have hle : h.length ≤ (h ++ vs).length := by simp
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl v hv => ?_⟩
  · rcases hl with h1 | ⟨h1, h2⟩
    · exact hcl.1 l (.inl h1)
    · exact hplain l h1 h2
  · rcases hl with h1 | ⟨_, h2⟩
    · exact Nat.lt_of_lt_of_le (hcl.2.1 l (.inl h1)) hle
    · exact h2
  · by_cases hlt : l < h.length
    · rw [List.getElem?_append_left hlt] at hv
      have hl' : ExtCl Cl m_base h.length l := by
        rcases hl with h1 | ⟨h1, _⟩
        · exact .inl h1
        · exact .inr ⟨h1, hlt⟩
      exact (hcl.2.2 l hl' v hv).mono (ExtCl.mono hle)
    · rw [List.getElem?_append_right (Nat.not_lt.mp hlt)] at hv
      exact hvs v (List.mem_of_getElem? hv)

private theorem PlainClosedFlat.toPlainClosed {Cl : Nat → Prop} {t : Tm}
    (hp : PlainClosedFlat Cl t) : PlainClosed Cl t := by
  cases t with
  | letE _ _ => simp [PlainClosedFlat, isVal] at hp
  | _ => exact hp

private theorem step_plainClosedFlat {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base h_end : Nat}
    {h h' : Heap} {t t' : Tm}
    (hst : Step h t h' t')
    (hm : m_base ≤ h.length)
    (hend : h'.length ≤ h_end)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < h_end → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hp : PlainClosedFlat (ExtCl Cl m_base h.length) t) :
    h.length ≤ h'.length ∧
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
    (PlainClosedFlat (ExtCl Cl m_base h'.length) t' ∨ ∃ e, Raises t' e) := by
  induction hst with
  | @makeArg c _ _ _ _ _ _ _ ha _ st _ =>
    cases c with
    | absent => exact absurd st (value_no_step (hp _ (List.mem_of_getElem? ha)).1)
    | _ => simp [PlainClosedFlat, isVal] at hp
  | @makeFields c ns vs h hvs hlen =>
    cases c with
    | absent =>
      have hlen_app : (h ++ vs ++ [Tm.nul]).length = h.length + vs.length + 1 := by simp; omega
      have hle : h.length ≤ (h ++ vs ++ [Tm.nul]).length := by omega
      have hcl' : ModuleOwnership.ClosedPublic W (h ++ (vs ++ [Tm.nul])) (ExtCl Cl m_base (h ++ (vs ++ [Tm.nul])).length) :=
        closedPublic_append_directIn hcl
          (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 (by simp only [List.length_append, List.length_singleton] at hend ⊢; omega)))
          (fun v hv => by
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact (hp v hv1).2.mono (ExtCl.mono (by simp only [List.length_append]; omega))
            · simp only [List.mem_singleton] at hv2; subst hv2; exact ModuleOwnership.DirectIn.of_nul)
      rw [← List.append_assoc] at hcl'
      refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
      refine ⟨fun k l hkl => ?_, fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
        fun _ _ hse => by simp [spineEntries] at hse⟩
      obtain ⟨h1, h2⟩ := mem_slots_range hkl
      exact .inr ⟨Nat.le_trans hm h1, by omega⟩
    | _ => simp [PlainClosedFlat, isVal] at hp
  | readC st _ => exact absurd st (value_no_step hp.1)
  | readField hlk hget =>
    exact ⟨Nat.le_refl _, hcl, .inl (by
      have hval := hhv _ _ hget
      have hd := hcl.2.2 _ (hp.2.1 _ _ (lookup_mem_pair hlk)) _ hget
      cases ‹Tm› <;> first | exact ⟨hval, hd⟩ | simp [isVal] at hval)⟩
  | readProto _ hlk hget =>
    exact ⟨Nat.le_refl _, hcl, .inl ⟨hhv _ _ hget, hcl.2.2 _ (hp.2.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget⟩⟩
  | readMissing _ _ =>
    exact ⟨Nat.le_refl _, hcl, .inl ⟨rfl, ModuleOwnership.DirectIn.of_undef⟩⟩
  | writeC1 st _ => exact absurd st (value_no_step hp.1)
  | writeC2 hva _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2
    refine ⟨hle, hcl', hnext.elim (fun hb' => .inl ⟨hp.1, hb'⟩) (fun ⟨e, hr⟩ => .inr ⟨e, .writeC2 hva hr⟩)⟩
  | @writeField _ _ _ _ l h v hv _ _ =>
    have hcl' : ModuleOwnership.ClosedPublic W (h.set l v) (ExtCl Cl m_base (h.set l v).length) := by
      rw [List.length_set]
      exact hcl.of_set (plainClosedFlat_of_isVal hv hp.2)
    exact ⟨by simp, hcl', .inl ⟨rfl, ModuleOwnership.DirectIn.of_nul⟩⟩
  | arrArg ha _ st _ => exact absurd st (value_no_step (hp _ (List.mem_of_getElem? ha)).1)
  | @arrSpread inits pre post ls vs h hpre _ _ =>
    have hsp : Tm.spread (.arr ls) ∈ inits := by rw [hpre]; simp
    have h := (hp _ hsp).1; simp [isVal] at h
  | @arrAlloc vs h hvs _ =>
    have hle : h.length ≤ (h ++ vs).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun v hv => (hp v hv).2.mono (ExtCl.mono hle))
    refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
    refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
      fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
      fun ls l hse hmem => ?_⟩
    simp only [spineEntries, Option.some.injEq] at hse; subst hse
    obtain ⟨h1, h2⟩ := mem_elemSlots_range hmem
    exact .inr ⟨Nat.le_trans hm h1, by simp; omega⟩
  | @arrAllocThrow _ h _ _ =>
    have hle : h.length ≤ (h ++ [Tm.nul]).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact ModuleOwnership.DirectIn.of_nul)
    exact ⟨hle, hcl', .inr ⟨_, Raises.throwV rfl rfl⟩⟩
  | setC1 _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.1
    refine ⟨hle, hcl', hnext.elim
      (fun ha' => .inl ⟨ha', hp.2.1.mono (ExtCl.mono hle), hp.2.2.mono (ExtCl.mono hle)⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC1 hr⟩)⟩
  | setC2 hva _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2.1
    refine ⟨hle, hcl', hnext.elim
      (fun hb' => .inl ⟨hp.1.mono (ExtCl.mono hle), hb', hp.2.2.mono (ExtCl.mono hle)⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC2 hva hr⟩)⟩
  | setC3 hva hvb _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2.2
    refine ⟨hle, hcl', hnext.elim
      (fun hc' => .inl ⟨hp.1.mono (ExtCl.mono hle), hp.2.1.mono (ExtCl.mono hle), hc'⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC3 hva hvb hr⟩)⟩
  | @setPresent _ _ l h v hv _ _ =>
    have hcl' : ModuleOwnership.ClosedPublic W (h.set l v) (ExtCl Cl m_base (h.set l v).length) := by
      rw [List.length_set]
      exact hcl.of_set (plainClosedFlat_of_isVal hv hp.2.2)
    refine ⟨by simp, hcl', .inl ⟨rfl, ?_⟩⟩
    rw [List.length_set]
    exact hp.1.2
  | @setGrow ls b k h v hv _ _ =>
    have hle : h.length ≤ (h ++ [v]).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact (plainClosedFlat_of_isVal hv hp.2.2).mono (ExtCl.mono hle))
    refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
    refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
      fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
      fun ls' l hse hmem => ?_⟩
    simp only [spineEntries, Option.some.injEq] at hse; subst hse
    rcases mem_placeAt_cases hmem with h1 | rfl
    · exact ExtCl.mono hle l (hp.1.2.2.2 ls l rfl h1)
    · exact .inr ⟨hm, by simp⟩
  | _ =>
    simp [PlainClosedFlat, isVal] at hp

private theorem step_plainClosed {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base h_end : Nat}
    {h h' : Heap} {t t' : Tm}
    (hst : Step h t h' t')
    (hm : m_base ≤ h.length)
    (hend : h'.length ≤ h_end)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < h_end → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hp : PlainClosed (ExtCl Cl m_base h.length) t) :
    h.length ≤ h'.length ∧
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
    (PlainClosed (ExtCl Cl m_base h'.length) t' ∨ ∃ e, Raises t' e) := by
  cases t with
  | letE a b =>
    obtain ⟨ha, hb⟩ := hp
    cases hst with
    | letC st =>
      obtain ⟨hle, hcl', hnext⟩ := step_plainClosedFlat st hm hend hhv hcl hplain ha
      refine ⟨hle, hcl', hnext.elim
        (fun ha' => .inl ⟨ha', fun Cl' hsub => hb Cl' (fun l hl => hsub l (ExtCl.mono hle l hl))⟩)
        (fun ⟨e, hr⟩ => .inr ⟨e, .letC hr⟩)⟩
    | letV hv =>
      exact ⟨Nat.le_refl _, hcl, .inl (hb _ (fun _ h => h) _ hv (plainClosedFlat_of_isVal hv ha)).toPlainClosed⟩
  | _ =>
    obtain ⟨hle, hcl', hnext⟩ := step_plainClosedFlat hst hm hend hhv hcl hplain hp
    exact ⟨hle, hcl', hnext.elim (fun h' => .inl h'.toPlainClosed) .inr⟩

private theorem steps_plainClosed {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base : Nat} :
    ∀ {k : Nat} {h h' : Heap} {t v : Tm},
      Steps k h t h' v → isVal v = true →
      m_base ≤ h.length → HeapVals h →
      ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length) →
      (∀ l, m_base ≤ l → l < h'.length → ∃ r, roleAt W l = some r ∧ r.owner = none) →
      PlainClosed (ExtCl Cl m_base h.length) t →
      ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
      ModuleOwnership.DirectIn (ExtCl Cl m_base h'.length) v := by
  intro k
  induction k with
  | zero =>
    intro h h' t v hst hv _ _ hcl _ hp
    cases hst
    exact ⟨hcl, plainClosed_of_isVal hv hp⟩
  | succ k ih =>
    intro h h' t v hst hv hm hhv hcl hplain hp
    cases hst with
    | next st rest =>
      have hle_end : _ ≤ h'.length := steps_len_le rest
      have hhv1 : HeapVals _ := step_heapVals st hhv
      obtain ⟨hle, hcl1, hnext⟩ := step_plainClosed st hm hle_end hhv hcl hplain hp
      rcases hnext with hp1 | ⟨e, hr⟩
      · exact ih rest hv (Nat.le_trans hm hle) hhv1 hcl1 hplain hp1
      · cases rest with
        | refl => exact absurd hv (by simp [raises_not_val hr])
        | next st2 _ => exact absurd st2 (raises_no_step hr)

/-- Soundness of `specKeepsClosedPublic`: every `Cl` location either keeps its
prior value or holds an `Inert allC` value after a call meeting
`sp.Holds (WorldPreds.ofWorld s.W)`. -/
private theorem specKeepsClosedPublic_closed {G : NormalGraph ι} {Γ : List (Ty ι)}
    {s s' : TolerantFrames.IndexedHeap} {ρ : Env}
    {Cl : Nat → Prop} {mc : List Nat} {sp : CallEffects.EffectSpec}
    (hcl : ModuleOwnership.ClosedPublic s.W s.h Cl)
    (hmc : ∀ x ∈ mc, ∀ k loc, (k, loc) ∈ fieldsOf (ρ x) → isConfined s.W loc = true)
    (he' : EnvOk G Γ ρ s'.n s'.W)
    (hkcp : specKeepsClosedPublic G Γ mc sp = true)
    (hsp : sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h) :
    ∀ l, Cl l → ∀ u', s'.h[l]? = some u' → s.h[l]? = some u' ∨ Inert allC u' := by
  simp only [specKeepsClosedPublic, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hkcp
  obtain ⟨hdflt, hall⟩ := hkcp
  intro l hl u' hu'
  have hlt := hcl.2.1 l hl
  obtain ⟨u, hu⟩ : ∃ u, s.h[l]? = some u := ⟨s.h[l], List.getElem?_eq_getElem hlt⟩
  have hnc : (CallEffects.WorldPreds.ofWorld s.W).modLoc l = false := by
    obtain ⟨r, hr, ho⟩ := hcl.1 l hl
    simp [CallEffects.WorldPreds.ofWorld, isConfined, hr, ho]
  have hnc' : isConfined s.W l = false := hnc
  by_cases hhas_inert : ∃ x k, fieldInertAt G Γ x k = true ∧ (fieldsOf (ρ x)).lookup k = some l
  · obtain ⟨x, k, hfi, hlk⟩ := hhas_inert
    exact .inr (fieldInertAt_sound hfi he' hlk hu')
  · have hcov_keep : ∀ c ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l, c = .keep := by
      intro c hc
      simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc
      rcases hall (R, c') hmem with (hk | rfl) | hmcR
      · exact hk
      · simp only [CallEffects.EffectRegion.mem, hnc] at hrm; cases hrm
      · cases R with
        | base r =>
          cases r with
          | field x k =>
            simp only [Bool.or_eq_true] at hmcR
            simp only [CallEffects.EffectRegion.mem, Region.mem, beq_iff_eq] at hrm
            rcases hmcR with hmx | hfi
            · have hx : x ∈ mc := List.contains_iff_mem.mp hmx
              have hmem_kl : (k, l) ∈ fieldsOf (ρ x) := by
                obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hrm
                rw [hEq]; simp
              have hcf := hmc x hx k l hmem_kl
              rw [hnc'] at hcf; cases hcf
            · exact absurd ⟨x, k, hfi, hrm⟩ hhas_inert
          | path x p k =>
            cases p with
            | nil =>
              simp only [Bool.or_eq_true] at hmcR
              simp only [CallEffects.EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hrm
              rcases hmcR with hmx | hfi
              · have hx : x ∈ mc := List.contains_iff_mem.mp hmx
                have hmem_kl : (k, l) ∈ fieldsOf (ρ x) := by
                  obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hrm
                  rw [hEq]; simp
                have hcf := hmc x hx k l hmem_kl
                rw [hnc'] at hcf; cases hcf
              · exact absurd ⟨x, k, hfi, hrm⟩ hhas_inert
            | cons _ _ => simp at hmcR
          | fields x =>
            have hx : x ∈ mc := List.contains_iff_mem.mp hmcR
            simp only [CallEffects.EffectRegion.mem, Region.mem, fieldLocs, List.contains_iff_mem,
              List.mem_map, List.mem_filter] at hrm
            obtain ⟨⟨k, loc⟩, ⟨hkl, _⟩, rfl⟩ := hrm
            have hcf := hmc x hx k loc hkl
            rw [hnc'] at hcf; cases hcf
          | _ => simp at hmcR
        | _ => simp at hmcR
    have hbnd : sp.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l = .keep := by
      unfold CallEffects.EffectSpec.bnd
      cases hcs : sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l with
      | nil => exact hdflt
      | cons c cs =>
        have hmax : CallEffects.maxChanges (c :: cs) ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l := by
          rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
        exact hcov_keep _ hmax
    obtain ⟨u'', hu'', hch⟩ := hsp.2 l u hu
    rw [hbnd] at hch
    simp only [Change.Holds] at hch
    rw [hu', Option.some.injEq] at hu''; subst hu''
    exact .inl (hch ▸ hu)

theorem callOperandsInNc_directIn {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {ρ : Env} {e : Tm}
    (hcall : (match e with | .invoke .. | .construct .. => true | _ => false) = true)
    (hop : callOperandsInNc width inNc e = true)
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hnc : ∀ i, i < width → inNc i = true → ModuleOwnership.DirectIn Cl (ρ i)) :
    ModuleOwnership.DirectIn Cl (ExpressionEffects.receiverOf (instantiate 0 ρ e)) ∧
    ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ e), ModuleOwnership.DirectIn Cl a := by
  simp only [callOperandsInNc, Bool.and_eq_true, List.all_eq_true] at hop
  have heval : ∀ t, plainValInNc width inNc 0 t = true → ModuleOwnership.DirectIn Cl (instantiate 0 ρ t) := fun t ht =>
    (plainVal_eval_directIn (d := 0) ht (fun _ hi => by omega) (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩)).2
  cases e with
  | invoke f r args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf,
      List.mem_map] at hop ⊢
    exact ⟨heval r hop.1, fun _ ⟨a, ha, hEq⟩ => hEq ▸ heval a (hop.2 a ha)⟩
  | construct f args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf,
      List.mem_map] at hop ⊢
    exact ⟨ModuleOwnership.DirectIn.of_undef, fun _ ⟨a, ha, hEq⟩ => hEq ▸ heval a (hop.2 a ha)⟩
  | _ => simp at hcall

theorem checkNode_sound_modConfined {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcAt : ModConfinedAt conf l ρ s.W)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModConfinedAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmc' : ModConfinedAt conf l ρ s'.W := modConfinedAt_transfer hadm hmcAt
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect).modConfined,
      ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → isConfined s'.W loc = true := by
    intro x hx fk loc hkl
    simp only [nodePostN, modConfinedPostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            rw [hveq] at hkl
            exact hmc' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) fk loc hkl
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmc' y hy fk loc hkl
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmc' y hy fk loc hkl
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmc' y hy fk loc hkl
  intro t pushed hmem
  exact modConfinedAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modConfined_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModConfinedAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modConfinedAt_empty hchk.1.2.1.2.1

theorem checkNode_sound_modCells {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcAt : ModCellsAt conf l ρ s.W)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModCellsAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmc' : ModCellsAt conf l ρ s'.W := modCellsAt_transfer hadm hmcAt
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect).modCells,
      ∀ {k' : Nat} (hk' : k' ≤ s'.n) (W' : WorldT k') (h' : Heap),
        WExt (trunc k' hk' s'.W) W' → HeapOk k' W' h' →
        ∃ loc, (fieldsOf (push v ρ x)).lookup (PropKey.str "value") = some loc ∧
          ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u := by
    intro x hx k' hk' W' h' hw' hok'
    simp only [nodePostN, modCellsPostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            simp only [push, hveq]
            exact hmc' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) hk' W' h' hw' hok'
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmc' y hy hk' W' h' hw' hok'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmc' y hy hk' W' h' hw' hok'
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmc' y hy hk' W' h' hw' hok'
  intro t pushed hmem
  exact modCellsAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modCells_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModCellsAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modCellsAt_empty hchk.1.2.1.2.2.1

theorem checkNode_sound_modClosure {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModClosureAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmcl' : ModClosureAt conf l ρ s'.W s'.h := modClosureAt_transfer_le hadm (steps_len_le hsteps) hmcl
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect conf.flatPriv).modClosure,
      ∀ {k' : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
        s'.h.length ≤ h1.length →
        (∀ a ∈ args, isVal a = true) →
        Steps k' h1 (.invoke (push v ρ x) .undef args) h2 u →
        isVal u = true →
        ∀ loc, loc < h1.length → isConfined s'.W loc = false → h2[loc]? = h1[loc]? := by
    intro x hx k' h1 h2 u args h1le hargs hst hv loc hlt hnc
    simp only [nodePostN, modClosurePostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt_i : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt_i⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            simp only [push, hveq] at hst
            exact hmcl' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) h1le hargs hst hv loc hlt hnc
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmcl' y hy h1le hargs hst hv loc hlt hnc
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmcl' y hy h1le hargs hst hv loc hlt hnc
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmcl' y hy h1le hargs hst hv loc hlt hnc
  intro t pushed hmem
  exact modClosureAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modClosure_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModClosureAt conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modClosureAt_empty hchk.1.2.1.2.2.2

private theorem steps_throw_not_val :
    ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact steps_throw_not_val hrest hv

/-- Evaluating a field write whose written value is `DirectIn Cl` preserves
`ClosedPublic W h Cl` and returns `.nul`, regardless of whether the target
object is in `Cl`. -/
private theorem steps_writePublicVal_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {f : PropKey} {lhs rhs u : Val}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hdv : ModuleOwnership.DirectIn Cl rhs)
    (hst : Steps k h (.writeAt f lhs rhs) h' u) :
    ModuleOwnership.ClosedPublic W h' Cl ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | writeField =>
      cases hr with
      | refl => exact ⟨ModuleOwnership.ClosedPublic.of_set hcl hdv, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-- Evaluating a write into a module-confined object's own field preserves any
`ClosedPublic` set (which is disjoint from `isConfined W`) and returns `.nul`. -/
private theorem steps_writeModConfined_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {f : PropKey} {lhs rhs u : Val}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hmc : ∀ key loc, (key, loc) ∈ fieldsOf lhs → isConfined W loc = true)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hst : Steps k h (.writeAt f lhs rhs) h' u) :
    (∀ m, Cl m → h'[m]? = h[m]?) ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | @writeField _ _ _ _ loc _ _ _ hlk =>
      cases hr with
      | refl =>
        refine ⟨fun m hm => ?_, rfl⟩
        have hcf : isConfined W loc = true := hmc f loc (lookup_mem_pair hlk)
        have hne : m ≠ loc := by
          intro hEq; subst hEq
          obtain ⟨r, hr', ho⟩ := hcl.1 m hm
          simp [isConfined, hr', ho] at hcf
        exact List.getElem?_set_ne (Ne.symm hne)
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-- Evaluating an in-bounds array element write `a.[] := a.[][i ↦ v]` where
`v` is `DirectIn Cl` preserves `ClosedPublic` (extending `Cl` by any newly
allocated plain cell) and returns `.nul`, regardless of whether `a` is in `Cl`. -/
private theorem steps_boundedWrite_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {va vi vv u : Val}
    (ha : isVal va = true) (hi : isVal vi = true) (hv : isVal vv = true) (hu : isVal u = true)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hdv : ModuleOwnership.DirectIn Cl vv)
    (hplain : ∀ m, h.length ≤ m → m < h'.length → ∃ r, roleAt W m = some r ∧ r.owner = none)
    (hst : Steps k h (.writeAt arraySpineKey va (.setElem (.readAt arraySpineKey va) vi vv)) h' u) :
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl h.length h'.length) ∧ u = .nul := by
  have hcl_ext : ModuleOwnership.ClosedPublic W h (ExtCl Cl h.length h.length) := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm x hx => ?_⟩
    · rcases hm with h1 | ⟨h1, h2⟩
      · exact hcl.1 m h1
      · omega
    · rcases hm with h1 | ⟨_, h2⟩
      · exact hcl.2.1 m h1
      · exact h2
    · rcases hm with h1 | ⟨h1, h2⟩
      · exact (hcl.2.2 m h1 x hx).mono fun _ => Or.inl
      · omega
  have hnoOwnFalse : ∀ {m : Nat} {h0 : Heap} {fs : List (PropKey × Nat)} {desc : CallCode} {id : Nat} {e : Tm},
      fs.lookup arraySpineKey = none →
      Steps m h0 (.writeAt arraySpineKey (.objAt fs desc id) e) h' u → False := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ hst; cases hst; simp [isVal] at hu
    | succ m ih =>
      intro h0 fs desc id e hno hst
      cases hst with
      | next s r =>
        cases s with
        | writeC1 st => exact absurd st (value_no_step rfl)
        | writeC2 _ _ => exact ih hno r
        | writeField _ hlk _ => rw [hlk] at hno; cases hno
  cases hst with
  | refl => simp [isVal] at hu
  | next s1 r1 =>
    cases s1 with
    | writeC1 st => exact absurd st (value_no_step ha)
    | writeField hv' _ _ => simp [isVal] at hv'
    | writeC2 _ s1b =>
      cases s1b with
      | setC1 s1c =>
        cases s1c with
        | readC st => exact absurd st (value_no_step ha)
        | readProto hnoOwn _ _ => exact False.elim (hnoOwnFalse hnoOwn r1)
        | readMissing hnoOwn _ => exact False.elim (hnoOwnFalse hnoOwn r1)
        | @readField _ _ _ _ spLoc _ _ hlk hget =>
          cases r1 with
          | refl => simp [isVal] at hu
          | next s2 r2 =>
            cases s2 with
            | writeC1 st => exact absurd st (value_no_step ha)
            | writeField hv' _ _ => simp [isVal] at hv'
            | writeC2 _ s2b =>
              cases s2b with
              | setC1 st => exact absurd st (value_no_step (hhv _ _ hget))
              | setC2 _ st => exact absurd st (value_no_step hi)
              | setC3 _ _ st => exact absurd st (value_no_step hv)
              | @setPresent ls b loc _ _ _ _ _ =>
                cases r2 with
                | refl => simp [isVal] at hu
                | next s3 r3 =>
                  cases s3 with
                  | writeC1 st => exact absurd st (value_no_step ha)
                  | writeC2 _ st => exact absurd st (value_no_step (by rfl : isVal (.arr ls) = true))
                  | @writeField _ _ _ _ spLoc' _ _ _ hlk' =>
                    cases r3 with
                    | refl =>
                      rw [hlk] at hlk'; cases hlk'
                      have hlen : ((h.set loc vv).set spLoc (.arr ls)).length = h.length := by simp
                      rw [hlen]
                      have hcl1 : ModuleOwnership.ClosedPublic W (h.set loc vv) (ExtCl Cl h.length h.length) :=
                        hcl_ext.of_set (hdv.mono fun _ => Or.inl)
                      refine ⟨⟨hcl1.1, fun m hm => by simpa [List.length_set] using hcl1.2.1 m hm, fun m hm x hx => ?_⟩, rfl⟩
                      by_cases hms : m = spLoc
                      · subst hms
                        rw [List.getElem?_set_self (hcl1.2.1 m hm)] at hx
                        cases hx
                        exact hcl_ext.2.2 m hm (.arr ls) hget
                      · rw [List.getElem?_set_ne (Ne.symm hms)] at hx
                        exact hcl1.2.2 m hm x hx
                    | next st _ => exact absurd st (value_no_step (by rfl : isVal .nul = true))
              | @setGrow ls b idx _ _ _ _ _ =>
                cases r2 with
                | refl => simp [isVal] at hu
                | next s3 r3 =>
                  cases s3 with
                  | writeC1 st => exact absurd st (value_no_step ha)
                  | writeC2 _ st => exact absurd st (value_no_step (by rfl : isVal (.arr _) = true))
                  | @writeField _ _ _ _ spLoc' _ _ _ hlk' =>
                    cases r3 with
                    | refl =>
                      rw [hlk] at hlk'; cases hlk'
                      have hlen : ((h ++ [vv]).set spLoc (.arr (placeAt ls idx h.length))).length = (h ++ [vv]).length := by simp
                      rw [hlen]
                      have hcl1 : ModuleOwnership.ClosedPublic W (h ++ [vv]) (ExtCl Cl h.length (h ++ [vv]).length) :=
                        closedPublic_append_directIn hcl_ext (fun l h1 h2 => hplain l h1 (by rw [hlen]; exact h2))
                          (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hdv.mono fun _ => Or.inl)
                      have hsp_lt : spLoc < h.length := (List.getElem?_eq_some_iff.mp hget).1
                      refine ⟨⟨hcl1.1, fun m hm => by simpa [List.length_set] using hcl1.2.1 m hm, fun m hm x hx => ?_⟩, rfl⟩
                      by_cases hms : m = spLoc
                      · subst hms
                        rw [List.getElem?_set_self (hcl1.2.1 m hm)] at hx
                        cases hx
                        have hsp_cl : Cl m := by
                          rcases hm with h1 | ⟨h1, _⟩
                          · exact h1
                          · omega
                        have hdir_ls : ModuleOwnership.DirectIn Cl (.arr ls) := hcl.2.2 m hsp_cl (.arr ls) hget
                        refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
                          fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
                          fun ls' l hse hmem => ?_⟩
                        simp only [spineEntries, Option.some.injEq] at hse; subst hse
                        rcases mem_placeAt_cases hmem with h1 | rfl
                        · exact Or.inl (hdir_ls.2.2 ls l rfl h1)
                        · exact Or.inr ⟨Nat.le_refl _, by simp⟩
                      · rw [List.getElem?_set_ne (Ne.symm hms)] at hx
                        exact hcl1.2.2 m hm x hx
                    | next st _ => exact absurd st (value_no_step (by rfl : isVal .nul = true))
      | setC2 h1 _ => simp [isVal] at h1
      | setC3 h1 _ _ => simp [isVal] at h1

/-- **Single-node soundness of `noConfined` propagation** on normal exits and
(when `conf.preservesPublicParams.isSome`) return exits. -/
theorem checkNode_sound_noConfined {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hncAt : NoConfinedAt Cl₀ conf l ρ s.W s.h)
    (hmcAt : ModConfinedAt conf l ρ s.W)
    (hmcCells : ModCellsAt conf l ρ s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hplain : (noConfinedPlainAlloc G images codes sums c node stepK deriv (conf.at l) effect = true ∨
        noConfinedBoundedWrite G images c node stepK deriv (conf.at l) effect = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hcall : noConfinedCallPreserves G images codes sums c node stepK deriv (conf.at l) = true →
      ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
        ModuleOwnership.PreservesClosedPublic s.W s.h
          (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
          (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression) ++ pad)
          s'.W s'.h v)
    (hcallHeap : noConfinedCallPreservesHeap G images codes sums c node stepK deriv = true →
      ModuleOwnership.PreservesClosedPublicHeap s.W s.h s'.W s'.h)
    (hpubRet : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v)
    (hreseed : conf.preservesPublicParams.isNone = true → ∀ m, ¬ Cl₀ m) :
    (∀ t pushed, (t, pushed) ∈ normalExits node →
      NoConfinedAt Cl₀ conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h) ∧
    (conf.preservesPublicParams.isSome = true → node.continuation = .ret →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
        ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v)) := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, ⟨hthrowOk, hpubCert⟩⟩ := hchk
  by_cases htl : conf.throwOnly.contains l = true
  · simp only [htl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem] at hthrowOk
    rcases hthrowOk.1.2 with hth | ⟨hnret, hexits⟩
    · cases hex : node.expression with
      | throw a =>
        rw [hex] at hsteps
        exact False.elim (steps_throw_not_val hsteps hval)
      | _ => rw [hex] at hth; cases hth
    · refine ⟨fun t pushed hmem => noConfinedAt_throwOnly (hexits (t, pushed) hmem), fun _ hret => ?_⟩
      rw [hret] at hnret; cases hnret
  have htlF : conf.throwOnly.contains l = false := Bool.eq_false_iff.mpr htl
  have hnt : l ∉ conf.throwOnly := fun h => by rw [List.contains_iff_mem.mpr h] at htlF; cases htlF
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hinert_slot : ∀ {Cl : Nat → Prop} {i}, i < c.context.length →
      (pre.noConfined.contains i || inertTy G (c.context.getD i [])) = true →
      (∀ x ∈ pre.noConfined, ModuleOwnership.DirectIn Cl (ρ x)) →
      ModuleOwnership.DirectIn Cl (ρ i) := by
    intro Cl i hi hor hnc
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hor
    rcases hor with hm | hin
    · exact hnc i hm
    · obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
      have hA' : c.context.getD i [] = A := by simp [List.getD_eq_getElem?_getD, hA]
      rw [hA'] at hin
      exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he.2 i A hA))
  have hcl_keep : ∀ {Cl : Nat → Prop},
      ModuleOwnership.ClosedPublic s.W s.h Cl →
      (∀ m, Cl m → s'.h[m]? = s.h[m]?) →
      ModuleOwnership.ClosedPublic s'.W s'.h Cl := by
    intro Cl hcl heq
    refine ⟨fun m hm => ?_, fun m hm => Nat.lt_of_lt_of_le (hcl.2.1 m hm) hadm.length_le,
      fun m hm u hu => hcl.2.2 m hm u (by rwa [← heq m hm])⟩
    obtain ⟨r, hr, ho⟩ := hcl.1 m hm
    have htr : roleAt (trunc s'.n hadm.1 s.W) m = some r := by simp [roleAt_trunc, hr]
    exact ⟨r, WExt_roleAt hadm.2 htr, ho⟩
  have hshift : ∀ {Cl : Nat → Prop},
      (∀ x ∈ pre.noConfined, ModuleOwnership.DirectIn Cl (ρ x)) →
      ∀ x ∈ pre.noConfined.map (· + 1), ModuleOwnership.DirectIn Cl (push v ρ x) := by
    intro Cl hnc x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hnc y hy
  let forceNc := conf.preservesPublicParams.isSome
  have hpostOpt : ∀ ncPost,
      noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect = some ncPost →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧ ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ∀ x ∈ ncPost, ModuleOwnership.DirectIn Cl' (push v ρ x) := by
    intro ncPost hopt
    unfold noConfinedPostNOpt at hopt
    by_cases hskip : (!forceNc && pre.noConfined.isEmpty) = true
    · simp only [hskip, ↓reduceIte] at hopt
      split at hopt
      · rename_i hpr
        simp only [Option.some.injEq] at hopt; subst hopt
        have hnone : conf.preservesPublicParams.isNone = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', forceNc] at hskip
          exact Option.isSome_eq_false_iff.mp hskip.1
        obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
        refine ⟨Cl_ret, fun m hm => False.elim (hreseed hnone m hm), hcl_ret, fun x hx => ?_⟩
        simp only [List.mem_singleton] at hx; subst hx; exact hdv_ret
      · cases hopt
    · simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte] at hopt
      have hactive : forceNc = true ∨ pre.noConfined ≠ [] := by
        by_cases hf : forceNc = true
        · exact .inl hf
        · right
          intro hemp
          apply hskip
          simp [Bool.eq_false_iff.mpr hf, hemp]
      obtain ⟨Cl, hsub₀, hcl, hnc⟩ := hncAt hnt hactive
      by_cases hpa : noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect = true
      · simp only [hpa, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
        have hpn := hplain (.inl hpa)
        have hpa_in : plainAllocInNc c.context.length
            (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) 0 node.expression = true := by
          simp only [noConfinedPlainAlloc, Bool.and_eq_true] at hpa; exact hpa.1.2
        have hpc := plainClosed_of_plainAllocInNc (Cl := ExtCl Cl s.h.length s.h.length) hpa_in he.1 hval_lt
          (fun i hi hni => (hinert_slot hi hni hnc).mono (fun _ h => Or.inl h))
        have hhv_s : HeapVals s.h := fun loc u hu => by
          have hlt : loc < (toList s.W).length := by
            have := (List.getElem?_eq_some_iff.mp hu).1
            have := s.ok.1.1; omega
          obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
          obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
          rw [hu] at hu'; cases hu'
          obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
          have hlt_p : p < s.n := by omega
          exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
        have hcl_ext : ModuleOwnership.ClosedPublic s'.W s.h (ExtCl Cl s.h.length s.h.length) := by
          refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm u hu => ?_⟩
          · rcases hm with h1 | ⟨h1, h2⟩
            · obtain ⟨r, hr, ho⟩ := hcl.1 m h1
              exact ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩
            · omega
          · rcases hm with h1 | ⟨_, h2⟩
            · exact hcl.2.1 m h1
            · exact h2
          · rcases hm with h1 | ⟨h1, h2⟩
            · exact (hcl.2.2 m h1 u hu).mono (fun _ h => Or.inl h)
            · omega
        have hplain_end : ∀ m, s.h.length ≤ m → m < s'.h.length → ∃ r, roleAt s'.W m = some r ∧ r.owner = none := by
          intro m hm1 hm2
          have hlenW : (entries s'.W).length = s'.h.length := by
            have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
          have hltR : m < (roles s'.W).length := by rw [roles_length, hlenW]; exact hm2
          obtain ⟨r, hr⟩ : ∃ r, roleAt s'.W m = some r := ⟨(roles s'.W)[m], List.getElem?_eq_getElem hltR⟩
          exact ⟨r, hr, hpn m hm1 r hr⟩
        obtain ⟨hcl', hdv⟩ := steps_plainClosed hsteps hval (Nat.le_refl _) hhv_s hcl_ext hplain_end hpc
        refine ⟨ExtCl Cl s.h.length s'.h.length, fun m hm => Or.inl (hsub₀ m hm), hcl', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hdv
        · exact (hshift hnc x htl).mono (fun _ h => Or.inl h)
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hopt
        by_cases hwpv : noConfinedWritePublicVal G c pre node.expression = true
        · simp only [hwpv, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
          cases hex : node.expression with
          | writeAt f lhs rhs =>
            cases lhs with
            | var a =>
              rw [hex] at hwpv hsteps
              simp only [noConfinedWritePublicVal, Bool.and_eq_true, decide_eq_true_eq] at hwpv
              obtain ⟨ha_lt, hrhs_ok⟩ := hwpv
              simp only [instantiate, Nat.sub_zero] at hsteps
              have hcl_w' : ModuleOwnership.ClosedPublic s'.W s.h Cl :=
                ⟨fun m hm =>
                   let ⟨r, hr, ho⟩ := hcl.1 m hm
                   ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩,
                 hcl.2.1, hcl.2.2⟩
              have ⟨hrhs_val, hdv⟩ : isVal (instantiate 0 ρ rhs) = true ∧ ModuleOwnership.DirectIn Cl (instantiate 0 ρ rhs) := by
                cases rhs with
                | var v =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrhs_ok
                  exact ⟨hval_lt v hrhs_ok.1, hinert_slot hrhs_ok.1 hrhs_ok.2 hnc⟩
                | undef => exact ⟨rfl, ModuleOwnership.DirectIn.of_undef⟩
                | nul => exact ⟨rfl, ModuleOwnership.DirectIn.of_nul⟩
                | tru | fls | num _ | str _ | bigint _ | sym _ =>
                  exact ⟨rfl, ⟨fun _ _ h => by simp [instantiate, fieldsOf] at h,
                    fun _ h => by simp [instantiate, HeapKnowledge.descriptorSpine] at h,
                    fun _ _ h _ => by simp [instantiate, spineEntries] at h⟩⟩
                | _ => cases hrhs_ok
              obtain ⟨hcl', rfl⟩ := steps_writePublicVal_closedPublic (hval_lt a ha_lt) hrhs_val hval hcl_w' hdv hsteps
              refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ModuleOwnership.DirectIn.of_nul
              · exact hshift hnc x htl
            | _ => rw [hex] at hwpv; cases hwpv
          | _ => rw [hex] at hwpv; cases hwpv
        · simp only [hwpv, Bool.false_eq_true, ↓reduceIte] at hopt
          by_cases hwmc : noConfinedWriteModConfined c.context.length pre node.expression = true
          · simp only [hwmc, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
            cases hex : node.expression with
            | writeAt f a b =>
              cases a with
              | var ia =>
                rw [hex] at hwmc hsteps
                simp only [noConfinedWriteModConfined, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hwmc
                obtain ⟨⟨⟨hia, hmc_ia⟩, hpb⟩, hscb⟩ := hwmc
                have hvb : isVal (instantiate 0 ρ b) = true := by
                  cases b with
                  | var ib =>
                    simp only [checkScope, decide_eq_true_eq] at hscb
                    simpa [instantiate] using hval_lt ib hscb
                  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                  | _ => simp [ProgramTyping.isPlainValTerm] at hpb
                simp only [instantiate, Nat.sub_zero] at hsteps
                obtain ⟨hkeep_mc, rfl⟩ := steps_writeModConfined_closedPublic (hval_lt ia hia) hvb hval
                  (hmcAt ia hmc_ia) hcl hsteps
                refine ⟨Cl, hsub₀, hcl_keep hcl hkeep_mc, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | htl
                · exact ModuleOwnership.DirectIn.of_nul
                · exact hshift hnc x htl
              | _ => rw [hex] at hwmc; simp [noConfinedWriteModConfined] at hwmc
            | _ => rw [hex] at hwmc; simp [noConfinedWriteModConfined] at hwmc
          · simp only [hwmc, Bool.false_eq_true, ↓reduceIte] at hopt
            by_cases hbw : noConfinedBoundedWrite G images c node stepK deriv pre effect = true
            · simp only [hbw, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
              have hpn := hplain (.inr hbw)
              cases heff : effect with
              | none => rw [heff] at hbw; simp [noConfinedBoundedWrite] at hbw
              | some ef =>
                cases ef with
                | boundedWrite ia ii iv sub =>
                  rw [heff] at hbw
                  simp only [noConfinedBoundedWrite, Bool.and_eq_true, decide_eq_true_eq] at hbw
                  obtain ⟨_, ⟨⟨⟨hia, hiv⟩, hv_nc⟩, hbwc⟩⟩ := hbw
                  have hbwc' := hbwc
                  simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbwc'
                  have hex_eq := IndexWrites.boundedSlots_eq hbwc'.1.1.1.1
                  have hii : ii < c.context.length := hbwc'.1.1.1.2
                  rw [hex_eq] at hsteps
                  simp only [instantiate, Nat.sub_zero] at hsteps
                  have hhv_s : HeapVals s.h := fun loc u hu => by
                    have hlt : loc < (toList s.W).length := by
                      have := (List.getElem?_eq_some_iff.mp hu).1
                      have := s.ok.1.1; omega
                    obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
                    obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
                    rw [hu] at hu'; cases hu'
                    obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
                    have hlt_p : p < s.n := by omega
                    exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
                  have hcl_w' : ModuleOwnership.ClosedPublic s'.W s.h Cl :=
                    ⟨fun m hm =>
                       let ⟨r, hr, ho⟩ := hcl.1 m hm
                       ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩,
                     hcl.2.1, hcl.2.2⟩
                  have hplain_end : ∀ m, s.h.length ≤ m → m < s'.h.length → ∃ r, roleAt s'.W m = some r ∧ r.owner = none := by
                    intro m hm1 hm2
                    have hlenW : (entries s'.W).length = s'.h.length := by
                      have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
                    have hltR : m < (roles s'.W).length := by rw [roles_length, hlenW]; exact hm2
                    obtain ⟨r, hr⟩ : ∃ r, roleAt s'.W m = some r := ⟨(roles s'.W)[m], List.getElem?_eq_getElem hltR⟩
                    exact ⟨r, hr, hpn m hm1 r hr⟩
                  obtain ⟨hcl', rfl⟩ := steps_boundedWrite_closedPublic (hval_lt ia hia) (hval_lt ii hii) (hval_lt iv hiv)
                    hval hhv_s hcl_w' (hinert_slot hiv hv_nc hnc) hplain_end hsteps
                  refine ⟨ExtCl Cl s.h.length s'.h.length, fun m hm => Or.inl (hsub₀ m hm), hcl', fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact ModuleOwnership.DirectIn.of_nul
                  · exact (hshift hnc x htl).mono fun _ => Or.inl
                | _ => rw [heff] at hbw; simp [noConfinedBoundedWrite] at hbw
            · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hopt
              by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
              · simp only [hinsp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                simp only [Bool.and_eq_true] at hinsp
                have hhv : HeapVals s.h := fun loc u hu => by
                  have hlt : loc < (toList s.W).length := by
                    have := (List.getElem?_eq_some_iff.mp hu).1
                    have := s.ok.1.1; omega
                  obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
                  obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
                  rw [hu] at hu'; cases hu'
                  obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
                  have hlt_p : p < s.n := by omega
                  exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
                have hpref : s.h.IsPrefix s'.h :=
                  inspect_steps_prefix hsteps (inspect_instantiate_vals hinsp.1 hinsp.2 hval_lt) hhv
                have hcl' : ModuleOwnership.ClosedPublic s'.W s'.h Cl :=
                  hcl_keep hcl fun m hm => (prefix_keep hpref).2 m (hcl.2.1 m hm)
                split
                · rename_i hadd0
                  simp only [Bool.or_eq_true] at hadd0
                  rcases hadd0 with (hin | hres) | hrcell
                  · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | htl
                    · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                    · exact hshift hnc x htl
                  · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | htl
                    · cases hex : node.expression with
                      | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
                        rw [hex] at hsteps; simp only [instantiate] at hsteps
                        rw [PromiseCalls.steps_value (by rfl) hsteps]
                        exact ⟨fun _ _ h => by simp [push, fieldsOf] at h, fun _ h => by simp [push, HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [push, spineEntries] at h⟩
                      | var i =>
                        rw [hex] at hres hsteps
                        simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                        simp only [instantiate, Nat.sub_zero] at hsteps
                        rw [PromiseCalls.steps_value (hval_lt i (of_decide_eq_true hres.1)) hsteps]
                        exact hnc i hres.2
                      | readAt f a =>
                        cases a with
                        | var i =>
                          rw [hex] at hres hsteps
                          simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                          simp only [instantiate, Nat.sub_zero] at hsteps
                          exact ModuleOwnership.steps_readAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1)) hval hcl (hnc i hres.2) hsteps
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | elemAt a idx =>
                        cases a with
                        | var i =>
                          cases idx with
                          | var j =>
                            rw [hex] at hres hsteps
                            simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                            simp only [instantiate, Nat.sub_zero] at hsteps
                            exact ModuleOwnership.steps_elemAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1.1))
                              (hval_lt j (of_decide_eq_true hres.1.2)) hval hcl (hnc i hres.2) hsteps
                          | _ => rw [hex] at hres; simp [resPubExpr] at hres
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | indexAt a idx =>
                        cases a with
                        | var i =>
                          cases idx with
                          | var j =>
                            rw [hex] at hres hsteps
                            simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                            simp only [instantiate, Nat.sub_zero] at hsteps
                            exact ModuleOwnership.steps_indexAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1.1))
                              (hval_lt j (of_decide_eq_true hres.1.2)) hval hcl (hnc i hres.2) hsteps
                          | _ => rw [hex] at hres; simp [resPubExpr] at hres
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | _ => rw [hex] at hres; simp [resPubExpr] at hres
                    · exact hshift hnc x htl
                  · cases hex : node.expression with
                    | readAt f a =>
                      cases a with
                      | var i =>
                        rw [hex] at hrcell hsteps
                        simp only [readModCell, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hrcell
                        obtain ⟨⟨rfl, hlt⟩, him⟩ := hrcell
                        simp only [instantiate, Nat.sub_zero] at hsteps
                        obtain ⟨loc, hlk_cell, hpub_cell⟩ := hmcCells i him (Nat.le_refl _) s.W s.h (by rw [trunc_id]; exact WExt_refl s.W) s.ok
                        have hpub_v : ModuleOwnership.PublicValue s.W s.h v := by
                          have hval_i := hval_lt i hlt
                          generalize hri : ρ i = rv at hsteps hlk_cell hval_i
                          generalize hsh : s.h = h0 at hsteps
                          generalize hs'h : s'.h = h1 at hsteps
                          cases hsteps with
                          | refl => simp [isVal] at hval
                          | next hs hr =>
                            subst hsh
                            cases hs with
                            | readC hs' => exact absurd hs' (value_no_step hval_i)
                            | readField hlk hget =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hlk; cases hlk
                              cases hr with
                              | refl => exact hpub_cell v hget
                              | next hs2 _ => exact absurd hs2 (value_no_step (hhv _ _ hget))
                            | readProto hnone _ _ =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hnone; cases hnone
                            | readMissing hnone _ =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hnone; cases hnone
                        obtain ⟨Cl₁, hcl₁, hdir₁⟩ := hpub_v
                        have hcl₁' : ModuleOwnership.ClosedPublic s'.W s'.h Cl₁ :=
                          hcl_keep hcl₁ fun m hm => (prefix_keep hpref).2 m (hcl₁.2.1 m hm)
                        refine ⟨fun m => Cl m ∨ Cl₁ m, fun m hm => .inl (hsub₀ m hm), hcl'.union hcl₁', fun x hx => ?_⟩
                        rcases List.mem_cons.mp hx with rfl | htl
                        · exact hdir₁.mono fun _ => .inr
                        · exact (hshift hnc x htl).mono fun _ => .inl
                      | _ => rw [hex] at hrcell; simp [readModCell] at hrcell
                    | _ => rw [hex] at hrcell; simp [readModCell] at hrcell
                · exact ⟨Cl, hsub₀, hcl', hshift hnc⟩
              · simp only [hinsp, Bool.false_eq_true, ↓reduceIte] at hopt
                by_cases hcp : noConfinedCallPreserves G images codes sums c node stepK deriv pre = true
                · simp only [hcp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                  obtain ⟨pad, hpad, hpcp⟩ := hcall hcp
                  have hop : callOperandsInNc c.context.length
                      (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) node.expression = true := by
                    simp only [noConfinedCallPreserves, Bool.and_eq_true] at hcp
                    cases hd : deriv with
                    | none => rw [hd] at hcp; cases hcp.2
                    | some d =>
                      simp only [hd] at hcp
                      cases hse : ExpressionEffects.selectedEffect d with
                      | none => simp only [hse] at hcp; simp at hcp
                      | some eff => simp only [hse, Bool.and_eq_true] at hcp; exact hcp.2.2.2
                  have hinv : (match node.expression with | .invoke .. | .construct .. => true | _ => false) = true := by
                    simp only [noConfinedCallPreserves, Bool.and_eq_true] at hcp; exact hcp.1
                  obtain ⟨hr_nc, hargs_nc⟩ := callOperandsInNc_directIn hinv hop hval_lt (fun i hi hni => hinert_slot hi hni hnc)
                  have hargs_pad : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ node.expression) ++ pad,
                      ModuleOwnership.DirectIn Cl a := fun a ha => by
                    rcases List.mem_append.mp ha with ha1 | ha2
                    · exact hargs_nc a ha1
                    · rw [hpad a ha2]; exact ModuleOwnership.DirectIn.of_undef
                  obtain ⟨Cl', hsub, hcl', hdv⟩ := hpcp Cl hcl hr_nc hargs_pad
                  refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact hdv
                  · exact (hshift hnc x htl).mono hsub
                · simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hopt
                  by_cases hcph : noConfinedCallPreservesHeap G images codes sums c node stepK deriv = true
                  · simp only [hcph, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                    obtain ⟨Cl', hsub, hcl'⟩ := hcallHeap hcph Cl hcl
                    by_cases hadd0 : ((inertTy G c.type || match callRetAliasSlot G images codes sums c node stepK deriv with
                        | some a => pre.noConfined.contains a
                        | none => false) || callReturnsPublic G images codes sums c node stepK deriv) = true
                    · simp only [hadd0, ↓reduceIte]
                      simp only [Bool.or_eq_true] at hadd0
                      rcases hadd0 with (hin | hal) | hpr
                      · refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                        rcases List.mem_cons.mp hx with rfl | htl
                        · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                        · exact (hshift hnc x htl).mono hsub
                      · refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                        rcases List.mem_cons.mp hx with rfl | htl
                        · cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
                          | none => rw [hslot] at hal; cases hal
                          | some a =>
                            rw [hslot] at hal
                            rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
                            exact (hnc a (List.contains_iff_mem.mp hal)).mono hsub
                        · exact (hshift hnc x htl).mono hsub
                      · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                        refine ⟨fun m => Cl' m ∨ Cl_ret m, fun m hm => Or.inl (hsub m (hsub₀ m hm)),
                          ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                        rcases List.mem_cons.mp hx with rfl | htl
                        · exact hdv_ret.mono (fun _ => Or.inr)
                        · exact (hshift hnc x htl).mono (fun _ h => Or.inl (hsub _ h))
                    · simp only [hadd0, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => (hshift hnc x hx).mono hsub⟩
                  · simp only [hcph, Bool.false_eq_true, ↓reduceIte] at hopt
                    cases hms : modCallSpecWith G images codes sums c node stepK deriv pre with
                    | none => simp only [hms] at hopt; cases hopt
                    | some sp =>
                      simp only [hms] at hopt
                      by_cases hkcp : specKeepsClosedPublic G c.context pre.modConfined sp = true
                      · simp only [hkcp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                        obtain ⟨_, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
                        have he'_pre : EnvOk G c.context ρ s'.n s'.W := ⟨fun i => he'.1 (i + 1), fun i A hA => he'.2 (i + 1) A hA⟩
                        have hcl' : ModuleOwnership.ClosedPublic s'.W s'.h Cl := by
                          refine ⟨fun m hm => ?_, fun m hm => Nat.lt_of_lt_of_le (hcl.2.1 m hm) hadm.length_le,
                            fun m hm u hu => ?_⟩
                          · obtain ⟨r, hr, ho⟩ := hcl.1 m hm
                            have htr : roleAt (trunc s'.n hadm.1 s.W) m = some r := by simp [roleAt_trunc, hr]
                            exact ⟨r, WExt_roleAt hadm.2 htr, ho⟩
                          · rcases specKeepsClosedPublic_closed hcl hmcAt he'_pre hkcp hsp m hm u hu with hold | hin
                            · exact hcl.2.2 m hm u hold
                            · exact ModuleOwnership.DirectIn.of_inert hin
                        by_cases hadd0 : ((inertTy G c.type || match callRetAliasSlot G images codes sums c node stepK deriv with
                            | some a => pre.noConfined.contains a
                            | none => false) || callReturnsPublic G images codes sums c node stepK deriv) = true
                        · simp only [hadd0, ↓reduceIte]
                          simp only [Bool.or_eq_true] at hadd0
                          rcases hadd0 with (hin | hal) | hpr
                          · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                            rcases List.mem_cons.mp hx with rfl | htl
                            · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                            · exact hshift hnc x htl
                          · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                            rcases List.mem_cons.mp hx with rfl | htl
                            · cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
                              | none => rw [hslot] at hal; cases hal
                              | some a =>
                                rw [hslot] at hal
                                rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
                                exact hnc a (List.contains_iff_mem.mp hal)
                            · exact hshift hnc x htl
                          · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                            refine ⟨fun m => Cl m ∨ Cl_ret m, fun m hm => Or.inl (hsub₀ m hm),
                              ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                            rcases List.mem_cons.mp hx with rfl | htl
                            · exact hdv_ret.mono (fun _ => Or.inr)
                            · exact (hshift hnc x htl).mono (fun _ => Or.inl)
                        · simp only [hadd0, Bool.false_eq_true, ↓reduceIte]
                          exact ⟨Cl, hsub₀, hcl', hshift hnc⟩
                      · simp only [hkcp, Bool.false_eq_true, ↓reduceIte] at hopt; cases hopt
  have hpost : (conf.preservesPublicParams.isSome = true ∨
      (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined ≠ []) →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧ ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ∀ x ∈ (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined,
          ModuleOwnership.DirectIn Cl' (push v ρ x) := by
    intro hne_post
    cases hopt : noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect with
    | some ncPost =>
      have hEq : (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined = ncPost := by
        simp [nodePostN, noConfinedPostN, hopt]
      rw [hEq]
      exact hpostOpt ncPost hopt
    | none =>
      rcases hne_post with hf | hne
      · have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = none := by
          simpa [pre, forceNc, hf] using hopt
        simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt'] at hpubCert
      · simp only [nodePostN, noConfinedPostN, hopt, Option.getD_none] at hne
        exact absurd rfl hne
  refine ⟨fun t pushed hmem => noConfinedAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost,
    fun hf hret => ?_⟩
  cases hopt : noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect with
  | none =>
    have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = none := by
      simpa [pre, forceNc, hf] using hopt
    simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt'] at hpubCert
  | some ncPost =>
    have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = some ncPost := by
      simpa [pre, forceNc, hf] using hopt
    simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt', hret] at hpubCert
    obtain ⟨Cl', hsub', hcl', hall'⟩ := hpostOpt ncPost hopt
    refine ⟨Cl', hsub', hcl', fun hnr => ?_⟩
    cases hpp_eq : conf.preservesPublicParams with
    | none => rw [hpp_eq] at hnr; cases hnr
    | some p =>
      obtain ⟨np, nr⟩ := p
      rw [hpp_eq] at hnr hpubCert
      simp only [Option.map_some, Option.getD_some] at hnr
      subst hnr
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at hpubCert
      rcases hpubCert with hin | h0
      · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
      · exact hall' 0 h0

theorem checkNode_sound_noConfined_handler {n : Nat} {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    NoConfinedAt Cl₀ conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    List.contains_iff_mem] at hchk
  rcases hchk.1.2.1.1.1.1.1.1.1.1.1 with hnp | htl
  · exact noConfinedAt_empty (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hnp)) hchk.1.2.1.1.2
  · exact noConfinedAt_throwOnly htl

theorem checkNode_sound_publicCells_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    PublicCellsAt conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact publicCellsAt_empty hchk.1.2.2.1

theorem checkNode_sound_publicSpines_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    PublicSpinesAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact publicSpinesAt_empty hchk.1.2.2.2

private theorem publicCellsVal_preserve_spine {s s' : TolerantFrames.IndexedHeap} {v : Val}
    (hadm : TolerantFrames.Admissible s s')
    (href : RefsOk s.W v)
    (hp : PublicCellsVal s.W s.h v)
    (hsp_pres : ∀ sp, (fieldsOf v).lookup arraySpineKey = some sp →
      isConfined s.W sp = false →
      ∀ ls' loc, s'.h[sp]?.bind spineEntries = some ls' → some loc ∈ ls' →
        (∃ ls, s.h[sp]?.bind spineEntries = some ls ∧ some loc ∈ ls) ∨
        (s.h.length ≤ loc ∧ isConfined s'.W loc = false)) :
    PublicCellsVal s'.W s'.h v := by
  have hlenW : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hkeep_nc : ∀ m, m < s.h.length → isConfined s.W m = false → isConfined s'.W m = false := by
    intro m hm hnc
    have htr : isConfined (trunc s'.n hadm.1 s.W) m = false := by simpa [isConfined_trunc] using hnc
    rw [WExt_isConfined hadm.2 (by simp [hlenW, hm]), htr]
  intro sp hlk
  obtain ⟨hsp_nc, hcells⟩ := hp sp hlk
  have hsp_lt : sp < s.h.length := by
    cases v with
    | objAt fs cd oid =>
      have hsr : RefOk s.W (.slot arraySpineKey sp) := href _ (by
        rw [Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r => have := roleAt_lt hro; omega
    | _ => simp [fieldsOf] at hlk
  refine ⟨hkeep_nc sp hsp_lt hsp_nc, fun ls' loc hget' hmem' => ?_⟩
  rcases hsp_pres sp hlk hsp_nc ls' loc hget' hmem' with ⟨ls, hget, hmem⟩ | ⟨_, hnc'⟩
  · have hloc_lt := (s.ok.entries_cells hget hmem).2
    exact hkeep_nc loc hloc_lt (hcells ls loc hget hmem)
  · exact hnc'

private theorem steps_writeNonSpineField_keep {n k : Nat} {W : WorldT n} {h h' : Heap}
    {f : PropKey} {va vb u : Val}
    (hf : f ≠ arraySpineKey) (hva : isVal va = true) (hvb : isVal vb = true) (hu : isVal u = true)
    (href : RefsOk W va)
    (hst : Steps k h (.writeAt f va vb) h' u) :
    (∀ sp o, roleAt W sp = some ⟨.spine .array, o⟩ → h'[sp]? = h[sp]?) ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next st rest =>
    cases st with
    | writeC1 s => exact absurd s (value_no_step hva)
    | writeC2 _ s => exact absurd s (value_no_step hvb)
    | @writeField _ _ _ _ loc _ _ _ hlk =>
      cases rest with
      | refl =>
        refine ⟨fun sp o hsp => ?_, rfl⟩
        have hne : sp ≠ loc := by
          intro heq; subst heq
          have hsr : RefOk W (.slot f sp) := href _ (by
            rw [Kinds.refs_objAt]; exact List.mem_append_left _
              (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(f, sp), lookup_mem_pair hlk, rfl⟩))
          simp only [RefOk, hsp, SlotRole] at hsr
          exact hf hsr
        exact List.getElem?_set_ne (Ne.symm hne)
      | next s2 _ => exact absurd s2 (value_no_step rfl)

private theorem steps_boundedWrite_spines {n k : Nat} {W : WorldT n} {h h' : Heap} {va vi vv u : Val}
    (hok : HeapOk n W h)
    (ha : isVal va = true) (hi : isVal vi = true) (hv : isVal vv = true) (hu : isVal u = true)
    (hhv : HeapVals h)
    (hst : Steps k h (.writeAt arraySpineKey va (.setElem (.readAt arraySpineKey va) vi vv)) h' u) :
    (∀ sp o ls' loc, sp < h.length → roleAt W sp = some ⟨.spine .array, o⟩ →
      h'[sp]?.bind spineEntries = some ls' → some loc ∈ ls' →
      (∃ ls, h[sp]?.bind spineEntries = some ls ∧ some loc ∈ ls) ∨ h.length ≤ loc) ∧
    h.length ≤ h'.length ∧ u = .nul := by
  have hnoOwnFalse : ∀ {m h0 fs desc id e}, fs.lookup arraySpineKey = none →
      Steps m h0 (.writeAt arraySpineKey (.objAt fs desc id) e) h' u → False := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ hst; cases hst; simp [isVal] at hu
    | succ m ih =>
      intro h0 fs desc id e hno hst
      cases hst with
      | next s r =>
        cases s with
        | writeC1 st => exact absurd st (value_no_step rfl)
        | writeC2 _ _ => exact ih hno r
        | writeField _ hlk _ => rw [hlk] at hno; cases hno
  cases hst with
  | refl => simp [isVal] at hu
  | next st1 rest1 =>
    cases st1 with
    | writeC1 s => exact absurd s (value_no_step ha)
    | writeField hval _ _ => simp [isVal] at hval
    | writeC2 _ st2 =>
      cases st2 with
      | setC2 _ s => exact absurd s (value_no_step hi)
      | setC3 _ _ s => exact absurd s (value_no_step hv)
      | setC1 st3 =>
        cases st3 with
        | readC s => exact absurd s (value_no_step ha)
        | readProto hnoOwn _ _ => exact False.elim (hnoOwnFalse hnoOwn rest1)
        | readMissing hnoOwn _ => exact False.elim (hnoOwnFalse hnoOwn rest1)
        | @readField _ _ _ _ l1 _ _ hlk1 hget1 =>
          have hlt1 : l1 < h.length := (List.getElem?_eq_some_iff.mp hget1).1
          have hw1 : isVal _ = true := hhv l1 _ hget1
          cases rest1 with
          | refl => simp [isVal] at hu
          | next st4 rest4 =>
            cases st4 with
            | writeC1 s => exact absurd s (value_no_step ha)
            | writeField hval _ _ => simp [isVal] at hval
            | writeC2 _ st5 =>
              cases st5 with
              | setC1 s => exact absurd s (value_no_step hw1)
              | setC2 _ s => exact absurd s (value_no_step hi)
              | setC3 _ _ s => exact absurd s (value_no_step hv)
              | @setPresent ls0 b0 eloc _ _ _ hel _ =>
                cases rest4 with
                | refl => simp [isVal] at hu
                | next st6 rest6 =>
                  cases st6 with
                  | writeC1 s => exact absurd s (value_no_step ha)
                  | writeC2 _ s => exact absurd s (value_no_step rfl)
                  | @writeField _ _ _ _ l2 _ _ _ hlk2 =>
                    cases rest6 with
                    | refl =>
                      rw [hlk1] at hlk2; cases hlk2
                      refine ⟨fun sp o ls' loc hsp_lt hsp_role hget' hmem' => ?_, by simp, rfl⟩
                      by_cases hsp1 : sp = l1
                      · subst hsp1
                        have hlt_s : sp < (h.set eloc vv).length := by simp [hlt1]
                        simp only [List.getElem?_set_self hlt_s, Option.bind_some, spineEntries, Option.some.injEq] at hget'
                        subst hget'
                        exact .inl ⟨ls0, by rw [hget1]; rfl, hmem'⟩
                      · rw [List.getElem?_set_ne (Ne.symm hsp1)] at hget'
                        have hne_e : sp ≠ eloc := by
                          intro heq; subst heq
                          obtain ⟨⟨oe, hre⟩, _⟩ := hok.entries_cells (by rw [hget1]; rfl) (Kinds.elemLoc_mem hel)
                          rw [hsp_role] at hre; cases hre
                        rw [List.getElem?_set_ne (Ne.symm hne_e)] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                    | next s _ => exact absurd s (value_no_step rfl)
              | @setGrow ls0 b0 idx _ _ _ _ _ =>
                cases rest4 with
                | refl => simp [isVal] at hu
                | next st6 rest6 =>
                  cases st6 with
                  | writeC1 s => exact absurd s (value_no_step ha)
                  | writeC2 _ s => exact absurd s (value_no_step rfl)
                  | @writeField _ _ _ _ l2 _ _ _ hlk2 =>
                    cases rest6 with
                    | refl =>
                      rw [hlk1] at hlk2; cases hlk2
                      refine ⟨fun sp o ls' loc hsp_lt hsp_role hget' hmem' => ?_, by simp, rfl⟩
                      by_cases hsp1 : sp = l1
                      · subst hsp1
                        have hlt_a : sp < (h ++ [vv]).length := by simp; omega
                        simp only [List.getElem?_set_self hlt_a, Option.bind_some, spineEntries, Option.some.injEq] at hget'
                        subst hget'
                        rcases mem_placeAt_cases hmem' with hold | rfl
                        · exact .inl ⟨ls0, by rw [hget1]; rfl, hold⟩
                        · exact .inr (Nat.le_refl _)
                      · rw [List.getElem?_set_ne (Ne.symm hsp1), List.getElem?_append_left hsp_lt] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                    | next s _ => exact absurd s (value_no_step rfl)

/-- Normal-exit soundness of `PublicCellsAt`. -/
theorem checkNode_sound_publicCells {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hpcells : PublicCellsAt conf l ρ s.W s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hplain_pc : (publicCellsBoundedWrite G images c node stepK deriv effect = true ∨
        plainNewPushCall G images codes sums c node stepK deriv = true ∨
        publicCellsFreshArr G images codes sums c node stepK deriv = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hpubRet_pc : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      PublicCellsAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hfreshArr_pc : publicCellsFreshArr G images codes sums c node stepK deriv = true →
      PublicCellsVal s'.W s'.h v := by
    intro hfpa
    have hpn := hplain_pc (.inr (.inr hfpa))
    have hlit : isFreshPlainArrLit c.context.length node.expression = true := by
      simp only [publicCellsFreshArr, Bool.and_eq_true] at hfpa; exact hfpa.1
    unfold isFreshPlainArrLit at hlit
    split at hlit
    · rename_i args k1 k2 pi hex
      rw [hex] at hsteps
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlit
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩, _⟩ := hlit
      have hpi_not_lt : ¬(pi < 1) := by omega
      simp only [instantiate, instantiateArgs, ↓reduceIte,
        show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
      obtain ⟨_, hfe, hfc⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi) (he.1 (pi - 1)) hval hsteps
      intro sp hlk
      have hel : HeapKnowledge.elementsOf v = some sp := by
        cases hv' : v with
        | objAt fs cd oid =>
          rw [hv'] at hlk
          simp only [fieldsOf] at hlk
          simp [HeapKnowledge.elementsOf, hlk]
        | _ => rw [hv'] at hlk; simp [fieldsOf] at hlk
      have hsp_ge : s.h.length ≤ sp := (hfe sp hel).1
      have hnc_of_ge : ∀ loc, s.h.length ≤ loc → isConfined s'.W loc = false := fun loc hge => by
        cases hrl : roleAt s'.W loc with
        | none => simp [isConfined, hrl]
        | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
      refine ⟨hnc_of_ge sp hsp_ge, fun ls loc hget hmem => ?_⟩
      have hsc : some loc ∈ spineCells s'.h v := by
        simp only [spineCells, entriesAt, hlk, hget, List.mem_append]
        exact .inl hmem
      exact hnc_of_ge loc (hfc loc hsc).1
    · cases hlit
  have hhv_s : HeapVals s.h := fun loc u hu => by
    have hlt : loc < (toList s.W).length := by
      have := (List.getElem?_eq_some_iff.mp hu).1
      have := s.ok.1.1; omega
    obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
    obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
    rw [hu] at hu'; cases hu'
    obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
    have hlt_p : p < s.n := by omega
    exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
  have hsp_role_of : ∀ x sp, (fieldsOf (ρ x)).lookup arraySpineKey = some sp →
      sp < s.h.length ∧ ∃ o, roleAt s.W sp = some ⟨.spine .array, o⟩ := by
    intro x sp hlk
    cases hvx : ρ x with
    | objAt fs cd oid =>
      rw [hvx] at hlk
      have hsr : RefOk s.W (.slot arraySpineKey sp) := hρ_ok x _ (by
        rw [hvx, Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r =>
        rw [hro] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine fm =>
            cases fm with
            | array =>
              have hlenW : (entries s.W).length = s.h.length := by
                have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
              exact ⟨by have := roleAt_lt hro; omega, o, rfl⟩
            | view _ _ => simp [SlotRole] at hsr
          | _ => simp [SlotRole] at hsr
    | _ => rw [hvx] at hlk; simp [fieldsOf] at hlk
  have hpost : ∀ x ∈ publicCellsPostN G images codes sums node c stepK deriv pre effect,
      PublicCellsVal s'.W s'.h (push v ρ x) := by
    unfold publicCellsPostN
    by_cases hemp : pre.publicCells.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      split
      · rename_i hpr
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp only [Bool.or_eq_true] at hpr
        rcases hpr with hcrp | hfpa
        · exact publicCellsVal_of_publicValue (hpubRet_pc hcrp)
        · exact hfreshArr_pc hfpa
      · intro x hx; cases hx
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hkeep_all : (∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x)) →
          ∀ x ∈ pre.publicCells.map (· + 1), PublicCellsVal s'.W s'.h (push v ρ x) := by
        intro hall x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hall y hy
      by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
      · simp only [hinsp, ↓reduceIte]
        simp only [Bool.and_eq_true] at hinsp
        have hpref : s.h.IsPrefix s'.h :=
          inspect_steps_prefix hsteps (inspect_instantiate_vals hinsp.1 hinsp.2 hval_lt) hhv_s
        have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
          publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
            have hlt := (hsp_role_of x sp hlk).1
            rw [(prefix_keep hpref).2 sp hlt] at hget'
            exact .inl ⟨ls', hget', hmem'⟩
        by_cases hnul : (isNullishTerm node.expression || publicCellsFreshArr G images codes sums c node stepK deriv) = true
        · simp only [hnul, ↓reduceIte]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · simp only [Bool.or_eq_true] at hnul
            rcases hnul with hnul' | hfpa
            · cases hex : node.expression <;> rw [hex] at hnul' <;> simp [isNullishTerm] at hnul'
              all_goals
                rw [hex] at hsteps; simp only [instantiate] at hsteps
                have hveq : v = .nul ∨ v = .undef := by
                  first | exact .inl (PromiseCalls.steps_value rfl hsteps) | exact .inr (PromiseCalls.steps_value rfl hsteps)
                intro sp hlk
                rcases hveq with rfl | rfl <;> simp [push, fieldsOf] at hlk
            · simpa [push] using hfreshArr_pc hfpa
          · exact hkeep_all hall x htl
        · simp only [hnul, Bool.false_eq_true, ↓reduceIte]
          cases hex : node.expression with
          | var i =>
            simp only
            split
            · rename_i hi_ok
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hi_ok
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · rw [hex] at hsteps; simp only [instantiate, Nat.sub_zero] at hsteps
                have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hi_ok.1) hsteps
                simpa [push, hveq] using hall i hi_ok.2
              · exact hkeep_all hall x htl
            · exact hkeep_all hall
          | _ => exact hkeep_all hall
      · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hwf : publicCellsWriteField c.context.length node.expression = true
        · simp only [hwf, ↓reduceIte]
          cases hex : node.expression with
          | writeAt f lhs rhs =>
            cases lhs with
            | var ia =>
              rw [hex] at hwf hsteps
              simp only [publicCellsWriteField, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hwf
              obtain ⟨⟨⟨hf_ne, hia⟩, hpb⟩, hscb⟩ := hwf
              have hvb : isVal (instantiate 0 ρ rhs) = true := by
                cases rhs with
                | var ib =>
                  simp only [checkScope, decide_eq_true_eq] at hscb
                  simpa [instantiate] using hval_lt ib hscb
                | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                | _ => simp [ProgramTyping.isPlainValTerm] at hpb
              simp only [instantiate, Nat.sub_zero] at hsteps
              obtain ⟨hkeep_sp, rfl⟩ := steps_writeNonSpineField_keep hf_ne (hval_lt ia hia) hvb hval (hρ_ok ia) hsteps
              have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
                publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
                  obtain ⟨_, o, hro⟩ := hsp_role_of x sp hlk
                  rw [hkeep_sp sp o hro] at hget'
                  exact .inl ⟨ls', hget', hmem'⟩
              exact hkeep_all hall
            | _ => rw [hex] at hwf; simp [publicCellsWriteField] at hwf
          | _ => rw [hex] at hwf; simp [publicCellsWriteField] at hwf
        · simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          by_cases hbw : publicCellsBoundedWrite G images c node stepK deriv effect = true
          · simp only [hbw, ↓reduceIte]
            have hpn := hplain_pc (.inl hbw)
            cases heff : effect with
            | none => rw [heff] at hbw; simp [publicCellsBoundedWrite] at hbw
            | some ef =>
              cases ef with
              | boundedWrite ia ii iv sub =>
                rw [heff] at hbw
                simp only [publicCellsBoundedWrite, Bool.and_eq_true, decide_eq_true_eq] at hbw
                obtain ⟨_, ⟨⟨hia, hiv⟩, hbwc⟩⟩ := hbw
                have hbwc' := hbwc
                simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbwc'
                have hex_eq := IndexWrites.boundedSlots_eq hbwc'.1.1.1.1
                have hii : ii < c.context.length := hbwc'.1.1.1.2
                rw [hex_eq] at hsteps
                simp only [instantiate, Nat.sub_zero] at hsteps
                obtain ⟨hsp_bw, _, rfl⟩ := steps_boundedWrite_spines s.ok (hval_lt ia hia) (hval_lt ii hii) (hval_lt iv hiv) hval hhv_s hsteps
                have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
                  publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
                    obtain ⟨hlt, o, hro⟩ := hsp_role_of x sp hlk
                    rcases hsp_bw sp o ls' loc hlt hro hget' hmem' with hold | hge
                    · exact .inl hold
                    · right
                      refine ⟨hge, ?_⟩
                      cases hrl : roleAt s'.W loc with
                      | none => simp [isConfined, hrl]
                      | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
                exact hkeep_all hall
              | _ => rw [heff] at hbw; simp [publicCellsBoundedWrite] at hbw
          · simp only [hbw, Bool.false_eq_true, ↓reduceIte]
            by_cases hpush_c : plainNewPushCall G images codes sums c node stepK deriv = true
            · simp only [hpush_c, ↓reduceIte]
              have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := by
                have hpn := hplain_pc (.inr (.inl hpush_c))
                cases k with
                | zero =>
                  have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
                  exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 _ _ ls' loc hget' hmem' =>
                    .inl ⟨ls', by rwa [← hheq], hmem'⟩
                | succ k' =>
                  have hfr_ex : ∃ fr, callNormalFrame G images codes sums c node stepK deriv = some fr ∧
                      frameSpinesExtendOnly fr = true := by
                    simp only [plainNewPushCall, Bool.and_eq_true] at hpush_c
                    cases hd : deriv with
                    | none => rw [hd] at hpush_c; simp at hpush_c
                    | some d =>
                      simp only [hd] at hpush_c
                      cases hse : ExpressionEffects.selectedEffect d with
                      | none => simp only [hse] at hpush_c; simp at hpush_c
                      | some eff =>
                        simp only [hse, Bool.and_eq_true] at hpush_c
                        refine ⟨PromiseCalls.callerFrame eff node.expression, ?_, hpush_c.2.2.2⟩
                        simp [callNormalFrame, hse, hpush_c.2.1.1.1.2, hpush_c.2.1.1.2]
                  obtain ⟨fr, hcf, hfext⟩ := hfr_ex
                  have hpost_fr := callNormalFrame_sound hcf hcodes hsums he hkS hval href hsteps hkn
                  simp only [frameSpinesExtendOnly, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hfext
                  exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 hlk _ ls' loc hget' hmem' => by
                    obtain ⟨hlt, o, hro⟩ := hsp_role_of x s0 hlk
                    obtain ⟨u0, hu0, hsh0⟩ := s.ok.2 s0 _ hro
                    obtain ⟨ls0, rfl⟩ := hsh0.1
                    obtain ⟨u', hu', hal⟩ := hpost_fr.2 s0 (.arr ls0) hu0
                    rw [hu'] at hget'
                    simp only [Option.bind_some] at hget'
                    rcases hal with rfl | ⟨⟨r', d'⟩, hfr_m, hrm', hch⟩
                    · simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                      exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                    · rcases hfext (r', d') hfr_m with (rfl | rfl) | hemp_k
                      · simp only [Change.Holds] at hch; subst hch
                        simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                        exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                      · rcases hch with rfl | hsc | ⟨ls1, more, heq1, rfl, hmore, _⟩
                        · simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                          exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                        · exact absurd hsc.2.1 (by simp [isArr])
                        · cases heq1
                          simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                          rcases List.mem_append.mp hmem' with hold | hnew
                          · exact .inl ⟨ls0, by rw [hu0]; rfl, hold⟩
                          · have hge := hmore loc hnew
                            right
                            refine ⟨hge, ?_⟩
                            cases hrl : roleAt s'.W loc with
                            | none => simp [isConfined, hrl]
                            | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
                      · obtain ⟨ro', hro', hcont⟩ := Region.bound_sound s.ok hρ_ok r' hlt hrm'
                        rw [hro] at hro'; cases hro'
                        simp [KindSet.isEmpty, KindSet.inter, Footprints.KindSet.arraySpine,
                          KindSet.contains, Role.kind, BaseRole.kind] at hemp_k hcont
                        rw [hcont] at hemp_k; cases hemp_k
              split
              · rename_i hpr
                intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                · exact hkeep_all hall x htl
              · exact hkeep_all hall
            · simp only [hpush_c, Bool.false_eq_true, ↓reduceIte]
              by_cases hsp_c : (modCallSpecWith G images codes sums c node stepK deriv pre).any specKeepsPublicSpines = true
              · simp only [hsp_c, ↓reduceIte]
                have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := by
                  cases k with
                  | zero =>
                    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
                    exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 _ _ ls' loc hget' hmem' =>
                      .inl ⟨ls', by rwa [← hheq], hmem'⟩
                  | succ k' =>
                    cases hms : modCallSpecWith G images codes sums c node stepK deriv pre with
                    | none => rw [hms] at hsp_c; simp at hsp_c
                    | some sp =>
                      rw [hms] at hsp_c
                      simp only [Option.any_some] at hsp_c
                      obtain ⟨hwf_sp, hsp_holds⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
                      exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 hlk hnc ls' loc hget' hmem' => by
                        obtain ⟨hlt, o, hro⟩ := hsp_role_of x s0 hlk
                        obtain ⟨u0, hu0, hsh0⟩ := s.ok.2 s0 _ hro
                        have harr_mem : (Region.cls .arrays).mem ρ s.h s0 = true := by
                          simp only [Region.mem, hu0]
                          obtain ⟨ls0, rfl⟩ := hsh0.1
                          rfl
                        have hbnd : sp.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0 = .keep := by
                          simp only [specKeepsPublicSpines, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hsp_c
                          obtain ⟨hdflt, hentries⟩ := hsp_c
                          have hall_k : ∀ c' ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0, c' = .keep := by
                            intro c' hc'
                            simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
                            obtain ⟨⟨R', c''⟩, ⟨hm', hrm'⟩, rfl⟩ := hc'
                            rcases hentries (R', c'') hm' with ((rfl | rfl) | rfl) | hdisj
                            · rfl
                            · simp only [CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hrm'
                              cases hrm'
                            · simp only [CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isFieldLoc, hro] at hrm'
                              cases hrm'
                            · have hwf' : R'.wf = true := List.all_eq_true.mp hwf_sp (R', c'') hm'
                              exact False.elim (CallEffects.EffectRegion.disjointBase_sound s.ok hρ_ok hρ_ok
                                (CallEffects.WorldPreds.fieldOk_ofWorld s.W) hwf' hdisj hlt harr_mem hrm')
                          unfold CallEffects.EffectSpec.bnd
                          cases hcs : sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0 with
                          | nil => exact hdflt
                          | cons c1 cs1 =>
                            dsimp only
                            exact hall_k _ (by rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp))
                        obtain ⟨u', hu', hch⟩ := hsp_holds.2 s0 u0 hu0
                        rw [hbnd] at hch
                        have heq_u : s'.h[s0]? = s.h[s0]? := by rw [hu', hu0, hch]
                        rw [heq_u] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                split
                · rename_i hpr
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                  · exact hkeep_all hall x htl
                · exact hkeep_all hall
              · simp only [hsp_c, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i hpr
                  intro x hx; simp only [List.mem_singleton] at hx; subst hx
                  exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                · intro x hx; cases hx
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  exact publicCellsAt_edge hedge hpost

private theorem publicSpinesVal_preserve {s s' : TolerantFrames.IndexedHeap} {v : Val}
    (hadm : TolerantFrames.Admissible s s') (href : RefsOk s.W v)
    (hp : PublicSpinesVal s.W v) : PublicSpinesVal s'.W v := by
  have hlenW : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  intro sp hlk
  have hsp_nc := hp sp hlk
  have hsp_lt : sp < s.h.length := by
    cases v with
    | objAt fs cd oid =>
      have hsr : RefOk s.W (.slot arraySpineKey sp) := href _ (by
        rw [Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r => have := roleAt_lt hro; omega
    | _ => simp [fieldsOf] at hlk
  have htr : isConfined (trunc s'.n hadm.1 s.W) sp = false := by simpa [isConfined_trunc] using hsp_nc
  rw [WExt_isConfined hadm.2 (by simp [hlenW, hsp_lt]), htr]

/-- Normal-exit soundness of `PublicSpinesAt`. -/
theorem checkNode_sound_publicSpines {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hpspines : PublicSpinesAt conf l ρ s.W)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hplain_pc : (publicCellsBoundedWrite G images c node stepK deriv effect = true ∨
        plainNewPushCall G images codes sums c node stepK deriv = true ∨
        publicCellsFreshArr G images codes sums c node stepK deriv = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hpubRet_pc : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      PublicSpinesAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hkeep_all : ∀ x ∈ pre.publicSpines.map (· + 1), PublicSpinesVal s'.W (push v ρ x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact publicSpinesVal_preserve hadm (hρ_ok y) (hpspines y hy)
  have hfreshArr_ps : publicCellsFreshArr G images codes sums c node stepK deriv = true →
      PublicSpinesVal s'.W v := by
    intro hfpa
    have hpn := hplain_pc (.inr (.inr hfpa))
    have hlit : isFreshPlainArrLit c.context.length node.expression = true := by
      simp only [publicCellsFreshArr, Bool.and_eq_true] at hfpa; exact hfpa.1
    unfold isFreshPlainArrLit at hlit
    split at hlit
    · rename_i args k1 k2 pi hex
      rw [hex] at hsteps
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlit
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩, _⟩ := hlit
      have hpi_not_lt : ¬(pi < 1) := by omega
      simp only [instantiate, instantiateArgs, ↓reduceIte,
        show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
      obtain ⟨_, hfe, _⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi) (he.1 (pi - 1)) hval hsteps
      intro sp hlk
      have hel : HeapKnowledge.elementsOf v = some sp := by
        cases hv' : v with
        | objAt fs cd oid =>
          rw [hv'] at hlk; simp only [fieldsOf] at hlk; simp [HeapKnowledge.elementsOf, hlk]
        | _ => rw [hv'] at hlk; simp [fieldsOf] at hlk
      have hsp_ge : s.h.length ≤ sp := (hfe sp hel).1
      cases hrl : roleAt s'.W sp with
      | none => simp [isConfined, hrl]
      | some ro => simp [isConfined, hrl, hpn sp hsp_ge ro hrl]
    · cases hlit
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect conf.flatPriv).publicSpines,
      PublicSpinesVal s'.W (push v ρ x) := by
    intro x hx
    simp only [nodePostN, publicSpinesPostN] at hx
    have hmem_if : ∀ (b : Bool), x ∈ (if b = true then 0 :: pre.publicSpines.map (· + 1) else pre.publicSpines.map (· + 1)) →
        (b = true ∧ x = 0) ∨ x ∈ pre.publicSpines.map (· + 1) := by
      intro b hb; cases b <;> simpa using hb
    rcases hmem_if _ hx with ⟨hadd0, rfl⟩ | htl
    · simp only [push]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hadd0
      rcases hadd0 with (hpr | hfa) | ⟨⟨_, _⟩, hnul | hvar⟩
      · exact publicSpinesVal_of_publicCells (publicCellsVal_of_publicValue (hpubRet_pc hpr))
      · exact hfreshArr_ps hfa
      · cases hex : node.expression with
        | nul =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => intro s0 hs0; simp [fieldsOf] at hs0
          | next st _ => exact absurd st (value_no_step rfl)
        | undef =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => intro s0 hs0; simp [fieldsOf] at hs0
          | next st _ => exact absurd st (value_no_step rfl)
        | _ => rw [hex] at hnul; simp [isNullishTerm] at hnul
      · cases hex : node.expression with
        | var i =>
          rw [hex] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => exact publicSpinesVal_preserve hadm (hρ_ok i) (hpspines i hvar.2)
          | next st _ => exact absurd st (value_no_step (hval_lt i hvar.1))
        | _ => rw [hex] at hvar; simp at hvar
    · exact hkeep_all x htl
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  exact publicSpinesAt_edge hedge hpost

end Check

/-! ## Untrusted confinement proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def maxNatList (xs : List Nat) : Nat :=
  xs.foldl (fun m x => if x > m then x else m) 0

def sortDedup (xs : List Nat) : List Nat :=
  (xs.mergeSort (· ≤ ·)).eraseDups

def sortedInterAux : List Nat → List Nat → List Nat → List Nat
  | [], _, acc | _, [], acc => acc.reverse
  | x :: xs, y :: ys, acc =>
    if x == y then sortedInterAux xs ys (x :: acc)
    else if x < y then sortedInterAux xs (y :: ys) acc
    else sortedInterAux (x :: xs) ys acc
termination_by a b _ => a.length + b.length

def sortedUnionAux : List Nat → List Nat → List Nat → List Nat
  | [], ys, acc => acc.reverse ++ ys
  | xs, [], acc => acc.reverse ++ xs
  | x :: xs, y :: ys, acc =>
    if x == y then sortedUnionAux xs ys (x :: acc)
    else if x < y then sortedUnionAux xs (y :: ys) (x :: acc)
    else sortedUnionAux (x :: xs) ys (y :: acc)
termination_by a b _ => a.length + b.length

def listInter (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ | _, [] => []
  | _, _ => sortedInterAux a b []

def listUnion (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | _, _ => sortedUnionAux a b []

def edgeSrcIndices (pushed : Bool) (mapping : Mapping) (dstWidth : Nat) : Array Nat :=
  let offset := if pushed then 0 else 1
  match mapping with
  | none => Array.ofFn (n := dstWidth) fun j => j.val + offset
  | some slots =>
    let arr := slots.toArray
    Array.ofFn (n := dstWidth) fun j => arr.getD j.val 0 + offset

def markBits (bits : Array UInt16) (xs : List Nat) (bit : UInt16) : Array UInt16 :=
  xs.foldl (fun b x => if h : x < b.size then b.set x (b[x] ||| bit) else b) bits

def mapOutFast (post : NodeConf) (srcWidth : Nat) (srcIdx : Array Nat) : NodeConf := Id.run do
  let dstWidth := srcIdx.size
  if dstWidth == 0 then return {}
  let sz := srcWidth + 1
  let mut bits : Array UInt16 := Array.replicate sz 0
  if !post.owned.isEmpty then bits := markBits bits post.owned 1
  if !post.ownedArr.isEmpty then bits := markBits bits post.ownedArr 2
  if !post.ownedSpines.isEmpty then bits := markBits bits post.ownedSpines 4
  if !post.holders.isEmpty then bits := markBits bits post.holders 8
  if !post.publicSlots.isEmpty then bits := markBits bits post.publicSlots 16
  if !post.freshFields.isEmpty then bits := markBits bits post.freshFields 32
  if !post.directPublic.isEmpty then bits := markBits bits post.directPublic 64
  if !post.noConfined.isEmpty then bits := markBits bits post.noConfined 128
  if !post.modConfined.isEmpty then bits := markBits bits post.modConfined 256
  if !post.publicCells.isEmpty then bits := markBits bits post.publicCells 512
  if !post.modCells.isEmpty then bits := markBits bits post.modCells 1024
  if !post.modClosure.isEmpty then bits := markBits bits post.modClosure 2048
  if !post.publicSpines.isEmpty then bits := markBits bits post.publicSpines 4096
  let mut owned : List Nat := []
  let mut ownedArr : List Nat := []
  let mut ownedSpines : List Nat := []
  let mut holders : List Nat := []
  let mut publicSlots : List Nat := []
  let mut freshFields : List Nat := []
  let mut directPublic : List Nat := []
  let mut noConfined : List Nat := []
  let mut modConfined : List Nat := []
  let mut publicCells : List Nat := []
  let mut modCells : List Nat := []
  let mut modClosure : List Nat := []
  let mut publicSpines : List Nat := []
  for k in [:dstWidth] do
    let j := dstWidth - 1 - k
    let s := srcIdx[j]!
    let b : UInt16 := if s < sz then bits[s]! else 8
    if b != 0 then
      if (b &&& 1) != 0 then owned := j :: owned
      if (b &&& 2) != 0 then ownedArr := j :: ownedArr
      if (b &&& 4) != 0 then ownedSpines := j :: ownedSpines
      if (b &&& 8) != 0 then holders := j :: holders
      if (b &&& 16) != 0 then publicSlots := j :: publicSlots
      if (b &&& 32) != 0 then freshFields := j :: freshFields
      if (b &&& 64) != 0 then directPublic := j :: directPublic
      if (b &&& 128) != 0 then noConfined := j :: noConfined
      if (b &&& 256) != 0 then modConfined := j :: modConfined
      if (b &&& 512) != 0 then publicCells := j :: publicCells
      if (b &&& 1024) != 0 then modCells := j :: modCells
      if (b &&& 2048) != 0 then modClosure := j :: modClosure
      if (b &&& 4096) != 0 then publicSpines := j :: publicSpines
  return NodeConf.mk owned ownedArr ownedSpines holders publicSlots freshFields directPublic noConfined modConfined publicCells modCells modClosure publicSpines

def mapOut (post : NodeConf) (srcWidth : Nat) (pushed : Bool) (mapping : Mapping) (dstWidth : Nat) : NodeConf :=
  mapOutFast post srcWidth (edgeSrcIndices pushed mapping dstWidth)

def mergeConf (a b : NodeConf) : NodeConf :=
  if a == b then a
  else
  { owned := listInter a.owned b.owned
    ownedArr := listInter a.ownedArr b.ownedArr
    ownedSpines := listInter a.ownedSpines b.ownedSpines
    holders := listUnion a.holders b.holders
    publicSlots := listInter a.publicSlots b.publicSlots
    freshFields := listInter a.freshFields b.freshFields
    directPublic := listInter a.directPublic b.directPublic
    noConfined := listInter a.noConfined b.noConfined
    modConfined := listInter a.modConfined b.modConfined
    publicCells := listInter a.publicCells b.publicCells
    modCells := listInter a.modCells b.modCells
    modClosure := listInter a.modClosure b.modClosure
    publicSpines := listInter a.publicSpines b.publicSpines }

/-- Untrusted helper collecting candidate `CallEffects.Effect`s of a call node
(direct invoke, construct, or method invoke `.invoke (.readAt k (.var obj)) _ _`),
matching arity when fixed-arity arrows apply. -/
def callEffectsOfNode (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : List CallEffects.Effect :=
  let t := node.expression
  let nargs : Nat := match t with
    | .invoke _ _ args | .construct _ args => args.length
    | _ => 0
  let filterFixed := fun {α : Type} (argsOf : α → List (Ty ι)) (effOf : α → CallEffects.Effect) (xs : List α) =>
    let exact := xs.filter fun x => (argsOf x).length == nargs
    (if !exact.isEmpty then exact else xs).map effOf
  let filterRest := fun {α : Type} (fixedOf : α → List (Ty ι)) (effOf : α → CallEffects.Effect) (xs : List α) =>
    let fit := xs.filter fun x => (fixedOf x).length ≤ nargs
    (if !fit.isEmpty then fit else xs).map effOf
  let schemeEffects (ty : Ty ι) : List CallEffects.Effect :=
    ty.flatMap fun j =>
      if G.params j then []
      else match G.schemes j with
        | some s =>
          let fa := filterFixed (·.arguments) (·.effect) s.signatures
          if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) s.variadic
        | none => []
  let effectsOfTy (ty : Ty ι) : List CallEffects.Effect :=
    (expand G ty).flatMap (fun cl =>
      match cl with
      | .arrs a v | .callable _ _ a v _ =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | .ctors a v _ _ _ =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | _ => []) ++ schemeEffects ty
  let fromClause (k : PropKey) (cl : PositiveNormalization.Clause (Ty ι)) : List CallEffects.Effect :=
    let fromMethods (ms : List (MethodMembers.Sig (Ty ι))) : List CallEffects.Effect :=
      (ms.filter (·.key == k)).flatMap fun m =>
        let fa := filterFixed (·.arguments) (·.effect) m.calls
        let own := if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) m.rests
        own ++ m.schemes.flatMap schemeEffects
    let fromViews (vs : List (PropKey × Ty ι)) : List CallEffects.Effect :=
      (vs.filter (·.1 == k)).flatMap fun (_, vty) => effectsOfTy vty
    let fromStored (fs : List (PropKey × StorageRole × Ty ι)) : List CallEffects.Effect :=
      (fs.filter (·.1 == k)).flatMap fun (_, _, vty) => effectsOfTy vty
    match cl with
    | .refs f r v _ ms _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .dict f r v _ _ ms _ _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .callable f r _ _ ms => fromMethods ms ++ fromStored f ++ r.flatMap fromStored
    | _ => []
  let effectsOfField (objTy : Ty ι) (k : PropKey) : List CallEffects.Effect :=
    (expand G objTy).flatMap fun cl =>
      let own := fromClause k cl
      let proto := match cl with
        | .refs _ _ v _ _ _ _ | .dict _ _ v _ _ _ _ _ _ =>
          (v.filter (·.1 == CallArguments.protoField)).flatMap fun (_, pty) =>
            (expand G pty).flatMap (fromClause k)
        | _ => []
      own ++ proto
  match t with
  | .invoke (.var fi) _ _ | .construct (.var fi) _ =>
      match c.context[fi]? with | some F => effectsOfTy F | none => []
  | .invoke (.readAt k (.var obj)) _ _ =>
      match c.context[obj]? with | some O => effectsOfField O k | none => []
  | _ => []

/-- Untrusted heuristic for whether a call at `node.expression` is likely to
have a confined normal frame, read from the callee's signature type in `c.context`. -/
def callLikelyConfined (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) : Bool :=
  (callEffectsOfNode G c node).any fun eff =>
    frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
    (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)

/-- Untrusted heuristic for whether a call at `node.expression` is likely to be a
`keepAll` call returning a fresh array region (`freshRegionResult`) or fresh
typed-array view (`freshBufferResult && freshObjectResult`). -/
def callLikelyFreshArr (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Bool :=
  (callEffectsOfNode G c node).any fun eff =>
    eff.schema.normal.frame.all (·.2 == .keep) &&
      (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))

/-- Untrusted heuristic for any closed `EffectSpec` of a call, read from the
callee's signature type in `c.context`. -/
def callLikelySpec (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Option CallEffects.EffectSpec :=
  (callEffectsOfNode G c node).findSome? fun eff =>
    if eff.spec.isSome then PromiseCalls.callerSpec eff node.expression else none

/-- Untrusted heuristic for a call's closed `EffectSpec` mentioning `.modState`,
read from the callee's signature type in `c.context`. -/
def callLikelyModSpec (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Option CallEffects.EffectSpec :=
  (callEffectsOfNode G c node).findSome? fun eff =>
    match eff.spec with
    | some sp => if sp.entries.any (fun e => e.1 == .modState) then PromiseCalls.callerSpec eff node.expression else none
    | none => none

/-- Untrusted heuristic for whether a call at `node.expression` is likely to
have a normal frame keeping every `OldPublic` location unchanged, returning that
frame (as an `EffectSpec` via `ofFootprint`) when present. -/
def callLikelyOldPublicSpec (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) :
    Option CallEffects.EffectSpec :=
  (callEffectsOfNode G c node).findSome? fun eff =>
    if eff.spec.isNone then
      let fr := PromiseCalls.callerFrame eff node.expression
      if frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields fr then
        some (CallEffects.EffectSpec.ofFootprint fr)
      else none
    else none

def callLikelyOldPublic (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) : Bool :=
  (callLikelyOldPublicSpec G c node pre).isSome

/-- Untrusted heuristic for direct-public `@stable` paths (depth `≤ 2`) rooted
at `nc.directPublic` at node claim `c`. -/
def directPathsAtNode (G : NormalGraph ι) (c : PointClaim ι) (nc : NodeConf) : List (Nat × List String) :=
  let stableStrKeys := fun (A : Ty ι) =>
    if G.plainTy A then
      ((expand G A).flatMap fun cl => cl.stableKeys.filterMap fun k => match k with | .str s => some s | _ => none).eraseDups
    else []
  let width := c.context.length
  (nc.directPublic.filter (· < width)).flatMap fun x =>
    let p0 : List (Nat × List String) := [(x, [])]
    let ks1 := match c.context[x]? with
      | some A => (stableStrKeys A).filter fun f => HeapExpressionRules.stableAtOf G c.context x [] f
      | none => []
    let p1 := ks1.map fun f => (x, [f])
    let p2 := ks1.flatMap fun f =>
      let ks2 := match HeapExpressionRules.pathTys G c.context x [f] with
        | some Us => ((Us.flatMap stableStrKeys).eraseDups).filter fun g =>
            HeapExpressionRules.stableAtOf G c.context x [f] g
        | none => []
      ks2.map fun g => (x, [f, g])
    p0 ++ p1 ++ p2

/-- Untrusted proposer mirror of `callRetAliasSlot`: inspects arrows of `c.context[fi]?`
for a return-alias postcondition (`PromiseCalls.sameLinks`). -/
def callLikelyRetAliasSlot (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Option Nat :=
  match node.expression with
  | .invoke (.var fi) _ _ =>
      match c.context[fi]? with
      | some F =>
          let pick (eff : CallEffects.Effect) : Option Nat :=
            (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
              if lk.value > 0 && lk.value - 1 < c.context.length then some (lk.value - 1) else none
          (expand G F).findSome? fun cl => match cl with
            | .arrs arrs rest =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | .callable _ _ arrs rest _ =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | _ => none
      | none => none
  | _ => none

/-- Precomputed per-node static data for `runFixedPoint`, avoiding repeated graph
expansion (`expand G`) across fixed-point iterations and subset trials. -/
structure ProposeNodeMeta where
  width : Nat := 0
  inspect : Bool := false
  isInert : Bool := false
  writeRhsInert : Bool := false
  readStableFrom : Option Nat := none
  isFreshArr : Bool := false
  likelySpec : Option CallEffects.EffectSpec := none
  likelySpecFrame : Option Footprint := none
  retAliasSlot : Option Nat := none
  callFrames : List Footprint := []
  callNoSpecFrames : List Footprint := []
  callSpecs : List CallEffects.EffectSpec := []
  exits : List (Target × Bool) := []
  slotInert : Array Bool := #[]
  isPlainAlloc : Bool := false
  callPreservesCp : Bool := false
  callPreservesCpHeap : Bool := false
  callPublicResult : Bool := false
  callKeepsClosed : Bool := false
  boundedWriteVal : Option Nat := none
  callPlainNewPush : Bool := false
  callKeepsPublicSpines : Bool := false
  enablePubSpines : Bool := false
  deriving Inhabited

def buildProposeNodeMeta (G : NormalGraph ι) (node : Node) (c : PointClaim ι)
    (enableDirectPublic : Bool) (enableNoConfined : Bool := false) : ProposeNodeMeta :=
  let width := c.context.length
  let inspect := Purity.inspectTerm node.expression && checkScope width node.expression
  let isInert := inertTy G c.type
  let writeRhsInert := match node.expression with
    | .writeAt _ (.var _) (.var y) => inertTy G (c.context.getD y [])
    | _ => false
  let readStableFrom := if enableDirectPublic && inspect then
      match node.expression with
      | .readAt (.str f) (.var i) =>
          if i < width && HeapExpressionRules.stableAtOf G c.context i [] f then some i else none
      | _ => none
    else none
  let effs := if inspect then [] else callEffectsOfNode G c node
  let isFreshArr := effs.any fun eff =>
    eff.schema.normal.frame.all (·.2 == .keep) &&
      (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))
  let likelySpec := effs.findSome? fun eff =>
    if eff.spec.isSome then PromiseCalls.callerSpec eff node.expression else none
  let likelySpecFrame := effs.findSome? fun eff =>
    if eff.spec.isSome then some (PromiseCalls.callerFrame eff node.expression) else none
  let retAliasSlot := if effs.isEmpty then none else callLikelyRetAliasSlot G c node
  let callFrames := effs.map fun eff => PromiseCalls.callerFrame eff node.expression
  let callNoSpecFrames := effs.filterMap fun eff =>
    if eff.spec.isNone then some (PromiseCalls.callerFrame eff node.expression) else none
  let callSpecs := effs.filterMap fun eff => PromiseCalls.callerSpec eff node.expression
  let isPlainAlloc := enableNoConfined && isPlainAllocHead node.expression
  let boundedWriteVal := if enableNoConfined || enableDirectPublic then
      match IndexWrites.boundedSlots node.expression with
      | some (a, i, v) => if a < width && i < width && v < width then some v else none
      | none => none
    else none
  let callPreservesCp := enableNoConfined &&
    (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
    effs.any fun eff => eff.preservesClosedPublic && eff.promise.isNone
  let callPreservesCpHeap := enableNoConfined &&
    (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
    effs.any fun eff => eff.preservesClosedPublicHeap && eff.promise.isNone
  let slotInert : Array Bool :=
    if isPlainAlloc || callPreservesCp || boundedWriteVal.isSome ||
        (enableNoConfined && (match node.expression with | .writeAt _ (.var _) _ => true | _ => false)) ||
        ((enableNoConfined || enableDirectPublic) && !effs.isEmpty &&
          (match node.expression with | .invoke .. | .construct .. => true | _ => false)) then
      c.context.toArray.map (inertTy G)
    else #[]
  let callPublicResult := (enableNoConfined || enableDirectPublic) && !effs.isEmpty &&
    (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
    effs.all fun eff => eff.promise.isNone &&
      (eff.publicResult ||
        (eff.preservesClosedPublic && callOperandsInNc width (fun i => slotInert.getD i false) node.expression))
  let callKeepsClosed := enableNoConfined &&
    (likelySpec.any (specKeepsClosedPublic G c.context []) ||
     callNoSpecFrames.any fun fr => specKeepsClosedPublic G c.context [] (CallEffects.EffectSpec.ofFootprint fr))
  let callPlainNewPush := enableDirectPublic && !effs.isEmpty &&
    (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
    effs.all fun eff => eff.plainNewPush && eff.promise.isNone &&
      frameSpinesExtendOnly (PromiseCalls.callerFrame eff node.expression)
  let callKeepsPublicSpines := enableDirectPublic && !effs.isEmpty &&
    effs.all fun eff =>
      match PromiseCalls.callerSpec eff node.expression with
      | some sp => specKeepsPublicSpines sp
      | none => specKeepsPublicSpines (CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff node.expression))
  { width, inspect, isInert, writeRhsInert, readStableFrom, isFreshArr,
    likelySpec, likelySpecFrame, retAliasSlot, callFrames, callNoSpecFrames, callSpecs,
    exits := normalExits node, slotInert, isPlainAlloc, callPreservesCp, callPreservesCpHeap,
    callPublicResult, callKeepsClosed, boundedWriteVal, callPlainNewPush, callKeepsPublicSpines,
    enablePubSpines := enableDirectPublic }

/-- Untrusted per-node post-state mirror of `nodePostN` using precomputed `ProposeNodeMeta`.
When `privOnly = true`, computes only the four private-confinement fields (`owned`,
`ownedArr`, `ownedSpines`, `holders`) and escape flag, skipping the independent
public/module-state fields during allocation-subset search. -/
def proposePostNMeta (node : Node) (m : ProposeNodeMeta)
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (forceNc : Bool := false) (flatPriv : Bool := false)
    (privOnly : Bool := false) : NodeConf × Bool :=
  let width := m.width
  let isInert := m.isInert
  let isConfCall :=
    m.callFrames.any (frameConfined pre.owned pre.ownedArr) ||
    m.callSpecs.any (specConfined pre.owned pre.ownedArr) ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let isFreshArr := m.isFreshArr
  let sh := if pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty && pre.holders.isEmpty then {} else pre.shift
  let unreach := freeSlotsNotIn width 0 pre.holders node.expression
  let (base, esc) :=
    if m.inspect then
      if !flatPriv && isFreshArrObjTerm width pre.ownedSpines node.expression then
        if allocIntoPriv then
          ({ sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if isFreshObjectTerm node.expression && (!flatPriv || (isFlatMakeAt node.expression && unreach)) then
        if allocIntoPriv then
          ({ sh with owned := 0 :: sh.owned, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if !flatPriv && (node.expression matches .arrLit _) then
        if allocIntoPriv then
          ({ sh with ownedSpines := 0 :: sh.ownedSpines, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if !flatPriv && isNullishTerm node.expression && allocIntoPriv then
        ({ sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr }, false)
      else match node.expression with
        | .var i =>
            if i < width then
              ({ owned := if pre.owned.contains i then 0 :: sh.owned else sh.owned
                 ownedArr := if pre.ownedArr.contains i then 0 :: sh.ownedArr else sh.ownedArr
                 ownedSpines := if pre.ownedSpines.contains i then 0 :: sh.ownedSpines else sh.ownedSpines
                 holders := if pre.holders.contains i then 0 :: sh.holders else sh.holders }, false)
            else ({}, true)
        | _ =>
            if unreach then (sh, false)
            else if flatPriv then
              match node.expression with
              | .readAt _ (.var i) => if i < width then (sh, false) else ({}, true)
              | _ => ({}, !(pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty))
            else if isInert then (sh, false)
            else ({ sh with holders := 0 :: sh.holders }, false)
    else if unreach then
      if !flatPriv && isFreshArr && allocIntoPriv then
        ({ sh with ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }, false)
      else (sh, false)
    else if !flatPriv && isConfArrElemWrite width pre node.expression then
      (sh, false)
    else
      match node.expression with
      | .writeAt f (.var x) (.var y) =>
          if f != arraySpineKey && x < width && y < width &&
              (!pre.holders.contains y || (!flatPriv && pre.owned.contains x)) then
            (sh, false)
          else ({}, !(pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty))
      | _ =>
          if !flatPriv && isConfCall then
            (if isInert then sh else { sh with holders := 0 :: sh.holders }, false)
          else ({}, !(pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty))
  if privOnly then
    (base, esc)
  else
    let isOldPubCall := !m.callNoSpecFrames.isEmpty && m.callNoSpecFrames.all (frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields)
    let isModClos := isModClosureCallTerm width pre.modClosure node.expression
    let mSpec := if isModClos then some modClosureSpec else m.likelySpec.orElse fun _ => extraSpec
    let isRetAliasPub := isOldPubCall &&
      match m.retAliasSlot with
      | some a => pre.publicSlots.contains a
      | none => false
    let pub := publicPostNCore width node.expression isInert isOldPubCall mSpec
      (fun _ => m.writeRhsInert) pre isRetAliasPub
    let dpub :=
      if pre.directPublic.isEmpty then []
      else
        let shD := pre.directPublic.map (· + 1)
        let add0 := isInert || pub.contains 0 ||
          (m.inspect && match node.expression with
            | .var i => i < width && pre.directPublic.contains i
            | .readAt (.str _) (.var _) => match m.readStableFrom with
                | some i => pre.directPublic.contains i
                | none => false
            | _ => false)
        if add0 then 0 :: shD else shD
    let ncPost :=
      if !forceNc && pre.noConfined.isEmpty then
        if m.callPublicResult then [0] else []
      else
        let shNc := pre.noConfined.map (· + 1)
        let inNc := fun i => pre.noConfined.contains i || m.slotInert.getD i false
        if m.isPlainAlloc && plainAllocInNc width inNc 0 node.expression then
          0 :: shNc
        else if (match node.expression with
            | .writeAt _ (.var a) b =>
                a < width && match b with
                | .var v => v < width && inNc v
                | .undef | .nul | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
                | _ => false
            | _ => false) then
          0 :: shNc
        else if noConfinedWriteModConfined width pre node.expression then
          0 :: shNc
        else if m.boundedWriteVal.any inNc then
          0 :: shNc
        else if m.inspect then
          if isInert || resPubExpr width pre.noConfined node.expression || readModCell width pre.modCells node.expression then 0 :: shNc else shNc
        else if m.callPreservesCp && callOperandsInNc width inNc node.expression then
          0 :: shNc
        else if m.callPreservesCpHeap || m.callKeepsClosed || isModClos ||
            m.likelySpec.any (fun sp => sp.dflt == .keep && sp.entries.all fun (R, ch) =>
              ch == .keep || R == .modState ||
              match R with | .base (.field x _) | .base (.path x [] _) | .base (.fields x) => pre.modConfined.contains x | _ => false) ||
            m.callNoSpecFrames.any (fun fr => let sp := CallEffects.EffectSpec.ofFootprint fr; sp.dflt == .keep && sp.entries.all fun (R, ch) =>
              ch == .keep || R == .modState ||
              match R with | .base (.field x _) | .base (.path x [] _) | .base (.fields x) => pre.modConfined.contains x | _ => false) then
          let aliasOk := match m.retAliasSlot with
            | some a => pre.noConfined.contains a
            | none => false
          if isInert || aliasOk || m.callPublicResult then 0 :: shNc else shNc
        else []
    let pcPost :=
      if pre.publicCells.isEmpty then
        if m.callPublicResult || isFreshPlainArrLit width node.expression then [0] else []
      else
        let shPc := pre.publicCells.map (· + 1)
        if m.inspect then
          if isNullishTerm node.expression || isFreshPlainArrLit width node.expression then 0 :: shPc
          else match node.expression with
          | .var i => if i < width && pre.publicCells.contains i then 0 :: shPc else shPc
          | _ => shPc
        else if publicCellsWriteField width node.expression then
          shPc
        else if m.boundedWriteVal.isSome then
          shPc
        else if m.callPlainNewPush || isModClos || m.callKeepsPublicSpines then
          if m.callPublicResult then 0 :: shPc else shPc
        else if m.callPublicResult then
          [0]
        else []
    let psPost :=
      if !m.enablePubSpines then []
      else
        let shPs := pre.publicSpines.map (· + 1)
        let add0 := m.callPublicResult || isFreshPlainArrLit width node.expression ||
          (m.inspect && (isNullishTerm node.expression || match node.expression with
            | .var i => i < width && pre.publicSpines.contains i
            | _ => false))
        if add0 then 0 :: shPs else shPs
    ({ base with publicSlots := pub, freshFields := freshFieldsPostN width node.expression pre, directPublic := dpub, noConfined := ncPost, modConfined := modConfinedPostN width node.expression pre, publicCells := pcPost, modCells := modCellsPostN width node.expression pre, modClosure := modClosurePostN width node.expression pre, publicSpines := psPost }, esc)

/-- Run one fixed-point pass for a chosen `allocPriv` set using precomputed
`metas`; returns the converged node table and whether any non-empty confined
set escaped. -/
def buildEdgeSrcs (metas : Array ProposeNodeMeta) : Array (Array (Nat × Array Nat)) :=
  let n := metas.size
  metas.map fun m =>
    (m.exits.filterMap fun (t, pushed) =>
      if t.label < n then
        let dstW := (metas.getD t.label {}).width
        some (t.label, edgeSrcIndices pushed t.mapping dstW)
      else none).toArray

def runFixedPointMeta (nodes : Array Node) (metas : Array ProposeNodeMeta)
    (edgeSrcs : Array (Array (Nat × Array Nat)))
    (start : Nat) (allocPriv : List Nat) (startPublic : List Nat := [])
    (extraCallSpec : Nat → Option CallEffects.EffectSpec := fun _ => none)
    (extraConf : Bool := false) (startDirectPublic : List Nat := [])
    (startNoConfined : List Nat := []) (forceNc : Bool := false)
    (startModConfined : List Nat := [])
    (startPublicCells : List Nat := [])
    (nonViewAt : Option (Nat → Array Bool) := none)
    (startModCells : List Nat := [])
    (flatPriv : Bool := false)
    (startModClosure : List Nat := [])
    (privOnly : Bool := false) : Array NodeConf × Bool := Id.run do
  let n := nodes.size
  let mut allocArr := Array.replicate n false
  for a in allocPriv do
    if a < n then allocArr := allocArr.set! a true
  let mut reached := Array.replicate n false
  let mut inQueue := Array.replicate n false
  let mut queue : Array Nat := #[]
  let mut qHead : Nat := 0
  let mut esc := Array.replicate n false
  let mut tbl : Array NodeConf := Array.replicate n {}
  let mut nvCache : Array (Option (Array Bool)) := if privOnly || nonViewAt.isNone then #[] else Array.replicate n none
  if start < n then
    reached := reached.set! start true
    inQueue := inQueue.set! start true
    queue := queue.push start
    tbl := tbl.set! start (if privOnly then {} else {
      publicSlots := sortDedup startPublic
      directPublic := sortDedup startDirectPublic
      noConfined := sortDedup startNoConfined
      modConfined := sortDedup startModConfined
      publicCells := sortDedup startPublicCells
      modCells := sortDedup startModCells
      modClosure := sortDedup startModClosure
      publicSpines := sortDedup startPublicCells })
  let maxSteps := n * 16 + 64
  for _ in [:maxSteps] do
    if qHead >= queue.size then break
    let l := queue[qHead]!
    qHead := qHead + 1
    inQueue := inQueue.set! l false
    let some node := nodes[l]? | continue
    let m := metas.getD l {}
    let pre := tbl.getD l {}
    let (postN, e) := proposePostNMeta node m pre (allocArr.getD l false) (extraCallSpec l) extraConf forceNc flatPriv privOnly
    esc := esc.set! l e
    for (dst, srcIdx) in edgeSrcs.getD l #[] do
      let out0 := mapOutFast postN m.width srcIdx
      let out ←
        if privOnly || (out0.publicCells.isEmpty && out0.publicSpines.isEmpty) then pure out0
        else match nonViewAt with
          | none => pure out0
          | some f => do
            let nv ← match nvCache[dst]! with
              | some arr => pure arr
              | none =>
                let arr := f dst
                nvCache := nvCache.set! dst (some arr)
                pure arr
            pure { out0 with
              publicCells := out0.publicCells.filter fun j => nv.getD j false
              publicSpines := out0.publicSpines.filter fun j => nv.getD j false }
      if !reached[dst]! then
        reached := reached.set! dst true
        tbl := tbl.set! dst out
        if !inQueue[dst]! then
          inQueue := inQueue.set! dst true
          queue := queue.push dst
      else
        let cur := tbl.getD dst {}
        let merged := mergeConf cur out
        if merged != cur then
          tbl := tbl.set! dst merged
          if !inQueue[dst]! then
            inQueue := inQueue.set! dst true
            queue := queue.push dst
    if let some t := node.handler then
      if t.label < n then
        let cur := tbl.getD t.label {}
        let emptyH : NodeConf := { holders := cur.holders }
        if !reached[t.label]! then
          reached := reached.set! t.label true
          tbl := tbl.set! t.label {}
          if !inQueue[t.label]! then
            inQueue := inQueue.set! t.label true
            queue := queue.push t.label
        else
          let merged := mergeConf cur emptyH
          if merged != cur then
            tbl := tbl.set! t.label merged
            if !inQueue[t.label]! then
              inQueue := inQueue.set! t.label true
              queue := queue.push t.label
  let mut escaped := false
  for l in [:n] do
    if reached[l]! && esc[l]! then
      escaped := true
      break
  return (tbl, escaped)

/-- **Untrusted confinement proposer**: finds locally allocated objects/arrays
that never escape and marks unreachable writing calls as framed, and when
`publicEntry = some mh` is active, also tracks entry-old public slots across
`@state` calls (`modOutsideNodes`). Returns an empty table (`framed = []`) when
no node benefits from framing, keeping zero overhead for ordinary functions.
Where some allocation escapes and `escapedBase` holds, the table owns only the
allocations that never escape (none, where every one escapes), keeping its
public-slot, direct-public and no-confined framing of `@state` calls; without
it, a table whose every allocation escapes owns them all until they escape,
which the polymorphic goals read (`PolyCalls`). -/
def propose (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι)) (start : Nat)
    (publicEntry : Option (List Nat) := none)
    (extraCallSpec : Nat → Option CallEffects.EffectSpec := fun _ => none)
    (forcePublic : Bool := false) (extraConf : Bool := false)
    (enableDirectPublic : Bool := false) (enableNoConfined : Bool := false)
    (preservesPublicParams : Option (Nat × Bool) := none)
    (modConfinedEntry : List Nat := []) (escapedBase : Bool := false)
    (skipAllocs : Bool := false)
    (modCellsEntry : List Nat := []) (modClosureEntry : List Nat := []) : Table := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  let forceNc := preservesPublicParams.isSome
  let useNc := (enableNoConfined && publicEntry.isSome) || forceNc
  let hasCall := P.any fun node => match node.expression with
    | .invoke .. | .construct .. => true
    | _ => false
  if !hasCall && !forcePublic && !forceNc then return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false⟩
  let metas : Array ProposeNodeMeta := (List.range n).toArray.map fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => buildProposeNodeMeta G node c enableDirectPublic useNc
    | _, _ => {}
  let hasModCall := publicEntry.isSome && (forcePublic || !modClosureEntry.isEmpty || (List.range n).any fun l =>
    match (metas.getD l {}).likelySpec with
    | some sp => sp.entries.any (fun e => e.1 == .modState)
    | none => false)
  let mut allocs : List Nat := []
  let mut nullNodes : List Nat := []
  if !skipAllocs then
    for l in List.range n do
      let some nd := nodes[l]? | continue
      let e := nd.expression
      if Purity.inspectTerm e then
        if e matches .nul | .undef then
          nullNodes := nullNodes ++ [l]
        else if isFreshObjectTerm e || (e matches .arrLit _) ||
            (match e with
             | .makeAt .absent [k1, k2] [.var _, .var _] => k1 == arraySpineKey && k2 == CallArguments.protoField
             | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
                 k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi
             | _ => false) then
          allocs := allocs ++ [l]
      else if (metas.getD l {}).isFreshArr then
        allocs := allocs ++ [l]
  if allocs.isEmpty && !hasModCall && !forcePublic && !forceNc then return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false⟩
  let edgeSrcs := buildEdgeSrcs metas
  let withNulls := fun (cs : List Nat) => if cs.isEmpty then [] else cs ++ nullNodes
  let startWidth := ((cls[start]?).map (·.context.length)).getD 0
  let startPub : List Nat :=
    if hasModCall then
      match publicEntry with
      | some mh => (List.range startWidth).filter (!mh.contains ·)
      | none => []
    else []
  let startDirPub : List Nat := if enableDirectPublic then startPub else []
  let nonViewAt : Nat → Array Bool := fun dst =>
    match cls[dst]? with
    | some c => c.context.toArray.map (nonViewTy G)
    | none => #[]
  let nonViewOpt : Option (Nat → Array Bool) := if enableDirectPublic then some nonViewAt else none
  let startPubCells : List Nat :=
    if enableDirectPublic && !startPub.isEmpty then
      let nvStart := nonViewAt start
      startPub.filter fun j => nvStart.getD j false
    else []
  let startNc : List Nat :=
    match preservesPublicParams, publicEntry with
    | some _, some mh => (List.range startWidth).filter (!mh.contains ·)
    | some (np, _), none => List.range (min np startWidth)
    | none, _ => if enableNoConfined then startPub else []
  let startMc : List Nat := if useNc then modConfinedEntry.filter (· < startWidth) else []
  let startMCells : List Nat := if forceNc then modCellsEntry.filter (· < startWidth) else []
  let startMClos : List Nat := if hasModCall || forceNc then modClosureEntry.filter (· < startWidth) else []
  let collectPriv := fun (t : Array NodeConf) => Id.run do
    let mut fr : Nat := 0
    let mut out : Nat := 0
    for l in [:n] do
      let some node := nodes[l]? | continue
      if !Purity.inspectTerm node.expression then
        let nc := t.getD l {}
        let hasRealOwned := nc.owned.any (nc.holders.contains ·) || nc.ownedArr.any (nc.holders.contains ·)
        if hasRealOwned then
          let m := metas.getD l {}
          if freeSlotsNotIn m.width 0 nc.holders node.expression then
            fr := fr + 1
          else if m.callFrames.any (frameConfined nc.owned nc.ownedArr) ||
              m.callSpecs.any (specConfined nc.owned nc.ownedArr) ||
              isConfArrElemWrite m.width nc node.expression then
            out := out + 1
    return (fr, out)
  let collect := fun (t : Array NodeConf) => Id.run do
    let mut fr : List Nat := []
    let mut out : List (Nat × Nat) := []
    let mut modOut : List (Nat × CallEffects.EffectSpec) := []
    let mut modOutPaths : List (Nat × List (Nat × List String)) := []
    let mut callFramesOut : List (Nat × Footprint) := []
    for l in List.range n do
      let some node := nodes[l]? | continue
      let nc := t.getD l {}
      let m := metas.getD l {}
      let width := m.width
      if !Purity.inspectTerm node.expression then
        let hasRealOwned := nc.owned.any (nc.holders.contains ·) || nc.ownedArr.any (nc.holders.contains ·)
        if hasRealOwned then
          if freeSlotsNotIn width 0 nc.holders node.expression then
            fr := fr ++ [l]
          else if m.callFrames.any (frameConfined nc.owned nc.ownedArr) ||
              m.callSpecs.any (specConfined nc.owned nc.ownedArr) ||
              isConfArrElemWrite width nc node.expression then
            out := out ++ [(l, width)]
        if hasModCall && (!nc.publicSlots.isEmpty || (enableDirectPublic && !nc.directPublic.isEmpty) ||
            (enableDirectPublic && (!nc.publicCells.isEmpty || !nc.publicSpines.isEmpty)) ||
            (useNc && !nc.noConfined.isEmpty)) then
          let isModClos := isModClosureCallTerm width nc.modClosure node.expression
          let spOpt := if isModClos then some modClosureSpec else
            m.likelySpec <|>
            (m.callNoSpecFrames.findSome? fun fr' =>
              if frameKeepsOldPublic nc.owned nc.ownedArr nc.freshFields fr' then
                let sp := CallEffects.EffectSpec.ofFootprint fr'
                if sp.dflt != .keep || sp.entries.any (·.2 != .keep) then some sp else none
              else none)
          if let some sp := spOpt then
            modOut := modOut ++ [(l, sp)]
            if !isModClos then
              if let some cfr := m.likelySpecFrame then
                if cfr != Footprints.Closed.top.fp then
                  callFramesOut := callFramesOut ++ [(l, cfr)]
            if enableDirectPublic && !nc.directPublic.isEmpty then
              let c := (cls[l]?).getD ⟨[], []⟩
              let dp := directPathsAtNode G c nc
              if !dp.isEmpty then
                modOutPaths := modOutPaths ++ [(l, dp)]
    return (fr, out, modOut, modOutPaths, callFramesOut)
  let runPriv := fun (allocList : List Nat) (flat : Bool) =>
    runFixedPointMeta nodes metas edgeSrcs start allocList [] extraCallSpec extraConf [] [] false [] [] none [] flat [] true
  let mut chosen := allocs
  let mut useFlat := false
  if !allocs.isEmpty then
    let (tbl0, esc0) := runPriv (withNulls allocs) false
    let mut privTbl := tbl0
    if esc0 && allocs.length ≤ 16 then
      chosen := []
      for a in allocs do
        let tryList := chosen ++ [a]
        let (t', e') := runPriv (withNulls tryList) false
        if !e' then
          chosen := tryList
          privTbl := t'
      if chosen.isEmpty && !escapedBase then
        chosen := allocs
        privTbl := tbl0
      else
        let (tBase, _) := runPriv (withNulls chosen) false
        privTbl := tBase
        let (baseF, baseO) := collectPriv privTbl
        let mut bestO := baseO
        let mut bestF := baseF
        for a in allocs do
          if !chosen.contains a then
            let tryList := chosen ++ [a]
            let (t', _) := runPriv (withNulls tryList) false
            let (f', o') := collectPriv t'
            if o' > bestO || (o' == bestO && f' > bestF) ||
                (forcePublic && o' ≥ bestO && f' ≥ bestF) then
              chosen := tryList
              privTbl := t'
              bestO := o'
              bestF := f'
        -- Also try greedy drop-one-at-a-time from `allocs` when there are
        -- multiple fresh-array allocation sites (e.g. multi-branch allocations
        -- assigning to the same local array, which fail single-element addition
        -- due to merge intersection).
        let arrAllocCount := (allocs.filter fun a => (metas.getD a {}).isFreshArr).length
        if arrAllocCount ≥ 2 then
          let mut dropChosen := allocs
          let mut dropTbl := tbl0
          let (dF0, dO0) := collectPriv tbl0
          let mut dropBestO := dO0
          let mut dropBestF := dF0
          for a in allocs do
            let tryList := dropChosen.filter (· != a)
            let (t', _) := runPriv (withNulls tryList) false
            let (f', o') := collectPriv t'
            if o' > dropBestO || (o' == dropBestO && f' > dropBestF) then
              dropChosen := tryList
              dropTbl := t'
              dropBestO := o'
              dropBestF := f'
          if dropBestO > bestO || (dropBestO == bestO && dropBestF > bestF) then
            chosen := dropChosen
            privTbl := dropTbl
    else if esc0 && escapedBase then
      chosen := []
      let (tBase, _) := runPriv [] false
      privTbl := tBase
    if esc0 && !skipAllocs then
      let cellAllocs := allocs.filter fun l =>
        match nodes[l]? with
        | some nd => match nd.expression with
          | .makeAt .absent [.str "value"] [a] => ProgramTyping.isPlainValTerm a
          | _ => false
        | none => false
      if !cellAllocs.isEmpty then
        let (curF, curO) := collectPriv privTbl
        if curO == 0 then
          let (tFlat, escFlat) := runPriv cellAllocs true
          if !escFlat then
            let (fFlat, _) := collectPriv tFlat
            if fFlat > curF then
              chosen := cellAllocs
              useFlat := true
  let finalAllocs := if useFlat then chosen else withNulls chosen
  let (tbl, _) := runFixedPointMeta nodes metas edgeSrcs start finalAllocs startPub extraCallSpec extraConf startDirPub startNc forceNc startMc startPubCells nonViewOpt startMCells useFlat startMClos false
  let (framed, outside, modOutside, modOutsidePaths, callFrameNodesOut) := collect tbl
  if framed.isEmpty && outside.isEmpty && modOutside.isEmpty && !forcePublic && !forceNc then
    return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false⟩
  let mhOpt := if modOutside.isEmpty && !forcePublic && !forceNc then none else publicEntry
  let keepMc := forceNc || !(mhOpt.isNone && !forcePublic)
  let throwOnlyList : List Nat :=
    if !forceNc then []
    else Id.run do
      let mut preds : Array (List Nat) := Array.replicate n []
      let mut canRet : Array Bool := Array.replicate n false
      let mut q : List Nat := []
      for l in [:n] do
        let some node := nodes[l]? | continue
        let isThrow := match node.expression with | .throw _ => true | _ => false
        if !isThrow then
          if node.continuation matches .ret then
            canRet := canRet.set! l true
            q := l :: q
          for (t, _) in normalExits node do
            if t.label < n then
              preds := preds.set! t.label (l :: preds[t.label]!)
        if let some t := node.handler then
          if t.label < n then
            preds := preds.set! t.label (l :: preds[t.label]!)
      while !q.isEmpty do
        match q with
        | [] => break
        | u :: rest =>
          q := rest
          for p in preds[u]! do
            if !canRet[p]! then
              canRet := canRet.set! p true
              q := p :: q
      let mut out : List Nat := []
      for l in [:n] do
        if !canRet[l]! then out := l :: out
      return out
  let throwMask : Array Bool :=
    if throwOnlyList.isEmpty then #[]
    else throwOnlyList.foldl (fun a l => if l < a.size then a.set! l true else a) (Array.replicate n false)
  let tblFinal :=
    let base :=
      if mhOpt.isNone && !forcePublic then
        tbl.map (fun nc => { nc with publicSlots := [], freshFields := [], directPublic := [], publicCells := [], publicSpines := [], noConfined := if forceNc then nc.noConfined else [], modConfined := if keepMc then nc.modConfined else [], modClosure := if keepMc then nc.modClosure else [] })
      else tbl
    if throwOnlyList.isEmpty then base
    else base.mapIdx fun l nc => if throwMask.getD l false then { nc with noConfined := [] } else nc
  let pathsFinal := if mhOpt.isNone && !forcePublic then [] else modOutsidePaths
  let cfFinal := if mhOpt.isNone && !forcePublic then [] else callFrameNodesOut
  return ⟨tblFinal, framed, if useFlat then chosen else withNulls chosen, outside, mhOpt, modOutside, pathsFinal, preservesPublicParams, if keepMc then startMc else [], throwOnlyList, cfFinal, if keepMc && forceNc && !startMc.isEmpty then startMCells else [], if keepMc then startMClos else [], useFlat⟩

/-- Fast untrusted check whether every reachable node of `(P, claims, start)`
passes the callee-side `ClosedPublic` preservation check for `np` entry
parameter slots (`needRes = true` for `preservesPublic`, `needRes = false` for
`preservesPublicHeap`). -/
def proposePreservesPublicOk (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start np : Nat) (publicEntry : Option (List Nat) := none) (modConfinedEntry : List Nat := [])
    (needRes : Bool := true) (modCellsEntry : List Nat := [])
    (modClosureEntry : List Nat := []) : Bool := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  if start >= n then return false
  let startWidth := ((cls[start]?).map (·.context.length)).getD 0
  if np > startWidth then return false
  let mut preds : Array (List Nat) := Array.replicate n []
  let mut canRet : Array Bool := Array.replicate n false
  let mut rq : List Nat := []
  for l in [:n] do
    let some node := nodes[l]? | continue
    let isThrow := match node.expression with | .throw _ => true | _ => false
    if !isThrow then
      if node.continuation matches .ret then
        canRet := canRet.set! l true
        rq := l :: rq
      for (t, _) in normalExits node do
        if t.label < n then
          preds := preds.set! t.label (l :: preds[t.label]!)
    if let some t := node.handler then
      if t.label < n then
        preds := preds.set! t.label (l :: preds[t.label]!)
  while !rq.isEmpty do
    match rq with
    | [] => break
    | u :: rest =>
      rq := rest
      for p in preds[u]! do
        if !canRet[p]! then
          canRet := canRet.set! p true
          rq := p :: rq
  let metas : Array ProposeNodeMeta := (List.range n).toArray.map fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => buildProposeNodeMeta G node c false true
    | _, _ => {}
  let startNc := match publicEntry with
    | some mh => (List.range startWidth).filter (!mh.contains ·)
    | none => List.range np
  let startMc := modConfinedEntry.filter (· < startWidth)
  let startMCells := modCellsEntry.filter (· < startWidth)
  let startMClos := modClosureEntry.filter (· < startWidth)
  let edgeSrcs := buildEdgeSrcs metas
  let (tbl, _) := runFixedPointMeta nodes metas edgeSrcs start [] [] (fun _ => none) false [] startNc true startMc [] none startMCells false startMClos false
  -- Check every reachable node that can reach `.ret` preserves ClosedPublic,
  -- has no handler reaching `.ret`, and (when `needRes`) returns inert or noConfined.
  let mut visited := Array.replicate n false
  let mut queue : List Nat := [start]
  visited := visited.set! start true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | l :: rest =>
      queue := rest
      let some node := nodes[l]? | continue
      if !canRet[l]! then continue
      if let some t := node.handler then
        if t.label < n && canRet[t.label]! then return false
      let m := metas.getD l {}
      let pre := tbl.getD l {}
      let inNc := fun i => pre.noConfined.contains i || m.slotInert.getD i false
      let okStep :=
        (m.isPlainAlloc && plainAllocInNc m.width inNc 0 node.expression) ||
        (match node.expression with
          | .writeAt _ (.var a) b =>
              a < m.width && match b with
              | .var v => v < m.width && inNc v
              | .undef | .nul | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
              | _ => false
          | _ => false) ||
        noConfinedWriteModConfined m.width pre node.expression ||
        m.boundedWriteVal.any inNc ||
        m.inspect ||
        (m.callPreservesCp && callOperandsInNc m.width inNc node.expression) ||
        m.callPreservesCpHeap ||
        m.callKeepsClosed ||
        isModClosureCallTerm m.width pre.modClosure node.expression ||
        m.likelySpec.any (specKeepsClosedPublic G ((cls[l]?).map (·.context) |>.getD []) pre.modConfined) ||
        m.callNoSpecFrames.any (fun fr => specKeepsClosedPublic G ((cls[l]?).map (·.context) |>.getD []) pre.modConfined (CallEffects.EffectSpec.ofFootprint fr))
      if !okStep then return false
      if needRes && (node.continuation matches .ret) then
        let (postN, _) := proposePostNMeta node m pre false none false true
        if !m.isInert && !postN.noConfined.contains 0 then return false
      for (t, _) in m.exits do
        if t.label < n && !visited[t.label]! then
          visited := visited.set! t.label true
          queue := t.label :: queue
  return true

end Propose

end Verification.LocalConfinement
