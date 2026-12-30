module

public import Verification.Verifier.Facts.ConfinementFraming
public import Verification.Model.Denotational.Reach.Confinement
public import Verification.Verifier.Programs.PromiseCalls
public import Verification.Verifier.Programs.Parametricity
public import Verification.Verifier.Programs.GraphCode
public import Verification.Verifier.Programs.CertificateProducer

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
  /-- When `some nArgs`, this table additionally certifies callee-side
  `ClosedOutRef` / `NoPrivRef` preservation (`Effect.noPrivLeak`) for arbitrary
  private sets unreachable from capture slots `≥ nArgs`. -/
  noPrivLeakParams : Option Nat := none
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
runs, including direct-public `@stable` paths (`modOutsidePaths`), closed-public
slots (`noConfined`), and public-spine slots (`publicSpines`). -/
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
    if nc.publicSlots.isEmpty && dpaths.isEmpty && ncList.isEmpty && nc.publicSpines.isEmpty then none
    else some (.modSpec sp nc.publicSlots nc.owned nc.ownedArr nc.freshFields dpaths ncList nc.publicSpines)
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
  | .writeAt _ a b | .arith _ a b | .elemAt a b | .truncSpine a b | .indexAt a b | .merge _ a b | .makeKey a b =>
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
  case truncSpine a b iha ihb =>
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

theorem spineCells_role_elem {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {c : Nat}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hc : some c ∈ spineCells h v) :
    ∃ oc, roleAt W c = some (.owned oc .elem) := by
  have from_spine : ∀ {s : Nat} {r : Role}, roleAt W s = some r → r.kind.isSpine = true →
      some c ∈ entriesAt h (some s) → ∃ oc, roleAt W c = some (.owned oc .elem) := by
    intro s r hrs hsp hm
    obtain ⟨u, hu, hcat, hoku⟩ := hok.2 s r hrs
    simp only [entriesAt, hu, Option.bind_some] at hm
    cases r with
    | mk b os =>
      cases b with
      | arraySpine =>
        obtain ⟨ls, rfl⟩ := hcat
        simp only [spineEntries, Option.getD_some] at hm
        have hr : Ref.elem c ∈ refs (.arr ls) := by
          simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hm, rfl⟩
        exact hoku _ hr
      | viewSpine fmt len buf =>
        obtain ⟨cs, rfl, -⟩ := hcat
        simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hm
        obtain ⟨c', hc', hcc⟩ := hm
        subst hcc
        have hr : Ref.elem c' ∈ refs (.viewSpine fmt buf cs) := by
          simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨c', hc', rfl⟩
        exact hoku _ hr
      | field _ | cell _ | elem | identity => simp [Role.kind, BaseRole.kind, Kind.isSpine] at hsp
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
            | arraySpine | viewSpine _ _ _ => exact from_spine hrs rfl hc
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
          exact from_spine hov rfl hc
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
        exact absurd ((hoa x hx).2.1 m hm') hnp
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm'
        exact absurd ((hoa x hx).1 m hm') hnp
  refine ⟨hkeep, fun x hx => ⟨fun loc hl => .inl ((hoa x hx).1 loc hl), ?_, (hoa x hx).2.2⟩⟩
  intro loc hl
  have hloc_lt : loc < h'.length := spineCells_lt hok' (hρ' x) hl
  have spine_kept : ∀ {s : Nat} {r : Role}, roleAt W s = some r → r.kind.isSpine = true →
      (∀ c, some c ∈ entriesAt h (some s) → Priv c) →
      some loc ∈ entriesAt h' (some s) → Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length) := by
    intro s r hrs hsp hold hc'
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
            cases r with
            | mk b os =>
              cases b with
              | arraySpine => simp only [SlotRole] at hsr; exact absurd hsr hk
              | viewSpine _ _ _ => simp only [SlotRole] at hsr
              | field _ | cell _ | elem | identity => simp [Role.kind, BaseRole.kind, Kind.isSpine] at hsp
          all_goals (rw [hy] at hpair; simp [fieldsOf] at hpair)
        · have hm' := regionSub_mem hsub hrm
          simp only [Region.mem, List.contains_iff_mem] at hm'
          obtain ⟨oc, hel⟩ := spineCells_role_elem hok (hρ y) hm'
          rw [hrs] at hel; cases hel
          simp [Role.kind, BaseRole.kind, Kind.isSpine, Role.owned] at hsp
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
            | arraySpine | viewSpine _ _ _ =>
              exact spine_kept hrs rfl (fun c hc => (hoa x hx).2.1 c (by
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
          exact spine_kept hov rfl (fun c hc => (hoa x hx).2.1 c (by
            simp only [spineCells, hvx, HeapKnowledge.descriptorSpine, List.mem_append]; exact .inr hc)) hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd)

/-! ## Checked per-node confinement transition -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check a step's derivation at the node's claim and step knowledge. -/
def derivChecked (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : ProgramCertificates.Evidence ι) (ownedArr : List Nat := []) : Bool :=
  (ProgramCertificates.claim deriv).term == node.expression &&
    PromiseCalls.intRefines G c.context (ProgramCertificates.claim deriv).context stepK.indices &&
    (ProgramCertificates.checkTreeUsing G images deriv codes sums ||
      PromiseCalls.requiresTree G images stepK codes sums deriv ownedArr)

theorem derivChecked_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : ProgramCertificates.Evidence ι) (ownedArr : List Nat := []) :
    derivChecked (reassign G η) (images.reassign η) codes sums c node stepK deriv ownedArr =
      derivChecked G images codes sums c node stepK deriv ownedArr := by
  simp only [derivChecked, Parametricity.checkTree_reassign, Parametricity.requiresTree_reassign,
    Parametricity.intRefines_reassign]

private theorem preconditionHolds_nil_mono {k : HeapKnowledge.Knowledge} {eff : CallEffects.Effect}
    {t : Tm} {ownedArr : List Nat}
    (h : PromiseCalls.preconditionHolds k eff t [] = true) :
    PromiseCalls.preconditionHolds k eff t ownedArr = true := by
  simp only [PromiseCalls.preconditionHolds, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with hemp | hpc
  · exact .inl hemp
  · right
    cases hcs : PromiseCalls.callSlots t with
    | none => rw [hcs] at hpc; simp at hpc
    | some rs =>
      rw [hcs] at hpc
      simp only [List.all_eq_true] at hpc ⊢
      intro p hp
      have := hpc p hp
      cases hget : rs.2[p]? <;> simp [hget] at this

private theorem requiresApp_nil_mono (G : NormalGraph ι) (images : InstanceImageCheck G)
    (k : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) (ownedArr : List Nat)
    (h : PromiseCalls.requiresApp G images k codes sums p [] = true) :
    PromiseCalls.requiresApp G images k codes sums p ownedArr = true := by
  unfold PromiseCalls.requiresApp at h ⊢
  split at h <;> try cases h
  all_goals
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, preconditionHolds_nil_mono h.2⟩

private theorem requiresTree_nil_mono (G : NormalGraph ι) (images : InstanceImageCheck G)
    (k : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) (ownedArr : List Nat)
    (h : PromiseCalls.requiresTree G images k codes sums p [] = true) :
    PromiseCalls.requiresTree G images k codes sums p ownedArr = true := by
  unfold PromiseCalls.requiresTree at h ⊢
  split at h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, requiresApp_nil_mono G images k codes sums _ ownedArr h.2⟩
  · exact requiresApp_nil_mono G images k codes sums _ ownedArr h

private theorem derivChecked_nil_mono (G : NormalGraph ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (d : ProgramCertificates.Evidence ι) (ownedArr : List Nat)
    (h : derivChecked G images codes sums c node stepK d [] = true) :
    derivChecked G images codes sums c node stepK d ownedArr = true := by
  simp only [derivChecked, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ht | hr
  · exact .inl ht
  · exact .inr (requiresTree_nil_mono G images stepK codes sums d ownedArr hr)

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
      derivChecked G images codes sums c node stepK d pre.ownedArr &&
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

/-- Pure inspection terms that allocate no object/array cells (only reads,
arithmetic, tests, branches, throws, and values), so they never store a holder
reference into a freshly allocated location outside `Priv`. -/
def noAllocInspect : Tm → Bool
  | .var _ => true
  | .letE a b => noAllocInspect a && noAllocInspect b
  | .test _ a => noAllocInspect a
  | .ite c t e => noAllocInspect c && noAllocInspect t && noAllocInspect e
  | .arith _ a b => noAllocInspect a && noAllocInspect b
  | .throw a => noAllocInspect a
  | .lenOf a => noAllocInspect a
  | .readAt _ a => noAllocInspect a
  | .indexAt a key => noAllocInspect a && noAllocInspect key
  | .elemAt a i => noAllocInspect a && noAllocInspect i
  | t => isVal t

theorem noAllocInspect_inspectTerm {t : Tm} (h : noAllocInspect t = true) : Purity.inspectTerm t = true := by
  induction t using Tm.induct
  all_goals
    simp only [noAllocInspect, Purity.inspectTerm, Bool.and_eq_true] at h ⊢
  all_goals first
    | (simp_all; done)
    | (simp [isVal] at h ⊢; done)

/-- Whether a step derivation checks a direct call `.invoke (.var f) _ _` whose
callee slot `f` lies outside `pre.holders` and whose selected direct-call effect
certifies `preservesClosedOut` (`poly = none ∧ noPrivLeak = true`). -/
def noPrivLeakCall (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match node.expression, deriv with
  | .invoke (.var f) _ _, some d =>
      f < c.context.length && !pre.holders.contains f &&
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedAppEffect d with
      | some eff => eff.preservesClosedOut
      | none => false
  | _, _ => false

theorem noPrivLeakCall_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    noPrivLeakCall (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      noPrivLeakCall G images codes sums c node stepK deriv pre := by
  unfold noPrivLeakCall
  cases node.expression with
  | invoke fn _ _ =>
    cases fn with
    | var f =>
      cases deriv with
      | none => rfl
      | some d => simp only [derivChecked_reassign]
    | _ => rfl
  | _ => rfl

/-- Whether `expr` is an element write `x[i] = y` or spine truncation `x.length = k`
on an `ownedArr` slot `x` (with variable or numeric-literal index). -/
def isConfArrElemWrite (width : Nat) (pre : NodeConf) : Tm → Bool
  | .writeAt f (.var x) (.setElem (.readAt f' (.var x')) iv (.var y)) =>
      f == arraySpineKey && f' == arraySpineKey && x == x' &&
      x < width && y < width && pre.ownedArr.contains x &&
      match iv with
      | .var i => i < width
      | .num _ => true
      | _ => false
  | .writeAt f (.var x) (.truncSpine (.readAt f' (.var x')) iv) =>
      f == arraySpineKey && f' == arraySpineKey && x == x' &&
      x < width && pre.ownedArr.contains x &&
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
      derivChecked G images codes sums c node stepK d pre.ownedArr &&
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
`isFreshArrCall`, `flatPriv`, and `isNoPrivLeakCall`. -/
def nodePostNCore (width : Nat) (expr : Tm) (isInert isConfCall : Bool)
    (pre : NodeConf) (allocIntoPriv : Bool) (isFreshArrCall : Bool := false)
    (flatPriv : Bool := false) (isNoPrivLeakCall : Bool := false) : NodeConf :=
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
        else if !flatPriv && isNoPrivLeakCall then
          if isInert then { sh with ownedArr := [] } else { sh with ownedArr := [], holders := 0 :: sh.holders }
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

theorem fieldInertAt_sound {G : NormalGraph ι} {Γ : List (Ty ι)}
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
allocating a fresh plain-new (`owner = none`) spine. -/
def publicSpinesFreshArr (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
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

theorem publicSpinesFreshArr_reassign (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    publicSpinesFreshArr (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      publicSpinesFreshArr G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d =>
    simp only [publicSpinesFreshArr, Parametricity.intRefines_reassign, Parametricity.checkTree_reassign]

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
    publicSpinesFreshArr G images codes sums c node stepK deriv ||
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
  simp only [publicSpinesPostN, callReturnsPublic_reassign, publicSpinesFreshArr_reassign]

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
  let isNplCall := noPrivLeakCall G images codes sums c node stepK deriv pre
  let base := nodePostNCore c.context.length node.expression (inertTy G c.type) isConf pre allocIntoPriv isFreshArr flatPriv isNplCall
  let pub := publicPostN G images codes sums node c stepK deriv pre extraSpec
  { base with
    publicSlots := pub
    freshFields := freshFieldsPostN c.context.length node.expression pre
    directPublic := directPublicPostN G c node.expression pre pub
    noConfined := noConfinedPostN G images codes sums node c stepK deriv pre forceNc effect
    modConfined := modConfinedPostN c.context.length node.expression pre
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
  dst.publicSpines.all (fun j => j < dstWidth && post.publicSpines.contains (idx (slot mapping j)))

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
    pre.publicSpines.all (fun x => x < width && nonViewTy G (c.context.getD x []))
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
        dst.owned.isEmpty && dst.ownedArr.isEmpty && dst.ownedSpines.isEmpty && dst.publicSlots.isEmpty && dst.freshFields.isEmpty && dst.directPublic.isEmpty && dst.noConfined.isEmpty && (dst.modConfined.isEmpty && (dst.modCells.isEmpty && dst.modClosure.isEmpty)) && dst.publicSpines.isEmpty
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
  let nplStepOk :=
    freeSlotsNotIn width 0 pre.holders node.expression ||
    (noAllocInspect node.expression && checkScope width node.expression) ||
    (match node.expression with
     | .writeAt f (.var x) (.var y) =>
         f != arraySpineKey && x < width && y < width && !pre.holders.contains y
     | _ => false) ||
    noPrivLeakCall G images codes sums c node stepK deriv pre
  let nplOk :=
    !conf.noPrivLeakParams.isSome ||
    (!conf.flatPriv &&
      (isThrowOnly ||
        (nplStepOk &&
         (match node.handler with
          | none => true
          | some t => conf.throwOnly.contains t.label))))
  framedOk && outsideOk && modOutsideOk && modPathsOk && normOk && handOk && (pubCertOk && nplOk)

/-- Factored body of `checkNode` taking precomputed per-node call/write summaries
so `checkNodeFast` evaluates `derivChecked` and `boundedWriteCheck` at most once. -/
def checkNodeBody (G : NormalGraph ι) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι)
    (extraSpec : Option CallEffects.EffectSpec) (extraConf : Bool)
    (cFrame : Option Footprint) (mSpec : Option CallEffects.EffectSpec)
    (confCall freshArrCall oldPubCall : Bool) (retAlias : Option Nat)
    (pubRes cpHeap cpCall plainAlloc bwNc freshArrPs nplCall : Bool) : Bool :=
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
    pre.publicSpines.all (fun x => x < width && nonViewTy G (c.context.getD x []))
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
  let psPost :=
    let sh := pre.publicSpines.map (· + 1)
    let add0 := pubRes || freshArrPs ||
      (isInspect && (isNullishTerm node.expression || match node.expression with
        | .var i => i < width && pre.publicSpines.contains i
        | _ => false))
    if add0 then 0 :: sh else sh
  let basePost := nodePostNCore width node.expression isInert
    (confCall || (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))
    pre (conf.allocPriv.contains l) freshArrCall conf.flatPriv nplCall
  let postN : NodeConf :=
    { basePost with
      publicSlots := pubPost
      freshFields := freshFieldsPostN width node.expression pre
      directPublic := dpubPost
      noConfined := ncOpt.getD []
      modConfined := modConfinedPostN width node.expression pre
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
        dst.owned.isEmpty && dst.ownedArr.isEmpty && dst.ownedSpines.isEmpty && dst.publicSlots.isEmpty && dst.freshFields.isEmpty && dst.directPublic.isEmpty && dst.noConfined.isEmpty && (dst.modConfined.isEmpty && (dst.modCells.isEmpty && dst.modClosure.isEmpty)) && dst.publicSpines.isEmpty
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
  let nplStepOk :=
    freeSlotsNotIn width 0 pre.holders node.expression ||
    (noAllocInspect node.expression && checkScope width node.expression) ||
    (match node.expression with
     | .writeAt f (.var x) (.var y) =>
         f != arraySpineKey && x < width && y < width && !pre.holders.contains y
     | _ => false) ||
    nplCall
  let nplOk :=
    !conf.noPrivLeakParams.isSome ||
    (!conf.flatPriv &&
      (isThrowOnly ||
        (nplStepOk &&
         (match node.handler with
          | none => true
          | some t => conf.throwOnly.contains t.label))))
  framedOk && outsideOk && modOutsideOk && modPathsOk && normOk && handOk && (pubCertOk && nplOk)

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
  let dOkClean : Bool :=
    if dOk || pre.ownedArr.isEmpty then dOk
    else match deriv with
      | some d => derivChecked G images codes sums c node stepK d pre.ownedArr
      | none => false
  let effOptClean : Option CallEffects.Effect := match deriv with
    | some d => if dOkClean && ExpressionEffects.selectedOperands d then ExpressionEffects.selectedEffect d else none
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
  let confCall : Bool := match effOptClean with
    | some eff =>
        frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
        (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)
    | none => false
  let freshArrCall : Bool := match effOptClean with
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
  let freshArrPs : Bool :=
    isFreshPlainArrLit width node.expression &&
    match deriv with
    | some d =>
        tyEq && (ProgramCertificates.claim d).term == node.expression &&
        PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
        ProgramCertificates.checkTreeUsing G images d codes sums
    | none => false
  let nplCall : Bool :=
    match node.expression, deriv with
    | .invoke (.var f) _ _, some d =>
        f < width && !pre.holders.contains f && dOk && ExpressionEffects.selectedOperands d &&
        match ExpressionEffects.selectedAppEffect d with
        | some eff => eff.preservesClosedOut
        | none => false
    | _, _ => false
  checkNodeBody G claims conf l node c extraSpec extraConf
    cFrame mSpec confCall freshArrCall oldPubCall retAlias pubRes cpHeap cpCall plainAlloc bwNc freshArrPs nplCall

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
  let dOkClean : Bool :=
    if dOk || pre.ownedArr.isEmpty then dOk
    else match deriv with
      | some d => derivChecked G images codes sums c node stepK d pre.ownedArr
      | none => false
  let effOptClean : Option CallEffects.Effect := match deriv with
    | some d => if dOkClean && ExpressionEffects.selectedOperands d then ExpressionEffects.selectedEffect d else none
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
  have h_dOkClean : dOkClean = (match deriv with
      | some d => derivChecked G images codes sums c node stepK d pre.ownedArr
      | none => false) := by
    cases deriv with
    | none => simp [dOkClean, dOk]
    | some d =>
      simp only [dOkClean, dOk]
      by_cases h1 : derivChecked G images codes sums c node stepK d = true
      · simp [h1, derivChecked_nil_mono G images codes sums c node stepK d pre.ownedArr h1]
      · by_cases hemp : pre.ownedArr.isEmpty = true
        · have hnil : pre.ownedArr = [] := List.isEmpty_iff.mp hemp
          simp [h1, hnil]
        · simp [h1, hemp]
  have h_bwNc : (match effect with
      | some (.boundedWrite a _ v _) =>
          decide (a < width) && decide (v < width) && (pre.noConfined.contains v || inertTy G (c.context.getD v [])) && bwChecked
      | _ => false) =
      noConfinedBoundedWrite G images c node stepK deriv pre effect := by
    cases deriv <;> cases effect with
    | none => simp [noConfinedBoundedWrite]
    | some ef => cases ef <;> simp [noConfinedBoundedWrite, bwChecked, width, pre]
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
  have h_confCall : (match (generalizing := false) effOptClean with
      | some eff =>
          frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) ||
          (PromiseCalls.callerSpec eff node.expression).any (specConfined pre.owned pre.ownedArr)
      | none => false) =
      confinedCallNormal G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOptClean, h_dOkClean, confinedCallNormal]
      by_cases h1 : derivChecked G images codes sums c node stepK d pre.ownedArr = true
      · by_cases h2 : ExpressionEffects.selectedOperands d = true
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
  have h_freshArr : (match (generalizing := false) effOptClean with
      | some eff =>
          frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression) &&
          (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult))
      | none => false) =
      freshArrCallNormal G images codes sums c node stepK deriv pre := by
    cases deriv with
    | none => rfl
    | some d =>
      simp only [effOptClean, h_dOkClean, freshArrCallNormal]
      by_cases h1 : derivChecked G images codes sums c node stepK d pre.ownedArr = true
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
  have h_freshArrPs : (isFreshPlainArrLit width node.expression &&
      match deriv with
      | some d =>
          tyEq && (ProgramCertificates.claim d).term == node.expression &&
          PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
          ProgramCertificates.checkTreeUsing G images d codes sums
      | none => false) =
      publicSpinesFreshArr G images codes sums c node stepK deriv := by
    cases deriv <;> rfl
  have h_nplCall : (match node.expression, deriv with
      | .invoke (.var f) _ _, some d =>
          f < width && !pre.holders.contains f && dOk && ExpressionEffects.selectedOperands d &&
          match ExpressionEffects.selectedAppEffect d with
          | some eff => eff.preservesClosedOut
          | none => false
      | _, _ => false) =
      noPrivLeakCall G images codes sums c node stepK deriv pre := by
    unfold noPrivLeakCall
    cases node.expression with
    | invoke fn _ _ =>
      cases fn with
      | var f => cases deriv <;> rfl
      | _ => rfl
    | _ => rfl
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
        (noConfinedCallPreserves G images codes sums c node stepK deriv pre)
        (noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect)
        (noConfinedBoundedWrite G images c node stepK deriv pre effect)
        (publicSpinesFreshArr G images codes sums c node stepK deriv)
        (noPrivLeakCall G images codes sums c node stepK deriv pre) := rfl
  rw [h_rhs]
  exact congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congr (congrArg
    (checkNodeBody G claims conf l node c extraSpec extraConf)
    h_cFrame) h_mSpec) h_confCall) h_freshArr) h_oldPub) h_retAlias)
    h_pubRes) h_cpHeap) h_cpCall) h_plainAlloc) h_bwNc) h_freshArrPs) h_nplCall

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
  simp only [nodePostN, inertTy_reassign, confinedCallNormal_reassign, freshArrCallNormal_reassign, noPrivLeakCall_reassign,
    publicPostN_reassign, directPublicPostN_reassign, noConfinedPostN_reassign, publicSpinesPostN_reassign]

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (claims : List (PointClaim ι))
    (conf : Table) (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false)
    (effect : Option (HeapExpressionRules.StepEvidence ι)) :
    checkNode (reassign G η) (images.reassign η) codes sums claims conf l node c stepK deriv extraSpec extraConf effect =
      checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect := by
  simp only [checkNode, nodePostN_reassign, noConfinedPostNOpt_reassign, inertTy_reassign, nonViewTy_reassign,
    confinedCallNormal_reassign, noPrivLeakCall_reassign, modCallSpecWith_reassign, callNormalFrame_reassign,
    Parametricity.stableAtOf_reassign]


end Check

end Verification.LocalConfinement
