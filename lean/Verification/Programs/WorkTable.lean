module

public import Std.Data.HashMap

@[expose] public section

/-! The work table of a profiled process (`TSCERT_PROFILE`,
docs/drafts/on-demand-processing.md, "Accounting") and deterministic per-unit
work counters (`docs/drafts/deterministic-work-metric.md`): measurements that
no verification result reads. -/
namespace Verification.SinglePass

/-- Whether `timedKind` and `work` measure (`TSCERT_PROFILE`): off, they run
`f` alone. -/
initialize profiling : IO.Ref Bool ← IO.mkRef false

/-- Whether each walk prints its nodes and the facts at each (`TSCERT_DUMP`,
`dumpWalk`): text for reading, which no result reads. -/
initialize dumping : IO.Ref Bool ← IO.mkRef false

/-- The work of the process by kind and item: for each `kind` and `item` (a
function or file of a source, `<sha256 prefix>#<unit>`), how many times it
was done, its nanoseconds, and its nanoseconds outside the work nested in it:
a measurement. -/
initialize workTable : IO.Ref (Std.HashMap (String × String) (Nat × Nat × Nat)) ← IO.mkRef {}

/-- Each open work's item and the nanoseconds of the work nested in it,
innermost first. -/
initialize workNested : IO.Ref (List (String × Nat)) ← IO.mkRef []

/-- The kinds of the works open, innermost first, each with the sequence
number of its opening in the process: the context a graph run is recorded
in (`runRecorded`). -/
initialize workStack : IO.Ref (List String) ← IO.mkRef []

/-- The works opened in the process so far. -/
initialize workSeq : IO.Ref Nat ← IO.mkRef 0

/-- Algorithmic work axes counted deterministically per unit check, outside
`TSCERT_PROFILE` and independent of wall-clock or CPU timing. -/
inductive WorkKind where
  | graphRuns
  | graphSteps
  | proposalRuns
  | subtypeChecks
  | subtypeSteps
  | narrowSlices
  | elaborationRuns
  | rowTableRows
  deriving Repr, BEq

def WorkKind.idx : WorkKind → Nat
  | .graphRuns => 0
  | .graphSteps => 1
  | .proposalRuns => 2
  | .subtypeChecks => 3
  | .subtypeSteps => 4
  | .narrowSlices => 5
  | .elaborationRuns => 6
  | .rowTableRows => 7

def workKindCount : Nat := 8

/-- Deterministic work measurement for one `check-unit` request: Lean runtime
heartbeats (small-object allocations), incoming JSON bytes, and the eight
algorithmic work counters. -/
structure UnitWork where
  heartbeats : Nat
  jsonBytesIn : Nat
  graphRuns : Nat
  graphSteps : Nat
  proposalRuns : Nat
  subtypeChecks : Nat
  subtypeSteps : Nat
  narrowSlices : Nat
  elaborationRuns : Nat
  rowTableRows : Nat
  deriving Repr, BEq

/-- A single rendered fact captured during walk inspection (`inspect-unit`). -/
structure InspectFact where
  kind : String
  text : String
  conditional : Bool := false
  deriving Repr, BEq, Inhabited

/-- A type-predicate / narrowing implication (`if slot #test is true ⇒ slot #target : type`). -/
structure InspectImplication where
  test : Nat
  target : Nat
  type : String
  deriving Repr, BEq, Inhabited

/-- One processed CFG edge of an inspected walk, including whether it is reachable (`meets`)
and any facts gained or dropped across the edge (e.g. slot projection or branch narrowing). -/
structure InspectEdge where
  source : Nat
  target : String
  targetLabel : Nat := 0
  pushed : Bool
  meets : Bool
  carried : List InspectImplication := []
  factsAdded : List InspectFact := []
  factsDropped : List InspectFact := []
  deriving Repr, BEq, Inhabited

/-- One subtype query `source <: target` observed during `inspect-unit`, with its
verdict, failing union-arm witness, provenance (`origin`), and whether it came
from a speculative `pool` operand retry (`speculative`). -/
structure InspectSubtypeCheck where
  source : String
  target : String
  ok : Bool
  witness : Option String := none
  origin : Option String := none
  rule : Option String := none
  speculative : Bool := false
  deriving Repr, BEq, Inhabited

/-- One arithmetic, bounds, precondition, postcondition, or edge-fact premise
checked at a refusal site. -/
structure InspectPremiseCheck where
  kind : String
  text : String
  ok : Bool
  detail : Option String := none
  deriving Repr, BEq, Inhabited

/-- Structured explanation of why the walk stopped at `stopNode`. -/
structure InspectStopDetail where
  phase : String
  expected : Option String := none
  subtypes : List InspectSubtypeCheck := []
  premises : List InspectPremiseCheck := []
  deriving Repr, BEq, Inhabited

/-- One lowered calculus node and its single-pass walk state for `inspect-unit`. -/
structure InspectNode where
  id : Nat
  term : String
  ssaTerm : Option String := none
  continuation : String
  handler : Option String := none
  liveSlots : Option (List Nat) := none
  visited : Bool := false
  entryNames : List Nat := []
  resultName : Option Nat := none
  slotsAfter : List (Nat × Nat) := []
  resultType : Option String := none
  factsEntry : List InspectFact := []
  factsAdded : List InspectFact := []
  factsDropped : List InspectFact := []
  factsAfter : List InspectFact := []
  implies : List InspectImplication := []
  subtypes : List InspectSubtypeCheck := []
  bounded : Bool := false
  returned : Bool := false
  deriving Repr, BEq, Inhabited

/-- Structured walk trace captured when `inspectEnabled` is active (`inspect-unit`). -/
structure InspectWalk where
  nodeCount : Nat := 0
  visited : Nat := 0
  nodes : Array InspectNode := #[]
  edges : Array InspectEdge := #[]
  stopNode : Option Nat := none
  stopReason : Option String := none
  stopDetail : Option InspectStopDetail := none
  deriving Repr, BEq, Inhabited

/-- Whether deterministic per-unit work counting is active for the current
worker request. -/
initialize unitWorkEnabled : IO.Ref Bool ← IO.mkRef false

/-- Fixed-size counter array indexed by `WorkKind.idx` for the current unit
request. -/
initialize unitWorkCounters : IO.Ref (Array Nat) ← IO.mkRef (Array.replicate workKindCount 0)

/-- Lean runtime heartbeat count captured at the start of the current unit
request. -/
initialize unitWorkStartHb : IO.Ref Nat ← IO.mkRef 0

/-- Whether structured walk capture is active (`inspect-unit` only). -/
initialize inspectEnabled : IO.Ref Bool ← IO.mkRef false

/-- Walks captured during the current `inspect-unit` request. -/
initialize inspectWalks : IO.Ref (Array InspectWalk) ← IO.mkRef #[]

/-- Node currently being visited during an `inspect-unit` walk (`none` on the
normal verification path, so `CertificateProducer.observeSubtypeQuery` is a
single `IO.Ref.get` check with zero allocations). -/
initialize inspectActiveNode : IO.Ref (Option Nat) ← IO.mkRef none

/-- Slot value names (`vK`) on entry to the active node during `inspect-unit`. -/
initialize inspectActiveNames : IO.Ref (List Nat) ← IO.mkRef []

/-- Current provenance label (e.g. `"receiver"`, `"arg #0"`, `"elemStr on v3[v6]"`)
for subtype queries observed during `inspect-unit`. -/
initialize inspectSubtypeOrigin : IO.Ref (Option String) ← IO.mkRef none

/-- Current exact catalog rule name (e.g. `"elemStr"`, `"app"`, `"boundedRead"`)
for subtype queries observed during `inspect-unit`. -/
initialize inspectSubtypeRule : IO.Ref (Option String) ← IO.mkRef none

/-- Whether the active search branch is a speculative `pool` operand retry
(`inspect-unit` only). -/
initialize inspectSpeculative : IO.Ref Bool ← IO.mkRef false

/-- Per-node subtype checks recorded during the active walk (`inspect-unit` only). -/
initialize inspectNodeSubtypes : IO.Ref (Std.HashMap Nat (Array InspectSubtypeCheck)) ← IO.mkRef {}

/-- Stack of `(mark, failedChecks)` checkpoints for imperative candidate loops
(`directCall`, `exitTypes`) during `inspect-unit`. -/
initialize inspectRollbackStack : IO.Ref (Array (Nat × Array InspectSubtypeCheck)) ← IO.mkRef #[]

/-- Begin capturing structured walk traces for one `inspect-unit` request. -/
def resetInspectWalks : BaseIO Unit := do
  inspectWalks.set #[]
  inspectActiveNode.set none
  inspectActiveNames.set []
  inspectSubtypeOrigin.set none
  inspectSubtypeRule.set none
  inspectSpeculative.set false
  inspectNodeSubtypes.set {}
  inspectRollbackStack.set #[]
  inspectEnabled.set true

/-- Finish capturing structured walk traces and return them. -/
def takeInspectWalks : BaseIO (Array InspectWalk) := do
  inspectEnabled.set false
  inspectActiveNode.set none
  inspectActiveNames.set []
  inspectSubtypeOrigin.set none
  inspectSubtypeRule.set none
  inspectSpeculative.set false
  inspectNodeSubtypes.set {}
  inspectRollbackStack.set #[]
  let ws ← inspectWalks.get
  inspectWalks.set #[]
  pure ws

/-- Record one captured walk if `inspectEnabled` is active. -/
def recordInspectWalk (w : InspectWalk) : BaseIO Unit := do
  if ← inspectEnabled.get then
    inspectWalks.modify (·.push w)

/-- Append one subtype check observed at node `l` during an inspected walk. -/
def recordInspectNodeSubtype (l : Nat) (c : InspectSubtypeCheck) : BaseIO Unit := do
  inspectNodeSubtypes.modify fun m =>
    let cur := m.getD l #[]
    m.insert l (cur.push c)

/-- Consume and clear the per-node subtype checks recorded for the current walk. -/
def takeInspectNodeSubtypes : BaseIO (Std.HashMap Nat (Array InspectSubtypeCheck)) := do
  let m ← inspectNodeSubtypes.get
  inspectNodeSubtypes.set {}
  pure m

/-- Run an inspection-only computation without perturbing `UnitWork` counters. -/
def withoutUnitWork {α : Type} (f : Unit → α) : BaseIO α := do
  let was ← unitWorkEnabled.get
  if was then unitWorkEnabled.set false
  let r := f ()
  if was then unitWorkEnabled.set true
  pure r

private unsafe def withInspectNodeImpl {α : Type} (l : Nat) (f : Unit → α) : α :=
  unsafeBaseIO do
    if !(← inspectEnabled.get) then
      return f ()
    let prevNode ← inspectActiveNode.get
    let prevNames ← inspectActiveNames.get
    let prevOrigin ← inspectSubtypeOrigin.get
    let prevRule ← inspectSubtypeRule.get
    let prevSpec ← inspectSpeculative.get
    let prevStack ← inspectRollbackStack.get
    inspectActiveNode.set (some l)
    inspectActiveNames.set []
    inspectSubtypeOrigin.set none
    inspectSubtypeRule.set none
    inspectSpeculative.set false
    inspectRollbackStack.set #[]
    let r := f ()
    inspectActiveNode.set prevNode
    inspectActiveNames.set prevNames
    inspectSubtypeOrigin.set prevOrigin
    inspectSubtypeRule.set prevRule
    inspectSpeculative.set prevSpec
    inspectRollbackStack.set prevStack
    pure r

/-- Logical identity for `f ()`; scopes `inspectActiveNode` to `some l` while
visiting node `l` under `inspect-unit`, with zero overhead otherwise. -/
@[implemented_by withInspectNodeImpl]
def withInspectNode {α : Type} (_l : Nat) (f : Unit → α) : α :=
  f ()

private unsafe def setInspectActiveNamesImpl {α : Type} (names : List Nat) (x : α) : α :=
  unsafeBaseIO do
    if (← inspectActiveNode.get).isSome then
      inspectActiveNames.set names
    pure x

/-- Logical identity for `x`; records the node's entry slot names during
`inspect-unit` once `visitEntry` has computed them, avoiding a second
`entryStart` merge and allocating no closure on the hot path. -/
@[implemented_by setInspectActiveNamesImpl]
def setInspectActiveNames {α : Type} (_names : List Nat) (x : α) : α :=
  x

private unsafe def setInspectOriginImpl {α : Type} (origin : Option String) (x : α) : α :=
  unsafeBaseIO do
    if (← inspectActiveNode.get).isSome then
      inspectSubtypeOrigin.set origin
      inspectSubtypeRule.set none
    pure x

/-- Logical identity for `x`; sets or clears `inspectSubtypeOrigin` without
allocating a closure or capturing linear walk state (`σx`) on the hot path. -/
@[implemented_by setInspectOriginImpl]
def setInspectOrigin {α : Type} (_origin : Option String) (x : α) : α :=
  x

/-- Format a composed rule/term provenance label uniformly from an optional outer
role (`"receiver"`, `"arg #k"`, …), the rule name, the formatted term, and
whether the rule is a leaf. -/
def formatRuleOrigin (outer : Option String) (rule tm : String) (isLeaf : Bool) : String :=
  match outer with
  | some role =>
    if isLeaf then s!"{role} ({tm})" else s!"{role}: {rule} on {tm}"
  | none =>
    if isLeaf then s!"{rule} {tm}" else s!"{rule} on {tm}"

private unsafe def withInspectOriginImpl {α : Type} (origin : String) (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSubtypeOrigin.get
      let prevRule ← inspectSubtypeRule.get
      inspectSubtypeOrigin.set (some origin)
      inspectSubtypeRule.set none
      let r := f ()
      inspectSubtypeOrigin.set prev
      inspectSubtypeRule.set prevRule
      pure r

/-- Logical identity for `f ()`; attaches a static provenance label to subtype
queries observed inside `f ()` during `inspect-unit`. -/
@[implemented_by withInspectOriginImpl]
def withInspectOrigin {α : Type} (_origin : String) (f : Unit → α) : α :=
  f ()

private unsafe def withInspectRuleOriginImpl {α : Type} (origin rule : String) (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSubtypeOrigin.get
      let prevRule ← inspectSubtypeRule.get
      inspectSubtypeOrigin.set (some origin)
      inspectSubtypeRule.set (some rule)
      let r := f ()
      inspectSubtypeOrigin.set prev
      inspectSubtypeRule.set prevRule
      pure r

/-- Logical identity for `f ()`; attaches a static provenance label and exact
catalog rule name to subtype queries observed inside `f ()` during `inspect-unit`. -/
@[implemented_by withInspectRuleOriginImpl]
def withInspectRuleOrigin {α : Type} (_origin _rule : String) (f : Unit → α) : α :=
  f ()

private unsafe def withInspectOriginLazyImpl {α : Type} (origin : Unit → String) (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSubtypeOrigin.get
      let prevRule ← inspectSubtypeRule.get
      inspectSubtypeOrigin.set (some (origin ()))
      inspectSubtypeRule.set none
      let r := f ()
      inspectSubtypeOrigin.set prev
      inspectSubtypeRule.set prevRule
      pure r

/-- Logical identity for `f ()`; attaches a lazily formatted provenance label
during `inspect-unit`, with zero string allocation otherwise. -/
@[implemented_by withInspectOriginLazyImpl]
def withInspectOriginLazy {α : Type} (_origin : Unit → String) (f : Unit → α) : α :=
  f ()

private unsafe def withInspectRuleOriginLazyImpl {α : Type} (origin : Unit → String) (rule : String)
    (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSubtypeOrigin.get
      let prevRule ← inspectSubtypeRule.get
      inspectSubtypeOrigin.set (some (origin ()))
      inspectSubtypeRule.set (some rule)
      let r := f ()
      inspectSubtypeOrigin.set prev
      inspectSubtypeRule.set prevRule
      pure r

/-- Logical identity for `f ()`; attaches a lazily formatted provenance label
and exact catalog rule name during `inspect-unit`, with zero allocation otherwise. -/
@[implemented_by withInspectRuleOriginLazyImpl]
def withInspectRuleOriginLazy {α : Type} (_origin : Unit → String) (_rule : String) (f : Unit → α) : α :=
  f ()

private unsafe def withInspectArgOriginImpl {α : Type} (idx : Nat) (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSubtypeOrigin.get
      let prevRule ← inspectSubtypeRule.get
      inspectSubtypeOrigin.set (some s!"arg #{idx}")
      inspectSubtypeRule.set none
      let r := f ()
      inspectSubtypeOrigin.set prev
      inspectSubtypeRule.set prevRule
      pure r

/-- Logical identity for `f ()`; attaches `"arg #{idx}"` provenance during
`inspect-unit` with zero closure or string allocation otherwise. -/
@[implemented_by withInspectArgOriginImpl]
def withInspectArgOrigin {α : Type} (_idx : Nat) (f : Unit → α) : α :=
  f ()

private unsafe def withInspectSpeculativeImpl {α : Type} (f : Unit → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (f ())
    | some _ =>
      let prev ← inspectSpeculative.get
      inspectSpeculative.set true
      let r := f ()
      inspectSpeculative.set prev
      pure r

/-- Logical identity for `f ()`; marks subtype queries inside `f ()` as
speculative `pool` operand retries during `inspect-unit`, with zero overhead
otherwise. -/
@[implemented_by withInspectSpeculativeImpl]
def withInspectSpeculative {α : Type} (f : Unit → α) : α :=
  f ()

/-- Current subtype-log length for node `l` (transactional checkpoint). -/
def inspectSubtypesMark (l : Nat) : BaseIO Nat := do
  return ((← inspectNodeSubtypes.get).getD l #[]).size

/-- Extract and shrink away subtype checks recorded for node `l` since `mark`. -/
def inspectSubtypesTakeFrom (l mark : Nat) : BaseIO (Array InspectSubtypeCheck) := do
  let m ← inspectNodeSubtypes.get
  let cur := m.getD l #[]
  if cur.size ≤ mark then
    return #[]
  let taken := cur.extract mark cur.size
  inspectNodeSubtypes.set (m.insert l (cur.shrink mark))
  return taken

/-- Restore previously rolled-back `failed` checks before checks added since `mark`. -/
def inspectSubtypesRestore (l mark : Nat) (failed : Array InspectSubtypeCheck) : BaseIO Unit := do
  if failed.isEmpty then return ()
  let m ← inspectNodeSubtypes.get
  let cur := m.getD l #[]
  let tail := cur.extract mark cur.size
  inspectNodeSubtypes.set (m.insert l ((cur.shrink mark) ++ failed ++ tail))

private unsafe def withInspectChoiceImpl {α : Type} (ok : α → Bool)
    (first : Unit → α) (second : Unit → α → α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure (second () (first ()))
    | some l =>
      let mark ← inspectSubtypesMark l
      let r1 := first ()
      if ok r1 then
        pure (second () r1)
      else
        let failed1 ← inspectSubtypesTakeFrom l mark
        let r2 := second () r1
        if !ok r2 then
          inspectSubtypesRestore l mark failed1
        pure r2

/-- Logical identity for `second () (first ())`; during `inspect-unit`, drops
subtype checks from a failed first branch whenever the second branch succeeds,
and restores them in order when both fail. -/
@[implemented_by withInspectChoiceImpl]
def withInspectChoice {α : Type} (_ok : α → Bool) (first : Unit → α) (second : Unit → α → α) : α :=
  second () (first ())

private unsafe def inspectPushScopeImpl {α : Type} (x : α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure x
    | some l =>
      let mark ← inspectSubtypesMark l
      inspectRollbackStack.modify (·.push (mark, #[]))
      pure x

/-- Logical identity for `x`; opens a subtype-rollback checkpoint for an
imperative candidate loop during `inspect-unit`, zero closures on the hot path. -/
@[implemented_by inspectPushScopeImpl]
def inspectPushScope {α : Type} (x : α) : α := x

private unsafe def inspectRollbackStepImpl {α : Type} (x : α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure x
    | some l =>
      let st ← inspectRollbackStack.get
      if h : st.size > 0 then
        let idx := st.size - 1
        let (mark, failed) := st[idx]
        let taken ← inspectSubtypesTakeFrom l mark
        if !taken.isEmpty then
          inspectRollbackStack.set (st.set idx (mark, failed ++ taken))
      pure x

/-- Logical identity for `x`; rolls back subtype checks recorded by a failed
candidate attempt into the enclosing checkpoint, zero closures on the hot path. -/
@[implemented_by inspectRollbackStepImpl]
def inspectRollbackStep {α : Type} (x : α) : α := x

private unsafe def inspectPopScopeImpl {α : Type} (succeeded : Bool) (x : α) : α :=
  unsafeBaseIO do
    match ← inspectActiveNode.get with
    | none => pure x
    | some l =>
      let st ← inspectRollbackStack.get
      if h : st.size > 0 then
        let (mark, failed) := st[st.size - 1]
        inspectRollbackStack.set st.pop
        if !succeeded then
          inspectSubtypesRestore l mark failed
      pure x

/-- Logical identity for `x`; closes a subtype-rollback checkpoint, discarding
failed candidate checks when `succeeded = true` and restoring them in order
otherwise. Zero closures on the hot path. -/
@[implemented_by inspectPopScopeImpl]
def inspectPopScope {α : Type} (_succeeded : Bool) (x : α) : α := x

private def bumpCounter (k : WorkKind) (n : Nat) : BaseIO Unit := do
  if ← unitWorkEnabled.get then
    let idx := k.idx
    unitWorkCounters.modify fun arr =>
      if h : idx < arr.size then arr.set idx (arr[idx] + n) h else arr

/-- Begin deterministic work accounting for one unit request. -/
def resetUnitWork : BaseIO Unit := do
  unitWorkCounters.set (Array.replicate workKindCount 0)
  let hb ← IO.getNumHeartbeats
  unitWorkStartHb.set hb
  unitWorkEnabled.set true

/-- Finish deterministic work accounting for one unit request and return the
captured `UnitWork`. -/
def snapshotUnitWork (jsonBytesIn : Nat) : BaseIO UnitWork := do
  unitWorkEnabled.set false
  let hbEnd ← IO.getNumHeartbeats
  let hbStart ← unitWorkStartHb.get
  let arr ← unitWorkCounters.get
  pure {
    heartbeats := hbEnd - hbStart
    jsonBytesIn
    graphRuns := arr.getD WorkKind.graphRuns.idx 0
    graphSteps := arr.getD WorkKind.graphSteps.idx 0
    proposalRuns := arr.getD WorkKind.proposalRuns.idx 0
    subtypeChecks := arr.getD WorkKind.subtypeChecks.idx 0
    subtypeSteps := arr.getD WorkKind.subtypeSteps.idx 0
    narrowSlices := arr.getD WorkKind.narrowSlices.idx 0
    elaborationRuns := arr.getD WorkKind.elaborationRuns.idx 0
    rowTableRows := arr.getD WorkKind.rowTableRows.idx 0
  }

private unsafe def tickImpl (k : WorkKind) (n : Nat) {α : Type} (x : α) : α :=
  if !(unsafeBaseIO unitWorkEnabled.get) then x else
  unsafeBaseIO do
    let idx := k.idx
    unitWorkCounters.modify fun arr =>
      if h : idx < arr.size then arr.set idx (arr[idx] + n) h else arr
    pure x

/-- Identity in Lean's logic; at runtime increments the deterministic counter
`k` by `n` when per-unit work counting is active. -/
@[implemented_by tickImpl] def tick (_k : WorkKind) (_n : Nat) {α : Type} (x : α) : α := x

@[simp] theorem tick_eq (k : WorkKind) (n : Nat) {α : Type} (x : α) : tick k n x = x := rfl

private def isElaborationWorkKind (kind : String) : Bool :=
  kind == "prepare: elaboration" || kind == "walk: instances" || kind == "walk: retype"

/-- `f ()` timed as work on `item`, its row's kind computed from its result
(`kindOf`): the row is counted, its nanoseconds and those outside the work
nested in it added. -/
private unsafe def workKindImpl {α : Type} (name : String) (kindOf : α → String) (item : String) (f : Unit → α) :
    IO α := do
  let seq ← workSeq.modifyGet fun n => (n, n + 1)
  workNested.modify ((item, 0) :: ·)
  workStack.modify ((s!"{name}@{seq}") :: ·)
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  let inner ← workNested.modifyGet fun | (_, n) :: rest => (n, rest) | [] => (0, [])
  workStack.modify fun | _ :: rest => rest | [] => []
  let d := t1 - t0
  workNested.modify fun | (i, n) :: rest => (i, n + d) :: rest | [] => []
  let kind := kindOf a
  workTable.modify fun m =>
    let (c, t, s) := m.getD (kind, item) (0, 0, 0)
    m.insert (kind, item) (c + 1, t + d, s + (d - inner))
  pure a

private unsafe def workImpl {α : Type} (kind item : String) (f : Unit → α) : α :=
  let prof := unsafeBaseIO profiling.get
  let countElab := isElaborationWorkKind kind && unsafeBaseIO unitWorkEnabled.get
  if !prof && !countElab then f ()
  else if !prof then
    unsafeBaseIO do
      bumpCounter .elaborationRuns 1
      pure (f ())
  else
  match unsafeIO (do
      if countElab then bumpCounter .elaborationRuns 1
      let seq ← workSeq.modifyGet fun n => (n, n + 1)
      workNested.modify ((item, 0) :: ·)
      workStack.modify ((s!"{kind}@{seq}") :: ·)
      let t0 ← IO.monoNanosNow
      let a ← IO.lazyPure f
      let t1 ← IO.monoNanosNow
      let inner ← workNested.modifyGet fun | (_, n) :: rest => (n, rest) | [] => (0, [])
      workStack.modify fun | _ :: rest => rest | [] => []
      let d := t1 - t0
      workNested.modify fun | (i, n) :: rest => (i, n + d) :: rest | [] => []
      workTable.modify fun m =>
        let (c, t, s) := m.getD (kind, item) (0, 0, 0)
        m.insert (kind, item) (c + 1, t + d, s + (d - inner))
      pure a) with
  | .ok a => a
  | .error _ => f ()

/-- `f ()`, recorded as one `kind` of work on `item` where profiling. -/
@[implemented_by workImpl] def work {α : Type} (_kind _item : String) (f : Unit → α) : α := f ()

private unsafe def workWithinImpl {α : Type} (kind : String) (f : Unit → α) : α :=
  if !(unsafeBaseIO profiling.get) then f () else
  match unsafeBaseIO workNested.get with
  | (item, _) :: _ => workImpl kind item f
  | [] => f ()

/-- `f ()`, recorded as one `kind` of work on the item of the innermost
work open around it, where profiling: work nested in a function's walk, such
as the walk's rounds over its body, counted on that function. -/
@[implemented_by workWithinImpl] def workWithin {α : Type} (_kind : String) (f : Unit → α) : α := f ()

/-- A string's digest: a 64-bit hash, in hexadecimal. -/
def digestOf (s : String) : String :=
  let h := hash s
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - hex.length) ++ hex

private unsafe def runRecordedImpl {α : Type} (purpose route : String) (digests : Unit → String × String)
    (visits : α → Nat) (f : Unit → α) : α :=
  let prof := unsafeBaseIO profiling.get
  let countWork := unsafeBaseIO unitWorkEnabled.get
  if !prof && !countWork then f ()
  else if !prof then
    unsafeBaseIO do
      let a := f ()
      bumpCounter .graphRuns 1
      bumpCounter .graphSteps (visits a)
      if purpose == "propose-walk" then bumpCounter .proposalRuns 1
      pure a
  else
  match unsafeIO (do
      let item := match ← workNested.get with
        | (i, _) :: _ => i
        | [] => ""
      let (body, whole) ← workKindImpl "account: run digest" (fun _ => "account: run digest") item fun _ => digests ()
      let stack ← workStack.get
      let seq ← workSeq.modifyGet fun n => (n, n + 1)
      let context := String.intercalate "<" stack
      -- (timed apart from the work around it, which keeps its time: the
      -- row adds no time outside its work)
      let t0 ← IO.monoNanosNow
      let a ← IO.lazyPure f
      let t1 ← IO.monoNanosNow
      if countWork then
        bumpCounter .graphRuns 1
        bumpCounter .graphSteps (visits a)
        if purpose == "propose-walk" then bumpCounter .proposalRuns 1
      let kind := "run: " ++ String.intercalate "\t"
        [toString seq, purpose, route, body, whole, toString (visits a), context]
      workTable.modify fun m =>
        let (c, t, s) := m.getD (kind, item) (0, 0, 0)
        m.insert (kind, item) (c + 1, t + (t1 - t0), s)
      pure a) with
  | .ok a => a
  | .error _ => f ()

/-- **A graph run, recorded** where profiling: `f ()`, its row in the work
table of kind `run: <seq>\t<purpose>\t<route>\t<body>\t<whole>\t<visits>\t<context>`
on the item of the innermost work open around it, where `body` digests the
run's inputs but its bound and `whole` all of them (`digests`, computed
only where profiling, its time a work of its own), `visits` the transfers
it made and `context` the works open around it, innermost first: each run
has an identity, a measurement. -/
@[implemented_by runRecordedImpl] def runRecorded {α : Type} (_purpose _route : String)
    (_digests : Unit → String × String) (_visits : α → Nat) (f : Unit → α) : α := f ()

end Verification.SinglePass
