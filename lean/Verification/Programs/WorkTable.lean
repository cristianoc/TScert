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

/-- One subtype query `source <: target` attempted at a refusal site, with its
verdict and the failing arm/member witness when it failed. -/
structure InspectSubtypeCheck where
  source : String
  target : String
  ok : Bool
  witness : Option String := none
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

/-- Per-node subtype checks recorded during the active walk (`inspect-unit` only). -/
initialize inspectNodeSubtypes : IO.Ref (Std.HashMap Nat (Array InspectSubtypeCheck)) ← IO.mkRef {}

/-- Begin capturing structured walk traces for one `inspect-unit` request. -/
def resetInspectWalks : BaseIO Unit := do
  inspectWalks.set #[]
  inspectActiveNode.set none
  inspectNodeSubtypes.set {}
  inspectEnabled.set true

/-- Finish capturing structured walk traces and return them. -/
def takeInspectWalks : BaseIO (Array InspectWalk) := do
  inspectEnabled.set false
  inspectActiveNode.set none
  inspectNodeSubtypes.set {}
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
    let prev ← inspectActiveNode.get
    inspectActiveNode.set (some l)
    let r := f ()
    inspectActiveNode.set prev
    pure r

/-- Logical identity for `f ()`; scopes `inspectActiveNode` to `some l` while
visiting node `l` under `inspect-unit`, with zero overhead otherwise. -/
@[implemented_by withInspectNodeImpl] def withInspectNode {α : Type} (_l : Nat) (f : Unit → α) : α :=
  f ()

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
