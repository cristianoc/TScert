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

/-- Whether deterministic per-unit work counting is active for the current
worker request. -/
initialize unitWorkEnabled : IO.Ref Bool ← IO.mkRef false

/-- Fixed-size counter array indexed by `WorkKind.idx` for the current unit
request. -/
initialize unitWorkCounters : IO.Ref (Array Nat) ← IO.mkRef (Array.replicate workKindCount 0)

/-- Lean runtime heartbeat count captured at the start of the current unit
request. -/
initialize unitWorkStartHb : IO.Ref Nat ← IO.mkRef 0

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
