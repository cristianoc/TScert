-- Claims/Wire.lean defines the strict claim document wire and decoder.
module

import all Init.Util
import all Verification.Source.SourceRequests
public import Verification.Source.Claims.Wire
-- Claims/Diagnostics.lean writes located source and quantified-call diagnostics.
public import Verification.Source.Claims.Diagnostics
-- Claims/Schemes.lean prepares schemes, generic instances and binder rows.
public import Verification.Source.Claims.Schemes
-- Claims/Sites.lean checks claim sites and module initialization order.
public import Verification.Source.Claims.Sites
-- Claims/Preparation.lean lowers source annotations and claims into their equations.
public import Verification.Source.Claims.Preparation
-- Claims/Plans.lean owns the exhaustive certification boundary and frozen plans.
public import Verification.Source.Claims.Plans
-- Claims/Elaboration.lean coordinates source units and reconstructs graph requests.
public import Verification.Source.Claims.Elaboration
-- Claims/Imports.lean plans certified imports: the module runs and the qualified reads.
public import Verification.Source.Claims.Imports
public import Verification.Verifier.Programs.SinglePass
public import Verification.Verifier.Programs.CodeConditions
public import Verification.Verifier.Programs.SinglePassStats
public import Verification.Source.Synthesis.ExitProposals
public import Verification.Source.Claims.CallbackPost

public section

/-! Source claim validation, evidence production and the theorem relating
exact accepted plans to modeled graph safety. -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open EquationGraphs (Tree)

/-- An observation's line: its tag and its record, written where every
effect it holds reads back as one (`EffectCodec.document`), otherwise the
refusal of the whole record naming the place. -/
def observationLine (tag : String) (record : Json) : String :=
  match EffectCodec.document record with
  | .ok j => tag ++ j.compress
  | .error e => tag ++ "refused: " ++ e

/-- The refusal of a spine region at a path of another kind (the note's
§3, "Regions"; `ArgumentPathTracking.regionKindOk`). -/
def kindRefusal : String :=
  "states a spine region at a path whose declared type is no collection type, or a region at an input it does not have or through more than one field: a member of it is not an array, null or undefined"

/-- The located refusal of a footprint a unit claims for its declaration, or
for a closure of its code, that its graph and certificate do not establish:
at the first node the node-by-node bound check refuses, else at the
closure's region, else at the declaration. Search and checking report it
alike. A check that ran out of search rounds is no refusal: it is left to the
exhaustion diagnostic. -/
def footprintRefusal {σ ι : Type} [Labels ι] [StoreView σ ι] (name : String) (namePos : Span)
    (r : SourceRequest σ ι) (c : Response ι) : Option String :=
  let G := RequestJson.graph r.toRequest
  let images := StoreView.images r.types
  let firstBad (B : ProgramTyping.RunBound) (start : Nat) (P : Program) (C : Certificate ι)
      (sourceMap : SourceMap) : Option SourceMapEntry :=
    let facts := GraphCode.inferFresh G images c.readSummaries P C start
    let dead := GraphCode.inferDead G P C B.1.exceptional
    ((P.zip C).zipIdx.find? fun ((node, point), l) =>
      !GraphCode.nodeChecked G images c.readSummaries B.1.normal B.1.exceptional facts dead B.2 l node point).bind
      fun (_, l) => (sourceMap[l]?).bind id
  let refuse (what : String) (pos : Span) :=
    s!"source effect refusal at [{pos.1},{pos.2}): the footprint claimed for {what} is not established by its body"
  -- An async definition's footprint is `top` whatever its body does
  -- (`RequestJson.asyncEffects`): refused at the definition.
  let refuseAsync (what : String) (pos : Span) :=
    s!"source effect refusal at [{pos.1},{pos.2}): the footprint claimed for {what} is not `top`, and an async definition's is"
  if !RequestJson.asyncEffects r.async r.footprint then some (refuseAsync s!"'{name}'" namePos) else
  -- A stated declaration's claim lies within its statement
  -- (`RequestJson.statedWithin`): refused at the definition.
  if !RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated then
    some s!"source effect refusal at [{namePos.1},{namePos.2}): the footprint claimed for '{name}' is not within the effect its result annotation states" else
  let asyncCode := (r.toRequest.codes.zipIdx.find? fun (q, _) =>
    !RequestJson.asyncAdmits q.async q.entry.row.effect).map fun (_, i) =>
      refuseAsync s!"a closure in '{name}'"
        ((((r.codeSources[i]?).bind fun code => sourceMapRegion code.sourceMap).map (·.pos)).getD namePos)
  if asyncCode.isSome then asyncCode else
  let unit := effectResult r c
  if !unit.accepted then
    if unit.exhaustion.isSome then none else
    some (refuse s!"'{name}'" (((firstBad (ProgramTyping.RunBound.ofRequest r.footprint r.onThrow r.fresh) r.start r.program c.certificate
      r.sourceMap).map (·.pos)).getD namePos))
  else
  -- A statement with spine regions: at the first node the regional check
  -- refuses (`regionalResult`), else at the declaration.
  if !(regionalResult r c).accepted then
    let fieldsOk := (r.regional.map fun (_, regions) =>
      GraphCode.ArgumentPathTracking.checkEntryFields G r.inputs regions).getD true
    let place := r.regional.bind fun (Φ, regions) =>
      let P := GraphCode.program (r.program.map (·.expression)) (r.program.map fun n => (n.continuation, n.handler))
      let table := regionTable P c.certificate r.start regions
      let ft := freshTables G images c.readSummaries Φ P c.certificate r.start
      (GraphCode.ArgumentRegionGraph.firstRefusedNode G images c.readSummaries Φ regions table ft
        (r.stated.any (·.onThrow)) P c.certificate).bind fun (_, l) => (r.sourceMap[l]?).bind id
    let pos := (place.map (·.pos)).getD namePos
    let kindsOk := (r.regional.map fun (_, regions) =>
      regions.all (GraphCode.ArgumentPathTracking.regionKindOk G r.inputs)).getD true
    if !kindsOk then
      some s!"source effect refusal at [{namePos.1},{namePos.2}): the frame stated for '{name}' {kindRefusal}"
    else if !fieldsOk then
      some s!"source effect refusal at [{namePos.1},{namePos.2}): the frame stated for '{name}' reads a spine region through a field that is no present stable field of its parameter's type, or through more than one field"
    else
    some s!"source effect refusal at [{pos.1},{pos.2}): the frame stated for '{name}' is not established by its body: a step changes a location outside its spine regions beyond the statement's bound"
  else
    (r.toRequest.codes.zip c.codes).zipIdx.findSome? fun ((q, C), i) =>
      let code := GraphCode.effectCheckedResult G images c.readSummaries q.entry C
      if code.accepted || code.exhaustion.isSome then none else
        let sourceMap := ((r.codeSources[i]?).map (·.sourceMap)).getD []
        let place := (ProgramTyping.codeBound q.entry).bind (fun B =>
            firstBad B q.entry.start (GraphCode.program q.entry.exprs q.entry.conts) C sourceMap) <|>
          sourceMapRegion sourceMap
        some (refuse s!"a closure in '{name}'" ((place.map (·.pos)).getD namePos))

/-! ### A file's units, checked each on its own over one front -/

/-- A unit member's name as a selection names it: a function's name, or
`:init` for the module's initialization (monolithic or per-statement). -/
def memberName (member : String) : String :=
  if member == "init" || member.startsWith "init:" then ":init" else (member.splitOn "@").headD member

/-- The units of a file a selection names: each group with a member it
names, or every group. -/
def Front.selected (fr : Front) (names : Option (List String)) : List Nat :=
  match names with
  | none => fr.leaders
  | some ns =>
    let wanted := Std.HashSet.ofList ns
    let units := fr.units.toArray
    fr.leaders.filter fun i => (fr.group i).any fun j =>
      (units[j]?).any fun (f, _, c) =>
        wanted.contains (memberName (if c.isSome then "init" else s!"{f.name}@{f.namePos.1}"))

/-- `elaborateMember` over the units `wanted` names, by index, only: another
unit's plan is a refusal no check of the wanted units reads. -/
def Front.elaborateSome {ω : Type} (fr : Front) (wanted : Std.HashSet Nat) (retype : Option (Retype ω) := none)
    (instances : Option (Instances ω) := none) (closureSchemes : Option ClosureSchemes := none)
    (schemeEffects : ω → List (Span × CallEffects.Effect) := fun _ => []) :
    EquationStore.State × List (Except String (FunctionPlan EquationStore.State Tree)) :=
  (fr.units.zipIdx.foldl (init := (fr.d.types, #[])) fun (T, plans) (u, i) =>
    if !wanted.contains i then (T, plans.push (.error "not elaborated")) else
    match SinglePass.work "prepare: elaboration" (fr.workItem i) fun _ =>
        elaborateMember fr T u retype instances closureSchemes schemeEffects with
    | .ok (next, plan) => (next, plans.push (.ok plan))
    | .error reason => (T, plans.push (.error reason))).map id (·.toList)

/-- Proposals dropped while settling a member during `PassProposals`: the
head candidates dropped, by label, the implications dropped
`(label, test, target)`, and whether `PassProposals` established the member's
footprint regionally (`preferFallback`). -/
structure SettledDrops where
  cands : List (Nat × List HeapKnowledge.Candidate) := []
  impls : List (Nat × Nat × Nat) := []
  preferFallback : Bool := false
/-- A file's plans over one frozen store: the import plan, the front, the
frozen store, and each unit's plan or refusal, in the front's order. -/
structure FilePlans where
  p : ImportPlan
  fr : Front
  F : EquationStore.Frozen
  plans : List (Except String (FunctionPlan (EquationStore.Checked F.equations F.primitive)
    (EquationStore.CheckedLabel F.equations F.primitive)))
  /-- The types of the file's functions as their callers read them, in the
  store, where the planning lowered them (`fragmentPlansCore`'s
  `interfaceSlots`): a module's interface types. -/
  slots : List (String × Ty (EquationStore.CheckedLabel F.equations F.primitive)) := []
  /-- Non-recursive functions whose own proposal run (`PassProposals.proposeOne`)
  refused at an open plan (`none`), with no forced proposals or stand-ins. -/
  proposalRefused : List String := []
  /-- Proposals dropped while settling during `PassProposals`, by function name,
  applied before the single pass's inferred settling so a member already settled during
  proposal does not re-drop the same facts. -/
  proposalDropped : Std.HashMap String SettledDrops := {}

/-- A group's dependencies on the wire: the groups its members reach, where
its code names a qualified read, the module runs, and the module units the
reads it mentions rest on (`ImportPlan.depends`). -/
def FilePlans.dependencies (f : FilePlans) (group : List Nat) : List String :=
  (f.fr.dependencies group).map f.fr.unitId ++
    (if f.fr.readsQualified group then f.p.modules.map ("module:" ++ ·.location) else []) ++
    -- The module units a read of an import the group's code mentions rests on.
    ((f.p.depends.filter fun (n, _) => group.any fun i => (f.fr.mentions i).contains n).flatMap (·.2)).eraseDups

/-- The first member whose elaboration fails, with its error. -/
def FilePlans.failedElaboration (f : FilePlans) (names : Option (List String)) : Option (Nat × String) :=
  ((f.fr.selected names).flatMap f.fr.group).findSome? fun i =>
    match (f.plans[i]?).getD (.error "no unit") with
    | Except.error reason => some (i, reason)
    | Except.ok _ => none

def FilePlans.elaborationRefusal (f : FilePlans) (names : Option (List String)) : Option String :=
  (f.failedElaboration names).map Prod.snd

/-- An elaboration error at a member of the current file. -/
def FilePlans.beforePass (f : FilePlans) (i : Nat) (located : Bool) (reason : String) : String :=
  if !located || (reason.splitOn " at [").length > 1 then reason else
    match f.fr.units[i]? with
    | some (fn, _, _) => s!"source refusal at [{fn.namePos.1},{fn.namePos.2}): {reason}"
    | none => reason

/-- `produceGroup` and the check of its bundle, nothing encoded (`unchecked`: the
search leaves the graph's check to that check). Search evidence for one group: each member's request searched in turn,
the search's memo kept within the group only; the group's evidence, and its
refusal: the first member's search refused, or the checker's refusal of
what the searches left unchecked; and the account of the candidate
search over the members searched to the end (`CertificateProducer.Answered`):
its passes, the most over one graph, and the candidates it left out. -/
def FilePlans.searchGroup (f : FilePlans) (fuel : Nat) (group : List Nat) (unchecked : Bool) :
    Except String (Bundle (EquationStore.CheckedLabel f.F.equations f.F.primitive)) := Id.run do
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let mut answers : CertificateProducer.Answered G := {}
  let mut cs := #[]
  let mut es := #[]
  let mut failed : Option String := none
  for i in group do
    let searched : Except String (Response _ × List (ProgramCertificates.Evidence _) × CertificateProducer.Answered G) :=
      do
      let (name, namePos, r) := (← (f.plans[i]?).getD (.error s!"no unit {i}")).parts
      let labels := r.searchLabels
      let (e, next) ← ExpressionClaims.produceUsing G I labels (StoreView.valid r.types)
        (StoreView.projection r.types) fuel r.obligations { answers with summaries := #[], summaryAnswers := {} }
      let (rendered, next) := ExpressionClaims.renderKnownUsing G I labels (StoreView.valid r.types)
        r.nodePlans next
      let known := e ++ rendered
      -- A qualified body's checker is stated over the request's own image
      -- check: its search keeps that check, and the request's summaries.
      let (c, kept) ← if r.qualification.isNone then
          RequestJson.produceResponseUsing G I (HeapExpressionRules.Checker.ordinary G I) r.toRequest
            fuel [] known r.sourceMap (some labels) r.assertions r.cuts r.candidates r.codeHints r.checker r.aliases next
            (searched := true) (recheck := some (HeapExpressionRules.Checker.ordinary G)) (unchecked := unchecked)
        else do
          let (c, own) ← RequestJson.produceResponseUsing (RequestJson.graph r.toRequest) (StoreView.images r.types)
            r.checker r.toRequest fuel [] known r.sourceMap (some labels) r.assertions r.cuts r.candidates
            r.codeHints r.checker r.aliases { summaries := next.summaries, summaryAnswers := next.summaryAnswers }
            (searched := true) (unchecked := unchecked)
          pure (c, { next with
            candidatePasses := next.candidatePasses + own.candidatePasses
            candidatePassesMax := max next.candidatePassesMax own.candidatePassesMax
            candidatesLeftOut := next.candidatesLeftOut + own.candidatesLeftOut })
      if let some refusal := footprintRefusal name namePos r c then throw refusal
      return (c, e, kept)
    match searched with
    | .ok (c, e, next) =>
      answers := next
      cs := cs.push c
      es := es.push e
    | .error reason =>
      if failed.isNone then failed := some reason
      cs := cs.push { certificate := [] }
      es := es.push []
  if let some reason := failed then return .error reason
  return .ok (Bundle.mk cs.toList es.toList)

/-- What a graph's statement entries are given beyond their written
assertions and the claims' facts, by label: the implications they hold,
the slots holding a promise goal's input, and the slots holding an input's
entry value a postcondition names. An input of the single pass. -/
structure GivenHeads (ι : Type) where
  implies : Array (List (PromiseCalls.Implication ι)) := #[]
  args : Array (List Nat) := #[]
  inputs : Array (List (Nat × Nat)) := #[]

section
variable {ι : Type} [Labels ι]

def GivenHeads.fromJson (n : Nat) (j : Json) : Except String (GivenHeads ι) := do
  let entries ← j.getArr?
  let mut g : GivenHeads ι := ⟨Array.replicate n [], Array.replicate n [], Array.replicate n []⟩
  for e in entries do
    let l ← e.getObjValAs? Nat "label"
    let xs ← (← e.getObjVal? "implies").getArr?
    let implies ← xs.toList.mapM fun x => do
      pure (⟨← x.getObjValAs? Nat "test", ← x.getObjValAs? Nat "target", ← x.getObjValAs? (Ty ι) "type"⟩ :
        PromiseCalls.Implication ι)
    let args ← e.getObjValAs? (List Nat) "arguments"
    let inputs ← e.getObjValAs? (List (List Nat)) "inputs"
    if l < n then
      g := ⟨g.implies.set! l implies, g.args.set! l args,
        g.inputs.set! l (inputs.filterMap fun p => match p with | [a, b] => some (a, b) | _ => none)⟩
  return g

end

/-- A regional check's given facts read back (`regionalGiven`). -/
def regionalFromJson (n : Nat) (j : Json) : Except String (List String × Array (Option SinglePass.RegionState)) := do
  let names ← j.getObjValAs? (List String) "names"
  let mut heads : Array (Option SinglePass.RegionState) := Array.replicate n none
  for e in (← (← j.getObjVal? "heads").getArr?) do
    let l ← e.getObjValAs? Nat "label"
    let facts ← e.getObjValAs? (List (Nat × Nat × List String)) "facts"
    let st : SinglePass.RegionState := ⟨facts.map fun (sl, pos, path) => ⟨sl, { position := pos, path := path }⟩,
      ← e.getObjValAs? (List Nat) "values", ← e.getObjValAs? (List Nat) "cells",
      ← e.getObjValAs? (List (Nat × String)) "fields"⟩
    if l < n then heads := heads.set! l (some st)
  return (names, heads)

/-- A given file's loop-head facts read back (`headFacts`), each at the
statement entries of `cuts` that start where the given one does and hold as
many slots (a `for`'s head and its declarations' entry share a start): a
graph lowered over other types numbers its nodes otherwise. -/
def headFactsFromJson (sourceMap : SourceMap) (cuts : List Nat) (j : Json) : List (Nat × List HeapKnowledge.Candidate) :=
  let startOf := fun (l : Nat) => ((sourceMap[l]?).bind id).map (·.pos.1)
  ((j.getArr?).toOption.getD #[]).toList.flatMap fun e => match do
      let start ← (e.getObjValAs? (Option Nat) "start").toOption
      let width ← (e.getObjValAs? (Option Nat) "width").toOption
      let atoms ← (e.getObjValAs? (List HeapKnowledge.IndexAtom) "atoms").toOption
      pure (start, width, atoms.map HeapKnowledge.Candidate.index) with
    | some (start, width, atoms) =>
      (cuts.filter fun l => startOf l == start && (((sourceMap[l]?).bind id).map (·.context.length)) == width).map (·, atoms)
    | none => []

/-- A member's counts, and where asked (`counting`) also as a JSON line. -/
def countsLine (counting : Bool) (name : String) (c : SinglePass.Counts) : String :=
  if counting then s!"{c}\ncounts: {name} {c.json}" else toString c

/-- The read summaries a run leaves, checked as a response's are
(`validSummary`, `checkReadSummariesResult`) over the request's graph and
image check. -/
def summariesChecked {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι)
    (sums : List (ProgramCertificates.ReadSummary ι)) : Bool :=
  sums.all (RequestJson.validSummary (StoreView.valid r.types)) &&
    (ProgramCertificates.checkReadSummariesResult (RequestJson.graph r.toRequest) (StoreView.images r.types) sums).accepted

/-- The closed `EffectSpec`, fresh-region obligation, fresh-object obligation, and
confined entry seed a source request checks through `EffectSpecCheck`, if any. -/
def specGoalOf {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι) :
    Option (CallEffects.EffectSpec × Bool × Bool × Bool × Bool × EffectSpecCheck.ConfinedEntry) :=
  match r.effectSpec with
  | some (sp, ot) => some (sp, ot, r.freshRegion, r.freshObj, r.freshArrFields, r.confinedEntry)
  | none => if r.freshRegion || r.freshObj || r.freshArrFields then some ({ entries := [], dflt := .any }, false, r.freshRegion, r.freshObj, r.freshArrFields, r.confinedEntry) else none

/-- Build the untrusted `EffectSpecCheck.Goal` (with proposed table) for a
source request's `specGoalOf`. -/
def buildSpecGoal {σ ι : Type} [Labels ι] [StoreView σ ι]
    (G : NormalGraph ι) (r : SourceRequest σ ι)
    (confOwned : Nat → List Nat := fun _ => [])
    (freshCodes : List (CodeEntry ι) := [])
    (useThrowOnly : Bool := false)
    (skipNodes : Nat → Bool := fun _ => false)
    (polyMode : Bool := false) : Option EffectSpecCheck.Goal :=
  (specGoalOf r).map fun (sp, ot, fr, fo, faf, ce) =>
    { spec := sp, onThrow := ot, freshRegion := fr, freshObj := fo, freshArrFields := faf, confined := ce,
      table := EffectSpecCheck.proposeTable G r.program r.claims r.start sp ce skipNodes
        (if polyMode then none else r.publicEntry)
        (if polyMode then 0 else r.inputs.length)
        confOwned freshCodes (useThrowOnly && !ot)
        (if polyMode then [] else r.inputs) }

/-- Build the `EffectSpecCheck.Goal` fallback for a closed-footprint request
when both the closed `RunBound` walk and `ArgumentRegionGraph` do not certify it
(e.g. fresh local array or typed-array writes under `Effects<{}>`). -/
def closedSpecFallbackGoal {σ ι : Type} [Labels ι] [StoreView σ ι]
    (G : NormalGraph ι) (r : SourceRequest σ ι)
    (confOwned : Nat → List Nat := fun _ => [])
    (freshCodes : List (CodeEntry ι) := [])
    (useThrowOnly : Bool := false) : EffectSpecCheck.Goal :=
  let sp := CallEffects.EffectSpec.ofFootprint r.footprint.fp
  { spec := sp, onThrow := r.onThrow, freshRegion := r.freshRegion, freshObj := r.freshObj, freshArrFields := r.freshArrFields,
    table := EffectSpecCheck.proposeTable G r.program r.claims r.start sp {} (fun _ => false) r.publicEntry r.inputs.length
      confOwned freshCodes (useThrowOnly && !r.onThrow) r.inputs }

/-- How the main graph's footprint is established (`effectResult`): by the
walk at its bound and stated regions; or, the walk refusing the bound at a
node for a result that is not fresh, by the footprint's regional fallback
with no regions; or by that fallback followed by the stated regions' walk. -/
inductive FootprintRoute where
  | direct
  | fallback
  | fallbackThenRegions
  deriving BEq, Repr

/-- A walk of a member's main graph (`FilePlans.passMember`): at its
footprint (`footprint`), by the footprint's regional fallback (`fallback`),
or at the stated regions after that fallback (`regions`). -/
inductive WalkKind where
  | footprint
  | fallback
  | regions
  deriving BEq, Repr

/-- The walk whose outcome a route concludes with. -/
def FootprintRoute.lastWalk : FootprintRoute → WalkKind
  | .direct => .footprint
  | .fallback => .fallback
  | .fallbackThenRegions => .regions

/-- What a framed probe (`framed=L;what`) observes: `what`, or the framed
node `L` itself (`node:L`); an observation other than a framed probe,
itself. -/
def framedWhat (w : String) : String :=
  if w.startsWith "framed=" then
    match (w.drop 7).toString.splitOn ";" with
    | l :: rest => let q := ";".intercalate rest; if q.isEmpty then s!"node:{l}" else q
    | [] => w
  else w

/-- An observation (`TSCERT_OBSERVE=[walk@]what`): what it observes
(`refusal`, `node:L`, `offset:K`), its walk prefix removed. -/
def observedWhat (w : String) : String :=
  match w.splitOn "@" with
  | [_, what] => what
  | _ => framedWhat w

/-- The node a framed probe (`framed=L[;what]`) frames, or none. -/
def framedProbeOf (observe : Option String) : Option Nat :=
  observe.bind fun w => if w.startsWith "framed=" then
    (((w.drop 7).toString.splitOn ";").head?.bind String.toNat?) else none

/-- The walk an observation names (`footprint@`, `fallback@`, `regions@`),
or none: every walk observes. -/
def observedWalk (w : String) : Option WalkKind :=
  match w.splitOn "@" with
  | [k, _] => [("footprint", WalkKind.footprint), ("fallback", .fallback), ("regions", .regions)].lookup k
  | _ => none

/-- The node walk `k` observes: `observed`, where the observation names no
walk or names `k`. -/
def observedIn (observe : Option String) (k : WalkKind) (observed : Option Nat) : Option Nat :=
  match observe.bind observedWalk with
  | some k' => if k' == k then observed else none
  | none => observed

/-- One code request's run, as `FilePlans.passMember` makes it: its position,
its conclusion (accepted, or the located refusal), the answers its run
leaves (the answers it was given where its signature's conditions refuse
it), and the observation record of a refusal where asked. -/
structure CodeRun (ι α : Type) where
  index : Nat
  outcome : SinglePass.Outcome ι
  answers : α
  line : String

/-- The code requests in order, each passed by `step` against the entries of
those accepted before it and the answers the previous run left: the runs
made, up to and with the first not accepted; the entries of the accepted
ones; the answers the last run left. -/
def codesInOrder {κ ε ι α : Type} (entry : κ → ε) (step : List ε → α → κ → CodeRun ι α) :
    List ε → α → List κ → List (CodeRun ι α) × List ε × α
  | table, a, [] => ([], table, a)
  | table, a, q :: rest =>
    let c := step table a q
    match c.outcome with
    | .accepted =>
      let (cs, t, a') := codesInOrder entry step (table ++ [entry q]) c.answers rest
      (c :: cs, t, a')
    | _ => ([c], table, c.answers)

/-- Like `codesInOrder`, for polymorphic units: inline closures that capture a
base-scoped slot (`mustSkip`) or require call-site entry facts (`step` refuses)
may be omitted from the global code table when `canSkip` holds (no assertions
and async-admissible), leaving them to be certified at their polymorphic call
sites by `checkPolyCodes` and verified as scoped allocations (`scopedMkNodes`). -/
def codesInOrderPoly {κ ε ι α : Type} (entry : κ → ε)
    (canSkip mustSkip : κ → Bool) (skipRun : κ → α → CodeRun ι α)
    (step : List ε → α → κ → CodeRun ι α) :
    List ε → α → List κ → List (CodeRun ι α) × List ε × List κ × α
  | table, a, [] => ([], table, [], a)
  | table, a, q :: rest =>
    if mustSkip q && canSkip q then
      let (cs, t, acc, a') := codesInOrderPoly entry canSkip mustSkip skipRun step table a rest
      (skipRun q a :: cs, t, acc, a')
    else
      let c := step table a q
      match c.outcome with
      | .accepted =>
        let (cs, t, acc, a') := codesInOrderPoly entry canSkip mustSkip skipRun step (table ++ [entry q]) c.answers rest
        (c :: cs, t, q :: acc, a')
      | _ =>
        if canSkip q then
          let (cs, t, acc, a') := codesInOrderPoly entry canSkip mustSkip skipRun step table a rest
          (skipRun q a :: cs, t, acc, a')
        else ([c], table, [], c.answers)

/-- The main graph's runs, as `FilePlans.passMember` makes them: the route
its footprint took, the last run's outcome (`Outcome.asRefusal`), counts,
answers and trace, and on `fallbackThenRegions` the fallback run's answers. -/
structure MainRun (ι α : Type) where
  route : FootprintRoute
  outcome : SinglePass.Outcome ι
  counts : SinglePass.Counts
  after : α
  trace : SinglePass.Trace
  fallbackAfter : Option α

/-- When a closed-footprint request's regional fallback refused, try certifying
it via `EffectSpecCheck` with `closedSpecFallbackGoal`, keeping the regional
fallback refusal unless that walk accepts or identifies lacking loop-head facts
for `MemberSettle` to refine. -/
def tryClosedSpec {σ ι α : Type} [Labels ι] [StoreView σ ι]
    (G : NormalGraph ι) (r : SourceRequest σ ι) (fb : Bool)
    (base : MainRun ι α)
    (run : EffectSpecCheck.Goal → SinglePass.Outcome ι × SinglePass.Counts × α × SinglePass.Trace)
    (confOwned : Nat → List Nat := fun _ => [])
    (freshCodes : List (CodeEntry ι) := [])
    (useThrowOnly : Bool := false) :
    MainRun ι α :=
  if fb && !r.fresh && r.confinedEntry == {} && r.effectSpec.isNone && r.regional.isNone then
    match run (closedSpecFallbackGoal G r confOwned freshCodes useThrowOnly) with
    | (.accepted, c, a, t) =>
      { route := .fallback, outcome := .accepted, counts := c, after := a, trace := t, fallbackAfter := none }
    | (.refused w (some lacks) pre, c, a, t) =>
      { route := .fallback, outcome := .refused w (some lacks) pre, counts := c, after := a, trace := t, fallbackAfter := none }
    | _ => base
  else base

/-- Variant of `tryClosedSpec` that computes `closedFresh` lazily only when the
closed-spec fallback condition actually holds. -/
def tryClosedSpecLazy {σ ι α : Type} [Labels ι] [StoreView σ ι]
    (G : NormalGraph ι) (r : SourceRequest σ ι) (fb : Bool)
    (base : MainRun ι α)
    (fresh : Unit → List (CodeEntry ι) × α)
    (run : EffectSpecCheck.Goal → List (CodeEntry ι) → α → SinglePass.Outcome ι × SinglePass.Counts × α × SinglePass.Trace)
    (confOwned : Nat → List Nat := fun _ => [])
    (useThrowOnly : Bool := false) :
    MainRun ι α :=
  if fb && !r.fresh && r.confinedEntry == {} && r.effectSpec.isNone && r.regional.isNone then
    let closedFresh := fresh ()
    match run (closedSpecFallbackGoal G r confOwned closedFresh.1 useThrowOnly) closedFresh.1 closedFresh.2 with
    | (.accepted, c, a, t) =>
      { route := .fallback, outcome := .accepted, counts := c, after := a, trace := t, fallbackAfter := none }
    | (.refused w (some lacks) pre, c, a, t) =>
      { route := .fallback, outcome := .refused w (some lacks) pre, counts := c, after := a, trace := t, fallbackAfter := none }
    | _ => base
  else base

/-- **What the wrapper checked and concluded of one member**
(`FilePlans.passMember`): its name; the first of the request's own
conditions refusing it before any run (`request`); qualified, its one run's
outcome; unqualified, each code request's run in order (`codes`) and the
main graph's (`main`); the read summaries' check of each final run
(`summaries`: the main run's, and on `fallbackThenRegions` the fallback's;
the qualified run's); the expression obligations' check (`obligations`);
the member's conclusion (`outcome`) and its diagnostic line (`line`). A
check not reached is `none`. -/
structure MemberRun (ι α : Type) where
  name : String
  request : Option (SinglePass.Outcome ι) := none
  qualified : Option (SinglePass.Outcome ι) := none
  codes : List (CodeRun ι α) := []
  main : Option (MainRun ι α) := none
  summaries : Option Bool := none
  obligations : Option Bool := none
  outcome : SinglePass.Outcome ι
  line : String := ""

/-- The member accepted: its conclusion is acceptance. -/
def MemberRun.accepted {ι α : Type} (m : MemberRun ι α) : Bool := m.outcome matches .accepted

/-- The member's outcome where the request's own conditions refuse it before
any run. -/
def MemberRun.before {ι α : Type} (name : String) (o : SinglePass.Outcome ι) : MemberRun ι α :=
  { name, request := some o, outcome := o }

/-- A graph run's inputs digested, as `SinglePass.runRecorded` records them:
its body's (`part`: the main graph or which code request; the program,
claims, result, start, inputs, statement entries' candidates and cuts, entry
facts, the code requests' goals and the given line but its regional
tables), followed by each of these parts' own digest, then with its bound
(`bound`, as text) and those tables. A measurement. -/
def runDigests {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι) (line : Option Json)
    (part bound : String) : Unit → String × String := fun _ =>
  let parts : List UInt64 := [hash part, hash (toJson r.program).compress,
    hash (r.claims.map fun c => (c.context, c.type)), hash r.result, hash r.start, hash r.inputs,
    hash (toJson r.candidates).compress, hash r.cuts, hash (toJson r.entryIndices).compress,
    hash (reprStr (r.codes.map (·.entry.goal))), hash ((line.map fun l => (heads l).compress).getD "")]
  let h := parts.foldl mixHash 7
  let hex := fun (x : UInt64) => SinglePass.digestOf (toString x)
  -- (each part's digest too, its first four digits, `.`-separated: which
  -- inputs two runs differ in)
  (hex h ++ "/" ++ ".".intercalate (parts.map fun x => ((hex x).take 4).toString),
    hex (mixHash h (hash (bound ++ "|" ++ (line.map fun l => (tables l).compress).getD ""))))
where
  /-- The given line but its regional tables, which only the regional
  routes read: the inputs of every route. -/
  heads (l : Json) : Json := match l with
    | .obj kvs => .obj ((kvs.erase "regional").erase "footprintRegional")
    | j => j
  /-- The given line's regional tables. -/
  tables (l : Json) : Json := Json.mkObj [("regional", l.getObjValD "regional"),
    ("footprintRegional", l.getObjValD "footprintRegional")]

/-- A bound and a regional check, as text, for `runDigests`. -/
def boundText (bound : Option RunBound) (regional : Option SinglePass.Regional) : String :=
  s!"{reprStr bound}|{reprStr (regional.map fun rg => (rg.Φ, rg.exc, rg.names, rg.regions.length))}"

/-- The facts a refused edge lacks, shown (the framed probe's). -/
def outcomeLacks {ι : Type} : SinglePass.Outcome ι → String
  | .refused _ (some (t, xs)) _ => s!" (at {t}: {(toJson xs).compress})"
  | _ => ""

/-- **The framed probe's settling**: the walk `runAt` from the candidates
`cands₀`, a refusal at a head lacking candidates there leaving them out and
the framed node's supports taken again (`framedAt`, with `framed`), as the
member's run settles (`inferredNext`); each run's outcome and what it left
out, and at `observed` the settled walk's entry and step facts. -/
def framedProbeSettle {ι : Type}
    (runAt : List (Nat × List HeapKnowledge.Candidate) → List (Nat × List Confinement.FrameSpec) → Option Nat → SinglePass.Outcome ι)
    (framedAt : List (Nat × List HeapKnowledge.Candidate) → List (Nat × List Confinement.FrameSpec))
    (cands₀ : List (Nat × List HeapKnowledge.Candidate)) (observed : Option Nat) (framed : Bool) : String := Id.run do
  let mut cands := cands₀
  let mut lines : List String := []
  for _ in List.range 12 do
    let fr := if framed then framedAt cands else []
    let o := runAt cands fr none
    lines := lines ++ [s!"    run (framed {fr.map fun (p : Nat × List Confinement.FrameSpec) => p.2.length}): {o}{outcomeLacks o}"]
    match o with
    | .refused _ (some (t, xs)) _ =>
      let held := (cands.filter (·.1 == t)).flatMap (·.2)
      let drop := held.filter xs.contains
      if drop.isEmpty then break
      lines := lines ++ [s!"    dropped at {t}: {(toJson drop).compress}"]
      cands := cands.map fun (l', as) => if l' == t then (l', as.filter (!drop.contains ·)) else (l', as)
    | _ => break
  let fr := if framed then framedAt cands else []
  let seen := match observed with
    | some ob => match runAt cands fr (some ob) with
      | .observed o => s!"\n    entry of node {ob}: {(toJson o.before.indices).compress}\n    after node {ob}: {(toJson o.after.indices).compress}"
      | o => s!"\n    node {ob} not observed: {o}"
    | none => ""
  return "\n".intercalate lines ++ seen

/-- **The framed probe's report** (`TSCERT_OBSERVE=framed=L[;what]`): the
walk `runAt` once with node `L` framed keeping the produced support of each
index fact on its entry (`framedAt`) and once with none, the facts a
refused edge lacks, and each walk settled (`framedProbeSettle`). -/
def framedProbeReport {ι : Type}
    (runAt : List (Nat × List HeapKnowledge.Candidate) → List (Nat × List Confinement.FrameSpec) → Option Nat → SinglePass.Outcome ι)
    (framedAt : List (Nat × List HeapKnowledge.Candidate) → List (Nat × List Confinement.FrameSpec))
    (cands : List (Nat × List HeapKnowledge.Candidate)) (L : Nat) (observed : Option Nat) : String :=
  let fr := framedAt cands
  s!"framed probe: node {L} keeps {fr.map fun (p : Nat × List Confinement.FrameSpec) => p.2.length} supports\n  ordinary walk: {runAt cands [] none}{outcomeLacks (runAt cands [] none)}\n  framed walk: {runAt cands fr none}{outcomeLacks (runAt cands fr none)}\n  settled ordinary:\n{framedProbeSettle runAt framedAt cands observed false}\n  settled framed:\n{framedProbeSettle runAt framedAt cands observed true}"

/-- **A framed probe's trace**: no framed node, the main walk unchanged;
at a framed probe of node `L`, its report printed. -/
def probeTrace (probe : Option Nat) (report : Nat → String) : List (Nat × List Confinement.FrameSpec) :=
  match probe with
  | none => []
  | some L => dbgTrace (report L) fun _ => []

theorem probeTrace_nil (probe : Option Nat) (report : Nat → String) : probeTrace probe report = [] := by
  cases probe <;> rfl

/-- Locate the unique creation node `l_mk` (`Tm.makeFn (.graph ...)`) of `entry`
and follow straight-line `.bind` / `.effect` edges to the enclosing call node
`l_call` (`Tm.invoke (.var _) _ args`) receiving the closure directly as an
argument, returning `(l_mk, l_call, argIndex, captureSlotsAtCall)`. -/
@[nospecialize] def findClosureCall {ι : Type} (program : ControlFlow.Program)
    (entry : ProgramTyping.CodeEntry ι) : Option (Nat × Nat × Nat × List (Option Nat)) :=
  let matchesMk := program.zipIdx.filterMap fun (node, l) =>
    match node.expression with
    | .makeFn (.graph arity exprs conts start capTerms _ _ _) _ =>
      if arity == entry.arity && exprs == entry.exprs &&
          conts == entry.conts && start == entry.start then
        (capTerms.mapM fun | Tm.var s => some s | _ => none).map (l, ·)
      else none
    | _ => none
  match matchesMk with
  | [(l_mk, capSlots)] =>
    let stepBind (m : Option (List Nat)) (s : Nat) : Option Nat :=
      match m with
      | none => some (s + 1)
      | some slots => slots.idxOf? (s + 1)
    let stepBindResult (m : Option (List Nat)) : Option Nat :=
      match m with
      | none => some 0
      | some slots => slots.idxOf? 0
    let stepEffect (m : Option (List Nat)) (s : Nat) : Option Nat :=
      match m with
      | none => some s
      | some slots => slots.idxOf? s
    let rec walk (fuel : Nat) (l : Nat) (cbSlot : Nat) (caps : List (Option Nat)) :
        Option (Nat × Nat × List (Option Nat)) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match program[l]? with
        | none => none
        | some node =>
          let found := match node.expression with
            | .invoke (.var _) _ args => (args.idxOf? (Tm.var cbSlot)).map fun argIdx => (l, argIdx, caps)
            | _ => none
          match found with
          | some res => some res
          | none =>
            match node.continuation with
            | .bind t =>
              match stepBind t.mapping cbSlot with
              | some cbSlot' => walk fuel' t.label cbSlot' (caps.map fun (o : Option Nat) => o.bind (stepBind t.mapping))
              | none => none
            | .effect t =>
              match stepEffect t.mapping cbSlot with
              | some cbSlot' => walk fuel' t.label cbSlot' (caps.map fun (o : Option Nat) => o.bind (stepEffect t.mapping))
              | none => none
            | _ => none
    match program[l_mk]? with
    | some (mkNode : Node) =>
      match mkNode.continuation with
      | .bind t =>
        match stepBindResult t.mapping with
        | some cb0 =>
          let caps0 := capSlots.map (stepBind t.mapping)
          (walk 32 t.label cb0 caps0).map fun (l_call, argIdx, caps) => (l_mk, l_call, argIdx, caps)
        | none => none
      | _ => none
    | none => none
  | _ => none

/-- Propose a local-confinement table when no explicit `framed` list is given
and the unit's inputs hold none of its allocations in the module's execution
(`inputsHoldAllocations` false). A checked table states that a location the
unit allocates is unreachable from its inputs unless a step of the unit
stores it there; the unit's theorem proves this of the unit's run, its
inputs given at its entry. The module's execution composes the units
([module composition](../../../../WORK.md#module-composition)) and keeps
this only where no input comes to hold the unit's allocations otherwise.
The module's initialization (`Front.isInitialization`) allocates the
module's cells and constants, and its inputs, the module's functions,
close over them: its calls may read and write every one, so it frames
none. -/
def preservesPublicTarget {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι) : Option (Nat × Bool) :=
  if r.preservesPublicHeap then some (0, r.preservesPublic)
  else if r.preservesPublic then some (r.inputs.length - r.siblings.length, true)
  else none

def noPrivLeakTarget {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι) : Option Nat :=
  if r.noPrivLeak then some (r.inputs.length - r.siblings.length) else none

def modConfinedFor (preservesPublicParams : Option (Nat × Bool)) (modConfinedEntry : List Nat) : List Nat :=
  if preservesPublicParams.isSome then modConfinedEntry else []

/-- The module-confined entry slots a table tracks under `preservesPublicParams`
(`modConfinedFor`), or none where the preservation check passes without them
(`LocalConfinement.proposePreservesPublicOk` at no module-confined slot): a
table tracking none frames calls by its closed-public slots
(`Table.specsAtFull`). An untrusted choice: the table is checked. -/
def preferredModConfined {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (P : ControlFlow.Program) (claims : List (CertificateProducer.PointClaim ι)) (start : Nat)
    (publicEntry : Option (List Nat)) (preservesPublicParams : Option (Nat × Bool))
    (modConfinedEntry : List Nat) : List Nat :=
  let mcFull := modConfinedFor preservesPublicParams modConfinedEntry
  match preservesPublicParams with
  | some (np, nr) =>
    if !mcFull.isEmpty && LocalConfinement.proposePreservesPublicOk G P claims start np publicEntry [] nr
    then [] else mcFull
  | none => mcFull

theorem preferredModConfined_sub {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)} {start : Nat}
    {publicEntry : Option (List Nat)} {preservesPublicParams : Option (Nat × Bool)}
    {modConfinedEntry : List Nat} {i : Nat}
    (h : i ∈ preferredModConfined G P claims start publicEntry preservesPublicParams modConfinedEntry) :
    i ∈ modConfinedFor preservesPublicParams modConfinedEntry := by
  unfold preferredModConfined at h
  rcases preservesPublicParams with _ | ⟨np, nr⟩
  · exact h
  · dsimp only at h
    split at h
    · simp at h
    · exact h

private def modCellsFor (mc : List Nat) (preservesPublicParams : Option (Nat × Bool))
    (modCellsEntry : List Nat) : List Nat :=
  if mc.isEmpty then [] else modConfinedFor preservesPublicParams modCellsEntry

private theorem modCellsFor_sub {mc : List Nat} {p : Option (Nat × Bool)} {mcells : List Nat}
    {i : Nat} (h : i ∈ modCellsFor mc p mcells) : i ∈ modConfinedFor p mcells := by
  unfold modCellsFor at h
  split at h
  · cases h
  · exact h

def proposeConfinement {ι : Type} [DecidableEq ι] (inputsHoldAllocations : Bool) (G : NormalGraph ι)
    (P : ControlFlow.Program) (claims : List (CertificateProducer.PointClaim ι)) (start : Nat)
    (framed : List (Nat × List Confinement.FrameSpec))
    (publicEntry : Option (List Nat) := none)
    (needPublic : Bool := false)
    (preservesPublicParams : Option (Nat × Bool) := none)
    (modConfinedEntry : List Nat := [])
    (modCellsEntry : List Nat := []) (modClosureEntry : List Nat := [])
    (noPrivLeakParams : Option Nat := none) : Option LocalConfinement.Table :=
  if framed.isEmpty && !inputsHoldAllocations then
    let fp := needPublic && publicEntry.isSome
    let mc := preferredModConfined G P claims start publicEntry preservesPublicParams modConfinedEntry
    let mcells := modCellsFor mc preservesPublicParams modCellsEntry
    let mclos := modClosureEntry
    let conf := LocalConfinement.propose G P claims start publicEntry (forcePublic := fp)
      (enableDirectPublic := true) (enableNoConfined := true)
      (preservesPublicParams := preservesPublicParams) (modConfinedEntry := mc) (escapedBase := true)
      (modCellsEntry := mcells) (modClosureEntry := mclos) (noPrivLeakParams := noPrivLeakParams)
    let needsPreClean : Unit → Bool := fun () => (List.range P.length).any fun l =>
      !(conf.at l).ownedArr.isEmpty &&
      match P[l]?, claims[l]? with
      | some node, some cl =>
        match node.expression with
        | .invoke (.var f) _ _ | .construct (.var f) _ =>
          match cl.context[f]? with
          | some F => (PositiveRules.expand G F).any fun
            | .arrs L _ | .callable _ _ L _ _ | .ctors L _ _ _ _ => L.any fun p => !p.effect.preClean.isEmpty
            | _ => false
          | none => false
        | _ => false
      | _, _ => false
    if !fp && preservesPublicParams.isNone && noPrivLeakParams.isNone &&
        conf.framedNodes.isEmpty && conf.outsideNodes.isEmpty && conf.modOutsideNodes.isEmpty &&
        !needsPreClean () then none
    else if (conf.modHolders.isNone || conf.modHolders == publicEntry) &&
        conf.preservesPublicParams == preservesPublicParams &&
        conf.modConfinedEntry.all (mc.contains ·) &&
        conf.modCellsEntry.all (mcells.contains ·) &&
        (conf.modClosureEntry.all (mclos.contains ·) &&
         conf.noPrivLeakParams == noPrivLeakParams) then some conf
    else none
  else none

theorem proposeConfinement_modHolders {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    conf.modHolders = none ∨ conf.modHolders = publicEntry := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hok
        exact hok.1.1.1.1
      · cases h
  · cases h

theorem proposeConfinement_preservesPublicParams {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    conf.preservesPublicParams = preservesPublicParams := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact hok.1.1.1.2
      · cases h
  · cases h

theorem proposeConfinement_modConfinedEntry {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    ∀ i ∈ conf.modConfinedEntry, i ∈ (if preservesPublicParams.isSome then modConfinedEntry else []) := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
        exact fun i hi => by simpa [modConfinedFor] using preferredModConfined_sub (hok.1.1.2 i hi)
      · cases h
  · cases h

theorem proposeConfinement_modCellsEntry {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    ∀ i ∈ conf.modCellsEntry, i ∈ (if preservesPublicParams.isSome then modCellsEntry else []) := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
        intro i hi
        simpa [modConfinedFor] using modCellsFor_sub (hok.1.2 i hi)
      · cases h
  · cases h

theorem proposeConfinement_modClosureEntry {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    ∀ i ∈ conf.modClosureEntry, i ∈ modClosureEntry := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
        exact hok.2.1
      · cases h
  · cases h

theorem proposeConfinement_noPrivLeakParams {ι : Type} [DecidableEq ι] {inputsHoldAllocations : Bool}
    {G : NormalGraph ι} {P : ControlFlow.Program} {claims : List (CertificateProducer.PointClaim ι)}
    {start : Nat} {framed : List (Nat × List Confinement.FrameSpec)} {publicEntry : Option (List Nat)}
    {needPublic : Bool} {preservesPublicParams : Option (Nat × Bool)} {modConfinedEntry : List Nat} {modCellsEntry modClosureEntry : List Nat} {noPrivLeakParams : Option Nat} {conf : LocalConfinement.Table}
    (h : proposeConfinement inputsHoldAllocations G P claims start framed publicEntry needPublic preservesPublicParams modConfinedEntry modCellsEntry modClosureEntry noPrivLeakParams = some conf) :
    conf.noPrivLeakParams = noPrivLeakParams := by
  unfold proposeConfinement at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact hok.2.2
      · cases h
  · cases h

/-- Whether a node's expression yields a fresh spine (a copy of a fresh slot, a
spine allocation, or a call/construction whose callee's signatures all declare a
fresh result). Used only as an untrusted proposal for loop-head freshness
(`proposeFreshHeads`); `SinglePass.headExit` checks every edge. -/
def freshExprProposal {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (Γ : List (Ty ι)) (F : List Nat) (t : Tm) : Bool :=
  (match t with
    | .var i => F.contains i
    | _ => false) ||
  GraphCode.ArgumentRegionGraph.allocSpine t ||
  match t with
  | .invoke (.var f) _ _ =>
    match Γ[f]? with
    | some A =>
      match PositiveRules.expand G A with
      | [PositiveNormalization.Clause.arrs L S] | [PositiveNormalization.Clause.callable _ _ L S _] =>
        !L.isEmpty && L.all (·.effect.schema.normal.freshResult) && S.all (·.effect.schema.normal.freshResult)
      | _ => false
    | none => false
  | .construct (.var f) _ =>
    match Γ[f]? with
    | some A =>
      match PositiveRules.expand G A with
      | [PositiveNormalization.Clause.ctors L S _ _ _] =>
        !L.isEmpty && L.all (·.effect.schema.normal.freshResult) && S.all (·.effect.schema.normal.freshResult)
      | _ => false
    | none => false
  | _ => false

/-- Propose fresh slots at each label of `P` via a forward intersection
worklist from `start` (`start` always has `[]`). The proposal is untrusted:
`SinglePass.headExit` checks every edge into every loop head. -/
def proposeFreshHeads {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (P : ControlFlow.Program) (claims : List (CertificateProducer.PointClaim ι))
    (start : Nat) : Array (List Nat) := Id.run do
  let n := P.length
  if n == 0 || start >= n then return #[]
  let nodes := P.toArray
  let cs := claims.toArray
  let mut table : Array (Option (List Nat)) := Array.replicate n none
  table := table.set! start (some [])
  let mut queue : List Nat := [start]
  let mut inQueue : Array Bool := Array.replicate n false
  inQueue := inQueue.set! start true
  let mut fuel := 20 * n + 100
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let some l := queue.head? | break
    queue := queue.tail
    inQueue := inQueue.set! l false
    let some F := table.getD l none | continue
    let some node := nodes[l]? | continue
    let some c := cs[l]? | continue
    let outF := freshExprProposal G c.context F node.expression
    for ex in SinglePass.Exit.ofNode node do
      let t := ex.target
      if t.label < n && t.label != start then
        let width := ((cs[t.label]?).map (·.context.length)).getD 0
        let edgeF := (List.range width).filter fun j =>
          let s := PointClaims.slot t.mapping j
          if ex.isHandler then s > 0 && F.contains (s - 1)
          else if ex.pushed then (s == 0 && outF) || (s > 0 && F.contains (s - 1))
          else F.contains s
        match table.getD t.label none with
        | none =>
          table := table.set! t.label (some edgeF)
          if !inQueue.getD t.label false then
            queue := t.label :: queue
            inQueue := inQueue.set! t.label true
        | some old =>
          let inter := old.filter edgeF.contains
          if inter.length < old.length then
            table := table.set! t.label (some inter)
            if !inQueue.getD t.label false then
              queue := t.label :: queue
              inQueue := inQueue.set! t.label true
  if !queue.isEmpty then return #[]
  return table.map (·.getD [])

/-- Run a single-pass runner under an optional proposed confinement table,
falling back to the unframed run if `checkWalkConfinement` refuses the untrusted
proposal. -/
def runWithConfinement {ι A : Type}
    (runWith : List (Nat × List Confinement.FrameSpec) → Option LocalConfinement.Table →
      SinglePass.Outcome ι × SinglePass.Counts × A × SinglePass.Trace)
    (framed probe : List (Nat × List Confinement.FrameSpec))
    (conf? : Option LocalConfinement.Table)
    (requireConf : Bool := false) :
    SinglePass.Outcome ι × SinglePass.Counts × A × SinglePass.Trace :=
  match conf? with
  | some conf =>
    let res := runWith (conf.framedFull ++ probe) (some conf)
    match res.1 with
    | .refused "local confinement" none none =>
      if requireConf || conf.preservesPublicParams.isSome || conf.noPrivLeakParams.isSome then res else runWith (framed ++ probe) none
    | _ => res
  | none =>
    let res := runWith (framed ++ probe) none
    if requireConf then (.refused "preservesPublic requires local confinement" none none, res.2) else res

/-- The `"codes"` field of unit `u`'s given line, when present. Dropping
main-graph implications or regional tables leaves this field unchanged. -/
def codesOfLine (u : String) («given» : Option (Std.HashMap String Json)) : Option Json :=
  (given.bind (·.get? u)).bind fun l => (l.getObjVal? "codes").toOption

/-- Given heads for code `ci` of unit `u`, reading only `codesOfLine u given`. -/
def codeGivenAt {ι : Type} [LabelStore.Labels ι]
    (u : String) («given» : Option (Std.HashMap String Json)) (n ci : Nat) : GivenHeads ι :=
  match codesOfLine u given with
  | some cs => match cs.getArr?.bind fun arr => GivenHeads.fromJson n ((arr[ci]?).getD (Json.arr #[])) with
    | Except.ok g => g
    | Except.error _ => {}
  | none => {}

theorem codeGivenAt_eq {ι : Type} [LabelStore.Labels ι] {u : String} {g₁ g₂ : Option (Std.HashMap String Json)}
    (h : codesOfLine u g₁ = codesOfLine u g₂) (n ci : Nat) :
    codeGivenAt (ι := ι) u g₁ n ci = codeGivenAt (ι := ι) u g₂ n ci := by
  simp only [codeGivenAt, h]

/-- Whether a source request is an effect-polymorphic HOF or calls one. -/
def isPolyUnit {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι) : Bool :=
  r.poly.isSome || !r.polyCallArgs.isEmpty ||
    (r.program.zip r.claims).any fun (node, c) =>
      (PolyCalls.polyCallSignatureAt G c node.expression).isSome

/-- Project a caller-slot `EffectSpec` onto an inline closure's frame via partial
slot map `f`, dropping entries whose root is not captured by the closure. -/
def filterMapEffectSpec (f : Nat → Option Nat) (sp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  { entries := sp.entries.filterMap fun (r, ch) => (r.renameM f).map (·, ch)
    dflt := sp.dflt }

/-- Candidate inline polymorphic closure collected at call site `callNode`. -/
structure PolyCodeCand (ι : Type) where
  req : CodeRequest ι
  codeIdx : Nat
  kind : PolyCalls.PolyCodeKind
  callNode : Nat
  cb : CallEffects.CallbackParamSpec
  orig : PolyCalls.ClosureOrigin

/-- Collect inline closure candidates referenced at polymorphic call sites of `r`.
Untrusted: every accepted entry is certified independently by `checkPolyCodeOne`
(`SinglePass.run`). -/
def polyCodeCandidates {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι) :
    List (PolyCodeCand ι) := Id.run do
  let closures := PolyCalls.proposeClosureTable r.program r.claims r.start
  let links := PolyCalls.proposeEntryLinks G r.program r.claims r.start r.confinedEntry
  let selfSp? : Option PolyCalls.SelfPoly := r.poly.map fun pe =>
    let recv := !r.receiver
    { pe := pe
      cbEntrySlots := pe.callbacks.map fun cb => (cb.effectVar, if recv then cb.param else cb.param + 1)
      receiverless := recv
      links := links
      confined := r.confinedEntry
      cbNodes := []
      nParams := r.inputs.length - r.siblings.length }
  let mut out : List (PolyCodeCand ι) := []
  let addCand (c : PolyCodeCand ι) (acc : List (PolyCodeCand ι)) :=
    if acc.any fun c' => c'.codeIdx == c.codeIdx && c'.kind == c.kind && c'.callNode == c.callNode then acc else acc ++ [c]
  for (node, l) in r.program.zipIdx do
    let some c := r.claims[l]? | continue
    let some (_, calleePe) := PolyCalls.polyCallSignatureAt G c node.expression | continue
    let .invoke (.var _) _ argTms := node.expression | continue
    let argsForNode := (r.polyCallArgs.find? (·.1 == l)).map (·.2)
    for k in List.range calleePe.bounds.length do
      let cbsForK := calleePe.callbacks.filter (·.effectVar == k)
      for cb in cbsForK do
        let some (.var cbSlot) := argTms[cb.param]? | continue
        let some (_, orig) := (closures.at l).find? (·.1 == cbSlot) | continue
        let some (q, ci) := r.codes.zipIdx.find? fun (q, _) =>
            let e := q.entry
            e.spine.isNone && orig.arity == e.arity && orig.exprs == e.exprs &&
            orig.conts == e.conts && orig.start == e.start && orig.kind == .call && !orig.rest &&
            orig.capSlots.length == e.captures.length | continue
        let e := q.entry
        let callerToCode (s : Nat) : Option Nat :=
          (orig.capSlots.idxOf? s).map fun idx => 1 + e.arity + idx
        let pArg : SourceElaboration.PolyCallArg :=
          match argsForNode.bind (·[k]?) with
          | some a => a
          | none => .closed ⟨[], .keep⟩
        match pArg with
        | .closed callerSpec =>
          let codeSpec := filterMapEffectSpec callerToCode callerSpec
          out := addCand ⟨q, ci, .closed codeSpec, l, cb, orig⟩ out
        | .var outerVar =>
          if let some sp := selfSp? then
            if let some (_, outerEntrySlot) := sp.cbEntrySlots.find? (·.1 == outerVar) then
              if let some (_, capCbIdx) := orig.capSlots.zipIdx.find? (fun (cs, _) => (links.at l).links.contains (cs, outerEntrySlot)) then
                let capNonEscaping : Bool :=
                  (sp.pe.callbacks.find? (·.effectVar == outerVar)).map (·.nonEscaping) |>.getD false
                let codeBound : CallEffects.EffectSpec :=
                  match (sp.pe.bounds[outerVar]?.bind (PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l))).bind
                      (PolyCalls.mapEffectSpec callerToCode) with
                  | some b => b
                  | none => ⟨[], .any⟩
                out := addCand ⟨q, ci, .wrapper ⟨[], .keep⟩ capCbIdx codeBound capNonEscaping, l, cb, orig⟩ out
        | .join outerVar callerExtra =>
          if let some sp := selfSp? then
            if let some (_, outerEntrySlot) := sp.cbEntrySlots.find? (·.1 == outerVar) then
              if let some (_, capCbIdx) := orig.capSlots.zipIdx.find? (fun (cs, _) => (links.at l).links.contains (cs, outerEntrySlot)) then
                let capNonEscaping : Bool :=
                  (sp.pe.callbacks.find? (·.effectVar == outerVar)).map (·.nonEscaping) |>.getD false
                let codeExtra := filterMapEffectSpec callerToCode callerExtra
                let codeBound : CallEffects.EffectSpec :=
                  match (sp.pe.bounds[outerVar]?.bind (PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l))).bind
                      (PolyCalls.mapEffectSpec callerToCode) with
                  | some b =>
                    if codeExtra.hasModState && b.entries.any (fun (R, _) => match R with | .reach .. => true | _ => false) then
                      ⟨[], .any⟩
                    else b
                  | none => ⟨[], .any⟩
                out := addCand ⟨q, ci, .wrapper codeExtra capCbIdx codeBound capNonEscaping, l, cb, orig⟩ out
  return out

/-- Certify one inline polymorphic closure candidate (`PolyCodeKind.closed` or
`.wrapper`) with optional scoped `entryFacts` via `SinglePass.run`. Returns
`(none, sumsAnswers)` unchanged when not accepted, so `checkPolyCodes` threads
only accepted runs' read summaries. -/
def checkPolyCodeOne {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (codes : CodeEntry ι → Bool)
    (sumsAnswers : CertificateProducer.Answered G)
    (cand : CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom) :
    Option (PolyCalls.PolyCodeEntry ι) × CertificateProducer.Answered G :=
  let (q, ci, kind, scEntryFacts) := cand
  let e := q.entry
  if !e.spine.isNone || !(e.arity ≤ e.row.arguments.length) || !e.row.effect.pre.isEmpty || !e.row.effect.promise.isNone then
    (none, sumsAnswers)
  else
    let rq := q.asRequest r.toRequest
    let hints := (r.codeHints[ci]?).getD {}
    let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
    let codeEntryIdx := rq.entryIndices ++ scEntryFacts
    match kind with
    | .closed codeSpec =>
      let table := EffectSpecCheck.proposeTable G rq.program rq.claims rq.start codeSpec
      let specG : EffectSpecCheck.Goal := { spec := codeSpec, onThrow := false, freshRegion := false, table := table }
      let conf := LocalConfinement.propose G rq.program rq.claims rq.start none
      let (fr', conf') := if conf.modHolders.isNone && conf.modClosureEntry.isEmpty then (conf.framedFull, some conf) else ([], none)
      let (o, _, a, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
        e.goal hints.requirements hints.cuts hints.candidates codeEntryIdx [] knownEv
        codes r.aliases .ordinary sumsAnswers #[] 1000000000 none #[] #[] [] #[] {} none false false none false
        fr' conf' #[] (some specG)
      match o with
      | .accepted => (some { entry := e, kind := .closed codeSpec, entryFacts := scEntryFacts }, a)
      | _ => (none, sumsAnswers)
    | .wrapper extra capCbIdx codeBound capNonEscaping =>
      if !(capCbIdx < e.captures.length) then (none, sumsAnswers)
      else
        let peW : CallEffects.PolyEffect :=
          { own := extra, bounds := [codeBound], callbacks := [{ param := 0, effectVar := 0, nonEscaping := capNonEscaping }] }
        let (gW0, confW) := PolyCalls.proposePolyGoal G rq.program rq.claims rq.start (some peW) false {} none []
          (some [(0, 1 + e.arity + capCbIdx)]) (1 + e.arity)
        let gW : PolyCalls.Goal :=
          { gW0 with scopedSlots := (ScopedCallbacks.proposeScopedTable rq.program rq.claims rq.start
              (if capNonEscaping then [1 + e.arity + capCbIdx] else []) []) }
        if confW.modHolders.isSome then (none, sumsAnswers)
        else match gW.selfPoly with
          | none => (none, sumsAnswers)
          | some spW =>
            if spW.pe == peW && spW.cbEntrySlots == [(0, 1 + e.arity + capCbIdx)] &&
               !spW.receiverless && spW.confined == {} && spW.nParams == 1 + e.arity then
              let (o, _, a, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
                e.goal hints.requirements hints.cuts hints.candidates codeEntryIdx [] knownEv
                codes r.aliases .ordinary sumsAnswers #[] 1000000000 none #[] #[] [] #[] {} none false false none false
                (SinglePass.combinedFramed confW (some gW)) (some confW) #[] none (some gW) []
              match o with
              | .accepted => (some { entry := e, kind := .wrapper extra capCbIdx codeBound capNonEscaping, entryFacts := scEntryFacts }, a)
              | _ => (none, sumsAnswers)
            else (none, sumsAnswers)

/-- Certify inline polymorphic closures in order, keeping every accepted
`PolyCodeEntry` and threading its read summaries. -/
def checkPolyCodes {ι A : Type}
    (step : A → CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom →
      Option (PolyCalls.PolyCodeEntry ι) × A) :
    List (CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom) →
    A → List (PolyCalls.PolyCodeEntry ι) × A
  | [], a => ([], a)
  | x :: rest, a =>
    let (pce?, a₁) := step a x
    let (restPces, a₂) := checkPolyCodes step rest a₁
    match pce? with
    | some pce => (pce :: restPces, a₂)
    | none => (restPces, a₂)

/-- Certify one inline local closure against `EffectSpecCheck.captureFieldsSpec`
via `SinglePass.run`. Returns `(none, sumsAnswers)` unchanged when ineligible or
not accepted, so `checkFreshCodes` threads only accepted runs' read summaries. -/
def checkFreshCodeOne {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (codes : CodeEntry ι → Bool)
    (sumsAnswers : CertificateProducer.Answered G)
    (cand : CodeRequest ι × Nat) :
    Option (CodeEntry ι) × CertificateProducer.Answered G :=
  let (q, ci) := cand
  let e := q.entry
  if !e.spine.isNone || !(e.arity ≤ e.row.arguments.length) || !e.row.effect.pre.isEmpty || e.captures.isEmpty then
    (none, sumsAnswers)
  else
    let rq := q.asRequest r.toRequest
    let hints := (r.codeHints[ci]?).getD {}
    let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
    let codeSpec := EffectSpecCheck.captureFieldsSpec e
    let table := EffectSpecCheck.proposeTable G rq.program rq.claims rq.start codeSpec
    let specG : EffectSpecCheck.Goal := { spec := codeSpec, onThrow := false, freshRegion := false, table := table }
    let conf := LocalConfinement.propose G rq.program rq.claims rq.start none
    let (fr', conf') := if conf.modHolders.isNone && conf.modClosureEntry.isEmpty then (conf.framedFull, some conf) else ([], none)
    let (o, _, a, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
      e.goal hints.requirements hints.cuts hints.candidates rq.entryIndices [] knownEv
      codes r.aliases .ordinary sumsAnswers #[] 1000000000 none #[] #[] [] #[] {} none false false none false
      fr' conf' #[] (some specG)
    match o with
    | .accepted => (some e, a)
    | _ => (none, sumsAnswers)

/-- Certify eligible local closures in order, keeping every accepted `CodeEntry`
and threading its read summaries. -/
def checkFreshCodes {ι A : Type}
    (step : A → CodeRequest ι × Nat → Option (CodeEntry ι) × A) :
    List (CodeRequest ι × Nat) → A → List (CodeEntry ι) × A
  | [], a => ([], a)
  | x :: rest, a =>
    let (ce?, a₁) := step a x
    let (restCes, a₂) := checkFreshCodes step rest a₁
    match ce? with
    | some ce => (ce :: restCes, a₂)
    | none => (restCes, a₂)

/-- Run `checkFreshCodes` when `r` has nested code requests and an effect-spec,
regional, or fresh-result goal, or (when `forClosedSpec` is true) a bounded
footprint falling back to `closedSpecFallbackGoal`. -/
def computeFreshCodes {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (codes : CodeEntry ι → Bool) (sumsAnswers : CertificateProducer.Answered G)
    (forClosedSpec : Bool := false) :
    List (CodeEntry ι) × CertificateProducer.Answered G :=
  if !r.codes.isEmpty && (r.effectSpec.isSome || r.freshRegion || r.freshObj || r.freshArrFields || r.regional.isSome || (forClosedSpec && r.footprint != .top)) then
    checkFreshCodes (checkFreshCodeOne G I r vocabBase fuel knownEv codes) r.codes.zipIdx sumsAnswers
  else ([], sumsAnswers)

/-- Per-label owned local-confinement slots extracted from an optional confinement table. -/
def confOwnedOf (conf? : Option LocalConfinement.Table) : Nat → List Nat :=
  match conf? with
  | some conf => fun l => if conf.framedNodes.contains l then (conf.at l).owned else []
  | none => fun _ => []

/-- Main-graph run for an effect-polymorphic HOF or polymorphic caller. -/
def passPolyMember {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (name : String) (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (pool : List (Ty ι)) (fuel debugNode : Nat)
    (e rendered : List (ProgramCertificates.Evidence ι))
    (codeRuns : List (CodeRun ι (CertificateProducer.Answered G)))
    (codes : CodeEntry ι → Bool) (sumsAnswers : CertificateProducer.Answered G)
    (reference : Array HeapKnowledge.Knowledge)
    (givenImplies : Array (List (PromiseCalls.Implication ι)))
    (givenArgs : Array (List Nat)) (givenInputs : Array (List (Nat × Nat)))
    (givenFresh : Array (List Nat)) (counting grading : Bool)
    (cachedBasePolyGoal : Option (PolyCalls.Goal × LocalConfinement.Table) := none)
    (cbPostCodes : List (CodeEntry ι) := []) :
    MemberRun ι (CertificateProducer.Answered G) :=
  if !(r.footprint == .top && !r.onThrow && !r.fresh && r.regional.isNone && !r.preservesPublic && !r.preservesPublicHeap && !r.noPrivLeak) then
    { name, codes := codeRuns, outcome := .refused "effect polymorphism" }
  else if r.poly.isSome && (r.effectSpec.isSome || r.freshRegion || r.freshObj || r.freshArrFields) then
    { name, codes := codeRuns, outcome := .refused "effect polymorphism" }
  else
    let recv := !r.receiver
    let nParams := r.inputs.length - r.siblings.length
    let baseScopedSlots : List Nat := match r.poly with
      | none => []
      | some pe => pe.callbacks.filterMap fun cb =>
          if cb.nonEscaping then some (if recv then cb.param else cb.param + 1) else none
    let cands := polyCodeCandidates G r
    -- Provisional walk (only when any candidate targets a `nonEscaping = true`
    -- callback parameter) to observe `stepK` at each polymorphic call site and
    -- propose `Callback-Inv` / `Callback-Pre` `entryFacts`. Untrusted: every
    -- fact is re-checked by `ScopedCallbacks.checkScopedFactsAtCall`.
    let candsWithFacts : List (CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom) :=
      if !cands.any (·.cb.nonEscaping) then
        cands.map fun c => (c.req, c.codeIdx, c.kind, [])
      else
        let polyCodesProv : List (PolyCalls.PolyCodeEntry ι) :=
          cands.map fun c => { entry := c.req.entry, kind := c.kind, entryFacts := [] }
        let (gProv, confProv) := PolyCalls.proposePolyGoal G r.program r.claims r.start
          r.poly recv r.confinedEntry r.publicEntry polyCodesProv none nParams
        let provMkNodes : List Nat := r.program.zipIdx.filterMap fun (nd, l) =>
          match nd.expression with
          | .makeAt (.graph ar E K st caps .call false _) _ _ =>
            if cands.any fun c =>
                let ce := c.req.entry
                !codes ce && ce.spine.isNone && ce.arity == ar && ce.exprs == E &&
                ce.conts == K && ce.start == st && ce.captures.length == caps.length then
              some l
            else none
          | _ => none
        let provScoped := ScopedCallbacks.proposeScopedTable r.program r.claims r.start baseScopedSlots provMkNodes
        let provWalk := SinglePass.runWalk G I pool fuel r.program r.claims r.start r.inputs
          r.goal r.assertions r.cuts r.candidates r.entryIndices [] (e ++ rendered) codes r.aliases
          .ordinary
          sumsAnswers #[] 1000000000 none givenImplies givenArgs [] givenInputs r.entrySeparation
          none false false none false (SinglePass.combinedFramed confProv (some gProv)) givenFresh true
        match provWalk with
        | .ok (σ, _) =>
          cands.map fun c =>
            let stepK : HeapKnowledge.Knowledge :=
              ((σ.walk.labels[c.callNode]?).bind (·.stepped) |>.map (·.stepK)).getD {}
            let argTms : List Tm := match r.program[c.callNode]? with
              | some nd => match nd.expression with | .invoke _ _ args => args | _ => []
              | none => []
            let framedAtCall := gProv.framedAt (some confProv) c.callNode
            let SAtCall := provScoped.at c.callNode
            let proposed := ScopedCallbacks.proposeScopedEntryFacts framedAtCall stepK SAtCall
              argTms c.cb c.orig.capSlots c.req.entry.arity
            let filtered := proposed.filter fun a =>
              ScopedCallbacks.checkScopedFactsAtCall framedAtCall stepK SAtCall
                argTms c.cb c.orig.capSlots c.req.entry.arity [a]
            (c.req, c.codeIdx, c.kind, filtered)
        | .error _ =>
          cands.map fun c => (c.req, c.codeIdx, c.kind, [])
    let step := checkPolyCodeOne G I r vocabBase fuel (e ++ rendered) codes
    let (polyCodes, polyAnswers) := checkPolyCodes step candsWithFacts sumsAnswers
    let (gPoly0, confPoly) :=
      match cachedBasePolyGoal with
      | some pg =>
        if polyCodes.isEmpty then pg
        else PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly recv r.confinedEntry r.publicEntry polyCodes none nParams
      | none =>
        PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly recv r.confinedEntry r.publicEntry polyCodes none nParams
    let scopedMkNodes : List (Nat × Nat) := r.program.zipIdx.filterMap fun (nd, l) =>
      match nd.expression with
      | .makeAt (.graph ar E K st caps .call false _) _ _ =>
        polyCodes.zipIdx.findSome? fun (pce, idx) =>
          let ce := pce.entry
          if !codes ce && ce.spine.isNone && ce.arity == ar && ce.exprs == E &&
             ce.conts == K && ce.start == st && ce.captures.length == caps.length then
            some (l, idx)
          else none
      | _ => none
    let gPoly : PolyCalls.Goal :=
      { gPoly0 with
        scopedMkNodes := scopedMkNodes
        scopedSlots := ScopedCallbacks.proposeScopedTable r.program r.claims r.start baseScopedSlots (scopedMkNodes.map Prod.fst) }
    let confOk := (confPoly.modHolders.isNone || confPoly.modHolders == r.publicEntry) && confPoly.modClosureEntry.isEmpty
    let matchOk := match r.poly, gPoly.selfPoly with
      | none, none => true
      | some pe, some sp =>
        sp.pe == pe && sp.confined == r.confinedEntry && sp.receiverless == recv &&
        sp.nParams == nParams &&
        sp.cbEntrySlots == pe.callbacks.map fun cb => (cb.effectVar, if recv then cb.param else cb.param + 1)
      | _, _ => false
    if !confOk || !matchOk then
      { name, codes := codeRuns, outcome := .refused "effect polymorphism" }
    else
      let specG := if r.poly.isNone then buildSpecGoal G r (skipNodes := fun l => gPoly.callInsts.any (·.node == l)) (polyMode := true) else none
      let (o, counts, after, trace) := SinglePass.run G I pool fuel r.program r.claims r.start r.inputs
        r.goal r.assertions r.cuts r.candidates r.entryIndices [] (e ++ rendered) codes r.aliases
        (.ordinary cbPostCodes)
        polyAnswers reference debugNode none givenImplies givenArgs r.ensures givenInputs r.entrySeparation
        none false false none grading
        (SinglePass.combinedFramed confPoly (some gPoly)) (some confPoly) givenFresh specG
        (some gPoly) polyCodes
      let mainRun : MainRun ι (CertificateProducer.Answered G) :=
        { route := .direct, outcome := o.asRefusal, counts, after, trace, fallbackAfter := none }
      let obligations := ExpressionClaims.checkAllResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
        (StoreView.valid r.types) r.obligations e codes after.summaries.toList
      let sumsOk := summariesChecked r after.summaries.toList
      let finalO : SinglePass.Outcome ι := match mainRun.outcome with
        | .accepted =>
          if !sumsOk then .refused "a read summary"
          else if !obligations.accepted then .refused "an expression claim"
          else .accepted
        | other => other
      { name, codes := codeRuns, main := some mainRun, summaries := some sumsOk,
        obligations := some obligations.accepted, outcome := finalO, line := countsLine counting name counts }

/-- Run `codesInOrderPoly` for a polymorphic unit, deferring closures that capture
base-scoped callback slots or rely on scoped `Callback-Inv`/`Callback-Pre` entry
facts to `passPolyMember`. -/
@[nospecialize] def polyCodesInOrder {σ ι γ : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι)
    (step : List (CodeEntry ι) → CertificateProducer.Answered G →
      CodeRequest ι × Nat → CodeRun γ (CertificateProducer.Answered G))
    (a : CertificateProducer.Answered G) :
    List (CodeRun γ (CertificateProducer.Answered G)) × List (CodeEntry ι) ×
      List (CodeRequest ι × Nat) × CertificateProducer.Answered G :=
  let baseScopedSlots : List Nat := match r.poly with
    | none => []
    | some pe =>
      let recv := !r.receiver
      pe.callbacks.filterMap fun cb =>
        if cb.nonEscaping then some (if recv then cb.param else cb.param + 1) else none
  let baseScopedTable := if baseScopedSlots.isEmpty then ({} : PolyCalls.ScopedTable)
    else ScopedCallbacks.proposeScopedTable r.program r.claims r.start baseScopedSlots []
  let capturesScoped := fun ((q, _) : CodeRequest ι × Nat) =>
    let ce := q.entry
    !baseScopedSlots.isEmpty && ce.spine.isNone &&
    r.program.zipIdx.any fun (nd, l) =>
      let S := baseScopedTable.at l
      !S.isEmpty && ScopedCallbacks.tmMentionsAny S 0 nd.expression &&
      match nd.expression with
      | .makeAt (.graph ar E K st caps .call false _) _ _ =>
          ar == ce.arity && E == ce.exprs && K == ce.conts && st == ce.start && caps.length == ce.captures.length
      | _ => false
  let canSkipCode := fun ((q, ci) : CodeRequest ι × Nat) =>
    ((r.codeHints[ci]?).getD {}).requirements.isEmpty &&
    RequestJson.asyncAdmits q.async q.entry.row.effect
  let skipCodeRun := fun ((_, ci) : CodeRequest ι × Nat) (ans : CertificateProducer.Answered G) =>
    ({ index := ci, outcome := .accepted, answers := ans, line := "" } : CodeRun γ _)
  codesInOrderPoly (·.1.entry) canSkipCode capturesScoped skipCodeRun step [] a r.codes.zipIdx

/-- Main-graph run for an ordinary (non-polymorphic) unqualified member, shared
by `FilePlans.passMemberGraph` and `FilePlans.passMemberGraphPrepared`. -/
def FilePlans.passOrdinaryMember (f : FilePlans) (fuel i : Nat) (name : String)
    (r : SourceRequest (EquationStore.Checked f.F.equations f.F.primitive)
      (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (vocabBase : CertificateProducer.VocabularyBase (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (pool : List (Ty (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (debugNode : Nat)
    (e rendered : List (ProgramCertificates.Evidence (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (codeRuns : List (CodeRun (EquationStore.CheckedLabel f.F.equations f.F.primitive)
      (CertificateProducer.Answered (StoreView.graph f.F.store))))
    (codes : CodeEntry (EquationStore.CheckedLabel f.F.equations f.F.primitive) → Bool)
    (cbAnswers : CertificateProducer.Answered (StoreView.graph f.F.store))
    (cbPostCodes : List (CodeEntry (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (freshPair : List (CodeEntry (EquationStore.CheckedLabel f.F.equations f.F.primitive)) ×
      CertificateProducer.Answered (StoreView.graph f.F.store))
    (confProp : Option LocalConfinement.Table)
    (bound : Option RunBound)
    (line : Option Json)
    (reference : Array HeapKnowledge.Knowledge)
    (givenImplies : Array (List (PromiseCalls.Implication (EquationStore.CheckedLabel f.F.equations f.F.primitive))))
    (givenArgs : Array (List Nat))
    (givenInputs : Array (List (Nat × Nat)))
    (givenFresh : Array (List Nat))
    (observe : Option String) (observed : Option Nat) (tracing counting grading : Bool)
    (framed : List (Nat × List Confinement.FrameSpec)) (fallback : Bool) :
    MemberRun (EquationStore.CheckedLabel f.F.equations f.F.primitive)
      (CertificateProducer.Answered (StoreView.graph f.F.store)) :=
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let regionalOf := fun (key : String) (Φ : Footprints.Closed) (regions : List Footprints.ArgumentSpineRegion) (exc : Bool) =>
    let (names, heads) := match line.bind fun l => (l.getObjVal? key).toOption with
      | some j => (regionalFromJson r.program.length j).toOption.getD ([], #[])
      | none => ([], #[])
    ({ Φ, regions, exc, names, heads } : SinglePass.Regional)
  let regional := r.regional.map fun (Φ, regions) => regionalOf "regional" Φ regions (r.stated.any (·.onThrow))
  let confOwned := confOwnedOf confProp
  let walk := fun (k : WalkKind) (bound : Option RunBound) (regional : Option SinglePass.Regional)
      (specG : Option EffectSpecCheck.Goal)
      (fc : List (CodeEntry _)) (fa : CertificateProducer.Answered G) =>
    -- (each run recorded: more than one per member run is a regional
    -- check beside the first, `mainRun`)
    SinglePass.work "check: main graph run" (f.fr.workItem i) fun _ =>
    SinglePass.runRecorded "main" (match regional with
        | none => "direct"
        | some rg => if rg.regions.isEmpty then "fallback" else "regions")
      (runDigests r line "main" (boundText bound regional)) (fun x => x.2.1.visited) fun _ =>
    runWithConfinement
      (fun fr conf =>
        SinglePass.run G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts r.candidates
          r.entryIndices [] (e ++ rendered) codes r.aliases (.ordinary cbPostCodes) fa reference debugNode bound
          givenImplies givenArgs r.ensures givenInputs r.entrySeparation (observedIn observe k observed) tracing false regional grading
          fr conf givenFresh specG none [] fc)
      framed
      (probeTrace (framedProbeOf observe) fun L =>
        let framedAt := fun (cands : List (Nat × List HeapKnowledge.Candidate)) =>
          match (SinglePass.run G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts
            cands r.entryIndices [] (e ++ rendered) codes r.aliases (.ordinary cbPostCodes) fa reference debugNode bound
            givenImplies givenArgs r.ensures givenInputs r.entrySeparation (some L) false false regional false [] none givenFresh specG none [] fc).1 with
          | .observed o => [(L, o.before.indices.filterMap fun a => (a.fact.support? {}).map Confinement.FrameSpec.footprint)]
          | _ => []
        let runAt := fun (cands : List (Nat × List HeapKnowledge.Candidate)) (fr : List (Nat × List Confinement.FrameSpec))
            (ob : Option Nat) => (SinglePass.run G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts
            cands r.entryIndices [] (e ++ rendered) codes r.aliases (.ordinary cbPostCodes) fa reference debugNode bound
            givenImplies givenArgs r.ensures givenInputs r.entrySeparation ob false false regional false fr none givenFresh specG none [] fc).1
        framedProbeReport runAt framedAt r.candidates L observed)
      confProp (r.preservesPublic || r.preservesPublicHeap || r.noPrivLeak)
  -- A footprint the walk refuses node by node, checked regionally with no
  -- regions where the result is not fresh; then the unit's own regions,
  -- the fallback's answers kept for their read summaries' check.
  -- When `PassProposals` already established the footprint regionally
  -- (`preferFallback`), skip the aborted direct walk and enter regional fallback directly.
  let mainRun : MainRun _ _ :=
    if !r.fresh && fallback && regional.isNone && (f.proposalDropped.get? name).any (·.preferFallback) then
      let fb := regionalOf "footprintRegional" r.footprint [] r.onThrow
      match walk .fallback none (some fb) (buildSpecGoal G r confOwned freshPair.1 true) freshPair.1 freshPair.2 with
      | (.accepted, c, a, t) => { route := .fallback, outcome := .accepted, counts := c, after := a, trace := t, fallbackAfter := none }
      | (.refused w' lacks pre, c, a, t) =>
        tryClosedSpecLazy G r true
          { route := .fallback, outcome := .refused s!"footprint by spine regions: {w'} (preferred regional fallback)" lacks pre,
            counts := c, after := a, trace := t, fallbackAfter := none }
          (fun _ => computeFreshCodes G I r vocabBase fuel (e ++ rendered) codes cbAnswers true)
          (fun sg fc fa => walk .fallback none none (some sg) fc fa) confOwned true
      | (o', c, a, t) => { route := .fallback, outcome := o'.asRefusal, counts := c, after := a, trace := t, fallbackAfter := none }
    else
      let (o, counts, after, trace) := CertificateProducer.timed SinglePass.passNanos fun _ => walk .footprint bound regional (buildSpecGoal G r confOwned freshPair.1 true) freshPair.1 freshPair.2
      match o with
      | .outsideBound l => if !r.fresh && fallback then
          let fb := regionalOf "footprintRegional" r.footprint [] r.onThrow
          match walk .fallback none (some fb) (buildSpecGoal G r confOwned freshPair.1 true) freshPair.1 freshPair.2 with
          | (.accepted, c, a, t) => match regional with
            | some rg => let (o', c', a', t') := walk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true) freshPair.1 freshPair.2
              { route := .fallbackThenRegions, outcome := o'.asRefusal, counts := c', after := a', trace := t', fallbackAfter := some a }
            | none => { route := .fallback, outcome := .accepted, counts := c, after := a, trace := t, fallbackAfter := none }
          | (.refused w' lacks pre, c, a, t) =>
            tryClosedSpecLazy G r true
              { route := .fallback, outcome := .refused s!"footprint by spine regions: {w'} (after footprint at node {l})" lacks pre,
                counts := c, after := a, trace := t, fallbackAfter := none }
              (fun _ => computeFreshCodes G I r vocabBase fuel (e ++ rendered) codes cbAnswers true)
              (fun sg fc fa => walk .fallback none none (some sg) fc fa) confOwned true
          | (o', c, a, t) => { route := .fallback, outcome := o'.asRefusal, counts := c, after := a, trace := t, fallbackAfter := none }
        else { route := .direct, outcome := o.asRefusal, counts, after, trace, fallbackAfter := none }
      | _ => { route := .direct, outcome := o.asRefusal, counts, after, trace, fallbackAfter := none }
  let counts := mainRun.counts
  let trace := mainRun.trace
  -- The unit's own expression claims, as the check reads them.
  let obligations := SinglePass.timedKind "outside: expression claims checked" fun _ => ExpressionClaims.checkAllResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
    (StoreView.valid r.types) r.obligations e codes mainRun.after.summaries.toList
  -- The read summaries every step's check read, checked as a response's
  -- are (`validSummary`, `checkReadSummariesResult`); after the regional
  -- fallback and the unit's regions, the fallback run's too: its
  -- footprint rests on them.
  let sumsOk := summariesChecked r mainRun.after.summaries.toList &&
    mainRun.fallbackAfter.all fun a => summariesChecked r a.summaries.toList
  let o : SinglePass.Outcome _ := match mainRun.outcome with
    | .accepted => if !sumsOk then .refused "a read summary" else if !obligations.accepted then .refused "an expression claim"
      else .accepted
    | o => o
  -- A node observed whose step is refused, or that is not reached past
  -- the refusal: the walk that concluded again (its route's last), stopping
  -- on its entry; the refusal kept where that walk accepts.
  let o : SinglePass.Outcome _ := match o, observed with
    | .refused _ _ _, some _ => if tracing then o else
      let (bound', regional') := match mainRun.route with
        | .direct => (bound, regional)
        | .fallback => (none, some (regionalOf "footprintRegional" r.footprint [] r.onThrow))
        | .fallbackThenRegions => (none, regional)
      match (SinglePass.run G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts r.candidates
        r.entryIndices [] (e ++ rendered) codes r.aliases (.ordinary cbPostCodes) cbAnswers #[] debugNode bound'
        givenImplies givenArgs r.ensures givenInputs r.entrySeparation (observedIn observe mainRun.route.lastWalk observed)
        false true regional' false framed).1.asRefusal with
      | .accepted => o
      | o' => o'
    | o, _ => o
  let checked := fun (outcome : SinglePass.Outcome _) (line : String) =>
    ({ name, codes := codeRuns, main := some mainRun, summaries := some sumsOk,
       obligations := some obligations.accepted, outcome, line } : MemberRun _ _)
  -- A refusal observed: its obligation's facts, the facts it lacks, and
  -- each fact over its names an earlier state held, where last present
  -- and what removed it (`Trace.locate`, `Trace.lost`).
  match o with
  | .refused w _ _ =>
    if tracing then
      let l := trace.node
      let mentioned := ((r.claims[l]?).map RequestJson.PointClaim.mentions).getD []
      let p := StoreView.projection r.types mentioned.eraseDups
      let width := trace.names.length
      let slotOf := fun (x : Nat) => trace.names.idxOf? x
      let shown := fun (as : List SinglePass.Atom) =>
        toJson (SinglePass.ofAtoms (as.filterMap fun a => a.rename slotOf) width)
      let here := (trace.afters[l]?).join.orElse fun _ => (trace.entries[l]?).join
      let focus := (here.map fun st => st.store.connected trace.focus).getD []
      let facts := (here.map fun st => st.store.toList.filter fun a => a.names.any focus.contains).getD []
      let place := fun l => [("label", toJson l), ("sourceMap", toJson ((r.sourceMap[l]?).bind id))]
      let lostJson := (trace.lost.map fun (a, ws) => Json.mkObj [("fact", shown [a]),
        ("where", Json.arr (ws.map fun (q, why) => Json.mkObj (place q ++ [("why", toJson why)])).toArray)])
      let missingJson := trace.missing.map fun a => Json.mkObj [("fact", shown [a]),
        ("where", Json.arr ((trace.locate l a 3 false).map fun (q, why) => Json.mkObj (place q ++ [("why", toJson why)])).toArray)]
      let record := Json.mkObj ([("refusal", toJson w), ("observed", Json.mkObj (place l)),
        ("edge", toJson (trace.edge.map fun t => Json.mkObj (place t))),
        ("node", toJson r.program[l]?),
        ("claim", toJson ((r.claims[l]?).map (RequestJson.PointClaim.shown p))),
        ("facts", shown facts), ("missing", Json.arr missingJson.toArray), ("lost", Json.arr lostJson.toArray)] ++ p.fields)
      checked o (observationLine "refusal-observation: " record)
    else checked o (countsLine counting name counts)
  | .observed ob =>
    let claimAt := fun l => (r.claims[l]? : Option (CertificateProducer.PointClaim _))
    let mentioned := ((claimAt ob.label).map RequestJson.PointClaim.mentions).getD [] ++
      ob.implies.flatMap (·.type)
    let p := StoreView.projection r.types mentioned.eraseDups
    let place := fun l => [("label", toJson l), ("sourceMap", toJson ((r.sourceMap[l]?).bind id))]
    let record := Json.mkObj ([("observed", Json.mkObj (place ob.label)),
      ("node", toJson r.program[ob.label]?),
      ("claim", toJson ((claimAt ob.label).map (RequestJson.PointClaim.shown p))),
      ("before", toJson ob.before), ("after", toJson ob.after), ("slotNames", toJson ob.names),
      ("implies", Json.arr (ob.implies.map fun x => Json.mkObj [("test", toJson x.test),
        ("target", toJson x.target), ("type", toJson (p.shown x.type))]).toArray),
      ("preds", Json.arr (ob.preds.map fun (pl, k) => Json.mkObj (place pl ++ [("knowledge", toJson k)])).toArray)] ++ p.fields)
    checked (.notHandled "observed") (observationLine "observation: " record)
  | _ => checked o (countsLine counting name counts)


/-- Check one code request `(q, ci)` against the codes already admitted in `table`,
used by both `FilePlans.passMemberGraph` and `FilePlans.prepareMember`. -/
@[nospecialize] def runCodeStep {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceRequest σ ι) (unitId : String) («given» : Option (Std.HashMap String Json))
    (observe : Option String) (line : Option Json)
    (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (table : List (CodeEntry ι)) (sumsAnswers : CertificateProducer.Answered G)
    (qc : CodeRequest ι × Nat) : CodeRun ι (CertificateProducer.Answered G) :=
  let (q, ci) := qc
  let refuse := fun (o : SinglePass.Outcome _) => ({ index := ci, outcome := o, answers := sumsAnswers, line := "" } : CodeRun _ _)
  let hints := (r.codeHints[ci]?).getD {}
  let rq := q.asRequest r.toRequest
  let eff := q.entry.row.effect
  let conditions := ProgramTyping.codeConditions q.entry
  if !conditions then refuse (.refused s!"code {ci}: its signature")
  -- An async code's footprint is `top` (`RequestJson.asyncEffects`, as
  -- `codeTableResult` requires of every code): its call returns
  -- normally where its body throws.
  else if !RequestJson.asyncAdmits q.async eff then
    refuse (.refused s!"code {ci}: an async definition's footprint")
  else match codeConfinement G rq eff with
  | none => refuse (.refused s!"code {ci}: local confinement")
  | some codeConf =>
  let codeFramed := (codeConf.map (·.framedFull)).getD []
  let codeBound := ProgramTyping.codeBound q.entry
  let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
  let codeGiven : GivenHeads _ := codeGivenAt unitId given rq.program.length ci
  let codeImplies := codeGiven.implies
  let codeArgs := codeGiven.args
  let (o, _, a, _) := SinglePass.runRecorded "code" "direct"
      (runDigests r line s!"code {ci}" (boundText codeBound none)) (fun x => x.2.1.visited) fun _ =>
    SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs q.entry.goal hints.requirements
    hints.cuts hints.candidates rq.entryIndices
    [] knownEv (GraphCode.admits table) r.aliases
    .ordinary sumsAnswers #[] 1000000000 codeBound codeImplies codeArgs (framed := codeFramed) (confinement := codeConf)
  -- A code run makes no observation (it is given none): any outcome
  -- but acceptance is the code's located refusal.
  match o.asRefusal with
  | .accepted => { index := ci, outcome := .accepted, answers := a, line := "" }
  | .notHandled w => { index := ci, outcome := .notHandled s!"{w} (in code {ci})", answers := a, line := "" }
  | .refused w lacks pre =>
    -- A refusal observed in a code request: its obligation, the facts
    -- over its names and those it lacks, as for the unit's own graph.
    let record := if observe.map observedWhat != some "refusal" then "" else
      let (_, _, _, trace) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs q.entry.goal hints.requirements
        hints.cuts hints.candidates rq.entryIndices
        [] knownEv (GraphCode.admits table) r.aliases
        .ordinary a #[] 1000000000 codeBound codeImplies codeArgs [] #[] {}
        (some 1000000000) true
      let l := trace.node
      let mentioned := ((rq.claims[l]?).map RequestJson.PointClaim.mentions).getD []
      let p := StoreView.projection r.types mentioned.eraseDups
      let width := trace.names.length
      let slotOf := fun (x : Nat) => trace.names.idxOf? x
      let shown := fun (as : List SinglePass.Atom) =>
        toJson (SinglePass.ofAtoms (as.filterMap fun a => a.rename slotOf) width)
      let here := (trace.afters[l]?).join.orElse fun _ => (trace.entries[l]?).join
      let focus := (here.map fun st => st.store.connected trace.focus).getD []
      let facts := (here.map fun st => st.store.toList.filter fun a => a.names.any focus.contains).getD []
      let place := fun l => [("label", toJson l), ("sourceMap", toJson ((hints.sourceMap[l]?).bind id))]
      let missingJson := trace.missing.map fun a => Json.mkObj [("fact", shown [a]),
        ("where", Json.arr ((trace.locate l a 3 false).map fun (q, why) => Json.mkObj (place q ++ [("why", toJson why)])).toArray)]
      let record := Json.mkObj ([("refusal", toJson s!"code {ci}: {w}"), ("observed", Json.mkObj (place l)),
        ("node", toJson rq.program[l]?),
        ("claim", toJson ((rq.claims[l]?).map (RequestJson.PointClaim.shown p))),
        ("facts", shown facts), ("missing", Json.arr missingJson.toArray)] ++ p.fields)
      observationLine "refusal-observation: " record
    { index := ci, outcome := .refused s!"code {ci}: {w}" lacks pre, answers := a, line := record }
  | o => { index := ci, outcome := .refused s!"code {ci}: {o}", answers := a, line := "" }

/-- **One member's single pass** (`SinglePass.run`), no certificate built:
its plan through the exhaustive conversion (`FunctionPlan.certify`), the
request's own conditions, each code request's run against the codes
admitted before it, the main graph's runs and the read summaries' and
expression obligations' checks; with the diagnostics asked for (`observe`,
`counting`) as its line; with `grading`, the main graph's runs report each
visit's record of its step's local effect in their counts (`SinglePass.Walk.visits`);
with `framed`, the main graph's walks frame those nodes, keeping those
supports at their returns (`SinglePass.framedAt`), as the framed probe
(`TSCERT_OBSERVE=framed=L`) reads them: the verdict's runs frame none;
without `fallback`, a walk leaving its footprint's bound is refused. -/
def FilePlans.passMemberGraph (f : FilePlans) (fuel : Nat) (i : Nat) (compare : Bool := false)
    (debugNode : Nat := 1000000000) (repeats : Nat := 1) («given» : Option (Std.HashMap String Json) := none)
    (observe : Option String := none) (counting : Bool := false) (grading : Bool := false)
    (framed : List (Nat × List Confinement.FrameSpec) := []) (fallback : Bool := true) :
    Except String (MemberRun (EquationStore.CheckedLabel f.F.equations f.F.primitive)
      (CertificateProducer.Answered (StoreView.graph f.F.store))) := do
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let answers : CertificateProducer.Answered G := {}
  let plan ← (f.plans[i]?).getD (.error s!"no unit {i}")
  let cert ← plan.certify
  let .graph name _ r := cert
  -- The request's own checks over its whole certificate the pass does
  -- not make: the graph is passed, and its verdict is not handled.
  -- A footprint (`effectResult`): its request-level conditions here, its
  -- graph's bound at each node in the pass (`GraphCode.compositionalChecked`),
  -- a pure program's shortcut first.
  let bounded := !(r.footprint == .top && !r.onThrow && !r.fresh) &&
    !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)
  if !(RequestJson.asyncEffects r.async r.footprint && (!r.async || !r.fresh) &&
      RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated) then
    return .before name (.refused "the declared effect")
  if bounded && !(r.footprint != .top || r.fresh) then return .before name (.refused "the declared effect")
  let bound := if bounded then some (RunBound.ofRequest r.footprint r.onThrow r.fresh) else none
  -- A postcondition (`ensuresResult`): checked at each return in the pass.
  if !r.ensures.isEmpty && r.qualification.isSome then return .before name (.refused "a postcondition")
  let labels := SinglePass.timedKind "outside: search labels" fun _ => r.searchLabels
  let (e, next) ← SinglePass.timedKind "outside: expression claims searched" fun _ =>
    ExpressionClaims.produceUsing G I labels (StoreView.valid r.types)
    (StoreView.projection r.types) fuel r.obligations { answers with summaries := #[], summaryAnswers := {} }
  let (rendered, next) := SinglePass.timedKind "outside: node plans rendered" fun _ =>
    ExpressionClaims.renderKnownUsing G I labels (StoreView.valid r.types) r.nodePlans next
  let vocabBase := SinglePass.timedKind "outside: vocabulary" fun _ => CertificateProducer.vocabularyBase G labels
  let pool := SinglePass.timedKind "outside: vocabulary" fun _ => CertificateProducer.vocabularyFrom vocabBase r.claims r.inputs
  let reference : Array HeapKnowledge.Knowledge := if !compare then #[] else
    match f.searchGroup fuel [i] true with
    | .ok b => match b.functions.head? with
      | some resp => (resp.certificate.map (·.knowledge)).toArray
      | none => #[]
    | .error _ => #[]
  -- The statement entries' given facts beyond the written ones and the
  -- claims': read from the given file's line of this unit, where given.
  let line := given.bind fun m => m.get? (f.fr.unitId i)
  let main : GivenHeads _ := match line with
    | some l => match (l.getObjVal? "graph").bind (GivenHeads.fromJson r.program.length) with
      | Except.ok g => g
      | Except.error _ => {}
    | none => {}
  let givenImplies := main.implies
  let givenArgs := main.args
  let givenInputs := main.inputs
  let givenFresh := proposeFreshHeads G r.program r.claims r.start
  -- A qualified body (`SourceRequest.checker`): the walk over the
  -- request's own graph and image check, at its checker and aliases;
  -- the request-level conditions a qualified body meets
  -- (`effectResult`, `regionalResult`, `ensuresResult`).
  if let some q := r.qualification then
    if !(r.footprint == .top && !r.onThrow && !r.fresh) then return .before name (.refused "the declared effect")
    if r.regional.isSome then return .before name (.refused "spine regions of a qualified body")
    if r.effectSpec.isSome || r.freshRegion || r.freshObj || r.freshArrFields || r.preservesPublic || r.preservesPublicHeap || r.noPrivLeak then return .before name (.refused "effect spec of a qualified body")
    if r.poly.isSome then return .before name (.refused "effect polymorphism of a qualified body")
    if !r.codes.isEmpty then return .before name (.notHandled "codes of a qualified body")
    let G' := RequestJson.graph r.toRequest
    let I' := StoreView.images r.types
    let pool' := CertificateProducer.vocabulary G' labels r.claims r.inputs
    let (o, counts, after, _) := CertificateProducer.timed SinglePass.passNanos fun _ =>
      SinglePass.runRecorded "main" "qualified" (runDigests r line "main" "qualified") (fun x => x.2.1.visited) fun _ =>
      SinglePass.run G' I' pool' fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts r.candidates
        r.entryIndices [] (e ++ rendered) (GraphCode.admits []) r.aliases (.qualified q.body q.ordinary)
        { summaries := next.summaries, summaryAnswers := next.summaryAnswers } #[] debugNode none
        givenImplies givenArgs r.ensures givenInputs r.entrySeparation none false false
    let sums := after.summaries.toList
    let sumsOk := summariesChecked r sums
    let obligations := ExpressionClaims.checkAllResult G' I' (StoreView.valid r.types) r.obligations e
      (GraphCode.admits []) sums
    let outcome : SinglePass.Outcome _ := match o with
      | .accepted => if !sumsOk then .refused "a read summary"
        else if !obligations.accepted then .refused "an expression claim" else .accepted
      | .refused w lacks pre => .refused w lacks pre
      | .outsideBound l => .refused s!"footprint at node {l}"
      | .notHandled w => .notHandled w
      | .observed _ => .notHandled "observing a qualified body"
    return { name, qualified := some o, summaries := some sumsOk, obligations := some obligations.accepted,
             outcome, line := countsLine counting name counts }
  -- Each code request, in order, passed over its own graph with the codes
  -- admitted before it (`produceResponseUsing`'s loop, `codeCheckedResult`):
  -- its signature's conditions, its graph against its goal and frame, its
  -- effect's bound; then the unit's graph over the admitted table. The
  -- read summaries the searches add are kept from run to run: the unit's
  -- are checked once (`checkReadSummariesResult`).
  let codeStep := runCodeStep G I r (f.fr.unitId i) given observe line vocabBase fuel (e ++ rendered)
  let (codeRuns, table, accCodes, sumsAnswers) :=
    if isPolyUnit G r then
      polyCodesInOrder G r codeStep next
    else
      let (rs, t, a) := codesInOrder (·.1.entry) codeStep [] next r.codes.zipIdx
      (rs, t, r.codes.zipIdx, a)
  if let some c := codeRuns.find? fun c => !(c.outcome matches .accepted) then
    return { name, codes := codeRuns, outcome := c.outcome, line := c.line }
  let baseCodes := GraphCode.admits table
  let cbPair := computeCbPostCodes G I r vocabBase pool fuel (e ++ rendered) baseCodes accCodes sumsAnswers givenFresh
  let cbPostCodes := cbPair.1
  let cbAnswers := cbPair.2
  let codes := GraphCode.admits (table ++ cbPostCodes)
  -- Observing (`observe`): the node of that label (`node:L`), or the
  -- innermost node whose source span holds that offset (`offset:K`).
  let observed : Option Nat := (observe.map observedWhat).bind fun w =>
    if w == "refusal" then some 1000000000 else
    if w.startsWith "node:" then (w.drop 5).toString.toNat? else
    if w.startsWith "offset:" then (w.drop 7).toString.toNat?.bind fun k =>
      let holding := r.sourceMap.zipIdx.filterMap fun (e, l) => do
        let (start, stop) ← (← e).pos.offsets?
        guard (start ≤ k && k < stop)
        return (stop - start, l)
      (holding.foldl (fun (b : Option (Nat × Nat)) x => match b with
        | some y => if x.1 < y.1 then some x else some y
        | none => some x) none).map (·.2)
    else none
  if observe.isSome && observed.isNone then
    return { name, codes := codeRuns, outcome := .notHandled "no node to observe" }
  -- Profiling: the pass run `repeats` times, the last run's result kept.
  for k in List.range (repeats - 1) do
    let (o, _, _, _) := SinglePass.run G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts r.candidates
      r.entryIndices [] (e ++ rendered) codes r.aliases (.ordinary cbPostCodes) cbAnswers #[] (debugNode + k)
    if let .notHandled w := o then throw w
  let tracing := observe.map observedWhat == some "refusal"
  if isPolyUnit G r then
    return passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns codes cbAnswers
      reference givenImplies givenArgs givenInputs givenFresh counting grading none cbPostCodes
  -- The regional checks (`regionalChecked`), made in the walk: the
  -- unit's spine regions, and its footprint's regional fallback
  -- (`effectResult`); each loop head's given regional facts read from
  -- the given line. Their entry conditions (`checkEntryFields`, the
  -- regions' own conditions) are checked here.
  if let some (_, regions) := r.regional then
    if r.async || r.fresh || !GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions then
      return { name, codes := codeRuns, outcome := .refused "spine regions" }
  let freshPair := computeFreshCodes G I r vocabBase fuel (e ++ rendered) codes cbAnswers
  let confProp := proposeConfinement (f.fr.isInitialization i) G r.program r.claims r.start framed r.publicEntry (r.effectSpec.isSome && r.publicEntry.isSome) (preservesPublicTarget r) r.confinedEntry.modOwned r.confinedEntry.modCells r.confinedEntry.modClosure (noPrivLeakTarget r)
  return f.passOrdinaryMember fuel i name r vocabBase pool debugNode e rendered codeRuns codes cbAnswers cbPostCodes
    freshPair confProp bound line reference givenImplies givenArgs givenInputs givenFresh observe observed tracing
    counting grading framed fallback

/-- **The effect a call node's callee states**, read at the caller's slots
(`PromiseCalls.callerFrame`): the union over the callee type's signatures,
fixed and variadic; none where the node calls no slot of a function type. -/
def callEffectAt {ι : Type} [LabelStore.Labels ι] (G : NormalGraph ι) (c : CertificateProducer.PointClaim ι) (e : Tm) :
    Option Footprints.Footprint :=
  match e with
  | .invoke (.var j) _ _ => (c.context[j]?).bind fun T => match PositiveRules.expand G T with
    | [PositiveNormalization.Clause.arrs L S] | [PositiveNormalization.Clause.callable _ _ L S _] =>
      let effs := L.map (·.effect) ++ S.map (·.effect)
      if effs.isEmpty then none else some (effs.flatMap fun eff => PromiseCalls.callerFrame eff e)
    | _ => none
  | _ => none

/-- **The effects the callees of a request's call nodes state** (`callEffectAt`
at each node's claim and expression). -/
def callEffects {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι] (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι) :
    Nat → Option Footprints.Footprint :=
  fun l => (r.claims[l]?).bind fun c => (r.program[l]?).bind fun n => callEffectAt G c n.expression

/-- Plan `i`'s candidates at label `l` less `drop`. -/
def FilePlans.dropCandidates (f : FilePlans) (i l : Nat) (drop : List HeapKnowledge.Candidate) : FilePlans :=
  { f with plans := f.plans.zipIdx.map fun (p, j) => if j != i then p else p.map (FunctionPlan.mapRequest fun r =>
      { r with candidates := r.candidates.map fun (l', as) =>
        if l' == l then (l', as.filter (!drop.contains ·)) else (l', as) }) }

/-- Replace unit `i`'s cut candidates with `cs`. -/
def FilePlans.setCandidates (f : FilePlans) (i : Nat) (cs : List (Nat × List HeapKnowledge.Candidate)) : FilePlans :=
  { f with plans := f.plans.zipIdx.map fun (p, j) => if j != i then p else p.map (FunctionPlan.mapRequest fun r =>
      { r with candidates := cs }) }

/-- Plan `i` replaced by `p`. -/
def FilePlans.withPlan (f : FilePlans) (i : Nat)
    (p : FunctionPlan (EquationStore.Checked f.F.equations f.F.primitive) (EquationStore.CheckedLabel f.F.equations f.F.primitive)) :
    FilePlans :=
  { f with plans := f.plans.set i (.ok p) }

/-- **One member's single pass**: its graph plan's (`passMemberGraph`). -/
def FilePlans.passMember (f : FilePlans) (fuel : Nat) (i : Nat) (compare : Bool := false)
    (debugNode : Nat := 1000000000) (repeats : Nat := 1) («given» : Option (Std.HashMap String Json) := none)
    (observe : Option String := none) (counting : Bool := false) (grading : Bool := false) :
    Except String (MemberRun (EquationStore.CheckedLabel f.F.equations f.F.primitive)
      (CertificateProducer.Answered (StoreView.graph f.F.store))) :=
  f.passMemberGraph fuel i compare debugNode repeats given observe counting grading


end Verification.SourceClaimJson
