module

public import Verification.Source.Claims.MemberRun
import all Verification.Source.Claims.MemberRun

public section

/-! Located single-pass refusal diagnostics, refusal records, and group-level
single-pass checking (`FilePlans.passGroup`). -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open EquationGraphs (Tree)

/-- The node label a pass refusal's text names after `key` (`expression at
node 8: …` names `8`). -/
def refusalLabel (w key : String) : Option Nat :=
  match w.splitOn key with
  | _ :: rest :: _ => (rest.takeWhile Char.isDigit).toNat?
  | _ => none

/-- A located explanation. The source site and the two prose fields are
separate until the line is printed. -/
structure LocatedMessage where
  heading : String
  pos : Span
  reason : String
  deriving ToJson, FromJson

def LocatedMessage.render (m : LocatedMessage) : String :=
  s!"{m.heading} at [{m.pos.1},{m.pos.2}): {m.reason}"

/-- **A pass refusal, located** (the verdict's text): the obligation a
refusal of the single pass names (`expression at node l`, `return at node
l`, an edge into node `t`, `footprint at node l`, `spine regions at node l`,
`handler of node l`, in the unit's graph or, after `code i: `, in its code `i`'s) at the source
span of its node, in the wording the search's refusal of the same
obligation has (`produceGraphUsing`, `footprintRefusal`, `ensuresRefusal`);
a statement's spine regions refused at their entry conditions (`spine
regions`) at the declaration; none where the refusal names no node with a
source span. -/
def FilePlans.locatedRefusal (f : FilePlans) (i : Nat) (w : String) : Option LocatedMessage := do
  let .ok plan := (f.plans[i]?).getD (.error "") | none
  let (name, _, r) := plan.parts
  let (ci, w) : Option Nat × String := if w.startsWith "code " then
      match (w.drop 5).toString.splitOn ": " with
      | n :: rest => ((n.toNat?), ": ".intercalate rest)
      | [] => (none, w)
    else (none, w)
  let sourceMap : SourceMap := match ci with
    | some c => ((r.codeSources[c]?).map (·.sourceMap)).getD []
    | none => r.sourceMap
  let at_ := fun (l : Nat) => (sourceMap[l]?).bind id
  let what := if ci.isSome then s!"a closure in '{name}'" else s!"'{name}'"
  if w.startsWith "expression at node " then
    let l ← refusalLabel w "expression at node "
    let o ← at_ l
    let exprAndClaim := match ci with
      | none => (r.program[l]?.map ControlFlow.Node.expression, r.claims[l]?)
      | some c => match r.codes[c]? with
        | some cr => (cr.entry.exprs[l]?, cr.claims[l]?)
        | none => (none, none)
    if let (some expr, some c) := exprAndClaim then
      if let .indexAt (.var a) (.var k) := expr then
        if let (some R, some Kt) := (c.context[a]?, c.context[k]?) then
          let G := StoreView.graph f.F.store
          let I := StoreView.images f.F.store
          let anyString := (PositiveRules.expand G Kt).any fun
            | .str => true
            | _ => false
          let compatibleDict := match IndexWrites.dictIndexValue G R Kt with
            | some E => (CertificateProducer.subtypeUsing G I E c.type {}).1.value.isSome
            | none => true
          if anyString && compatibleDict then
            return ⟨"source expression obligation", o.pos,
              "a read at a key that may name a member every object inherits from `Object.prototype` (`toString`, `constructor`, `valueOf`, ...): the model's objects hold no prototype there, so a key the object may lack is read only where no member of it is under the key or after `Object.hasOwn` establishes it"⟩
    -- The types the node's claim states (its operands' slots, which the
    -- refused term names as `Tm.var k`, and its result), named by kind
    -- (`SourceTypes.renderIn`); of the unit's own graph only.
    let claimed : String := if ci.isSome then "" else
      match r.claims[l]? with
      | none => ""
      | some c =>
        let G := RequestJson.graph r.toRequest
        let term := ((w.splitOn " with ").head?.getD "")
        let slots := ((term.splitOn "Tm.var ").drop 1).filterMap (fun t => (t.takeWhile Char.isDigit).toNat?) |>.eraseDups
        let operands := slots.filterMap fun k => c.context[k]?.map (SourceTypes.renderIn G)
        let ops := if operands.isEmpty then "" else s!"its operands' claims are {", ".intercalate operands}; "
        s!"\nobligation: {ops}its claim is {SourceTypes.renderIn G c.type}"
    return ⟨"source expression obligation", o.pos, s!"evidence search failed: no derivation of its {o.role} claim{claimed}"⟩
  if w.startsWith "return at node " then
    let o ← at_ (← refusalLabel w "return at node ")
    if (w.splitOn ": the promise").length > 1 then
      return ⟨"source expression obligation", o.pos, s!"evidence search failed: the promised argument is not within the promise at this return"⟩
    if (w.splitOn ": the postcondition").length > 1 then
      return ⟨"source ensures refusal", o.pos, s!"a return of '{name}' does not establish the postcondition stated by its declaration"⟩
    return ⟨"source expression obligation", o.pos, s!"evidence search failed: no derivation of its {o.role} claim"⟩
  if w.startsWith "edge from node " || w.startsWith "handler edge from node " then
    let l ← refusalLabel w "edge from node "
    let t ← refusalLabel w " to node " <|> refusalLabel w " into statement entry " <|> refusalLabel w " into node "
    let o ← at_ t
    return ⟨"source incoming edge obligation", o.pos, s!"evidence search failed: the edge from node {l} does not establish the claims at this point"⟩
  if w.startsWith "footprint at node " || w.startsWith "footprint by spine regions: " then
    let l ← refusalLabel w "footprint at node " <|> refusalLabel w "spine regions at node "
    let o := at_ l
    let pos := (o.map (·.pos)).getD (f.fr.units[i]?.map (·.1.namePos) |>.getD (0, 0))
    return ⟨"source effect refusal", pos, s!"the footprint claimed for {what} is not established by its body"⟩
  if w.startsWith "spine regions at node " then
    let o ← at_ (← refusalLabel w "spine regions at node ")
    return ⟨"source effect refusal", o.pos, s!"the frame stated for {what} is not established by its body: a step changes a location outside its spine regions beyond the statement's bound"⟩
  if w.startsWith "effect spec at node " then
    let o ← at_ (← refusalLabel w "effect spec at node ")
    return ⟨"source effect refusal", o.pos, s!"the effect stated for {what} is not established by its body: a step changes a location outside its declared effect"⟩
  if w == "effect spec" then
    let pos := (f.fr.units[i]?.map (·.1.namePos)).getD (0, 0)
    return ⟨"source effect refusal", pos, s!"the effect stated for {what} is not established by its body"⟩
  if w.startsWith "poly effect at node " then
    let o ← at_ (← refusalLabel w "poly effect at node ")
    return ⟨"source effect refusal", o.pos, s!"the polymorphic effect for {what} is not established: {w}"⟩
  if w == "poly effect" then
    let pos := (f.fr.units[i]?.map (·.1.namePos)).getD (0, 0)
    return ⟨"source effect refusal", pos, s!"the polymorphic effect stated for {what} is not established by its body"⟩
  -- The regions' entry conditions, refused before the walk (`passMember`),
  -- at the declaration, as `effectRefusal` words them.
  if w == "spine regions" then
    let (_, regions) ← r.regional
    let pos := f.fr.units[i]?.map (·.1.namePos) |>.getD (0, 0)
    if !regions.all (GraphCode.ArgumentPathTracking.regionKindOk (RequestJson.graph r.toRequest) r.inputs) then
      return ⟨"source effect refusal", pos, s!"the frame stated for {what} {kindRefusal}"⟩
    if !GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions then
      return ⟨"source effect refusal", pos, s!"the frame stated for {what} reads a spine region through a field that is no present stable field of its parameter's type, or through more than one field"⟩
    return ⟨"source effect refusal", pos, s!"the frame stated for {what} is not established by its body"⟩
  if w.startsWith "handler of node " then
    let o ← at_ (← refusalLabel w "handler of node ")
    return ⟨"source expression obligation", o.pos, s!"evidence search failed: no derivation of its {o.role} claim"⟩
  none

/-- A refused step's preconditions as the record's `preconditions` field
states them: the step's form; per precondition, its elements precondition
on the receiver slot and each atom of its index facts at the step's slots
(null where it names a position the step holds no slot for), each with
whether it holds; and the facts connected to the step's slots. -/
def preconditionsJson (d : SinglePass.StepPreconditions) : Json :=
  Json.mkObj [("step", toJson (match d.step with
      | .call => "call" | .construction => "construction" | .write => "write")),
    ("signatures", Json.arr (d.signatures.map fun s => Json.mkObj [
      ("requires", match s.requires with
        | some (x, R, held) => Json.mkObj [("slot", toJson x), ("pred", toJson R), ("entailed", toJson held)]
        | none => Json.null),
      ("atoms", Json.arr (s.atoms.map fun (F, held) =>
        Json.mkObj [("fact", toJson F), ("entailed", toJson held)]).toArray)]).toArray),
    ("known", toJson d.known)]

/-- A refused edge's facts as the record's `edgeFacts` field states them,
all at the target's slots: what the edge is refused for; the facts of the
target's requirement it establishes and those it does not; the facts it
holds over the requirement's slots. -/
def edgeFactsJson {ι : Type} (d : SinglePass.EdgeFacts ι) : Json :=
  Json.mkObj [("requirement", match d.requirement with
      | .facts => Json.mkObj [("kind", toJson "facts")]
      | .implication a b => Json.mkObj [("kind", toJson "implication"), ("test", toJson a), ("target", toJson b)]
      | .inputValue j q => Json.mkObj [("kind", toJson "input-value"), ("slot", toJson j), ("input", toJson q)]
      | .promisedInput j => Json.mkObj [("kind", toJson "promised-input"), ("slot", toJson j)]),
    ("established", toJson d.established), ("lacking", toJson d.lacking), ("known", toJson d.known)]

/-- A return's postcondition facts as the record's `postcondition` field
states them: each fact at the return's pushed slots (null where it names
an input no slot holds the entry value of), with whether the return's
facts entail it; and those facts. -/
def returnFactsJson (d : SinglePass.ReturnFacts) : Json :=
  Json.mkObj [("facts", Json.arr (d.facts.map fun (F, held) =>
      Json.mkObj [("fact", toJson F), ("entailed", toJson held)]).toArray),
    ("known", toJson d.known)]

/-- The diagnostic of a graph node reads the request at that node.
The checker supplies the facts from its failed derivation. -/
structure EdgeRecord where
  target : Nat
  exit : Nat
  required : Json
  /-- The handler type selected from its landing slots and vocabulary. -/
  thrown : Option Nat
  deriving ToJson, FromJson

structure NodeRecord where
  unit : UnitRef
  code : Option Nat
  label : Nat
  witness : String × Json
  edge : Option EdgeRecord := none
  deriving ToJson, FromJson

structure RefusalRecord where
  fields : Thunk (List (String × Json))
  node : NodeRecord

private def handlerTypes {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (r : RequestJson.Request σ ι) (labels : List ι) (source : Nat) : List (Ty ι) :=
  let landing : Option (List (Ty ι)) := do
    let node ← r.program[source]?
    let handler ← node.handler
    let claim ← r.claims[handler.label]?
    return claim.context.zipIdx.filterMap fun (ty,i) =>
      if PointClaims.slot handler.mapping i == 0 then some ty else none
  landing.getD [] ++ CertificateProducer.vocabulary (RequestJson.graph r) labels r.claims r.inputs

def NodeRecord.read (q : NodeRecord) (f : FilePlans) (fuel : Nat) : Except String (List (String × Json)) := do
  let some i := f.fr.unitReferences.finIdxOf? q.unit | throw "missing diagnostic unit"
  let some (.ok (.graph _ _ r)) := f.plans[i.val]? | throw "missing diagnostic graph"
  let (request, source) ← match q.code with
    | none => pure (r.toRequest, r.sourceMap)
    | some ci => do
      let some code := r.codes[ci]? | throw "missing diagnostic closure"
      let some origin := r.codeSources[ci]? | throw "missing diagnostic closure source"
      pure (code.asRequest r.toRequest, origin.sourceMap)
  match q.edge with
    | none => return RequestJson.failureDiagnostic request fuel source (.expression q.label) ++ [q.witness]
    | some edge => do
      let thrown ← edge.thrown.mapM fun index => do
        let some ty := (handlerTypes request r.searchLabels q.label)[index]?
          | throw "missing handler type in diagnostic graph"
        return ty
      let fields := RequestJson.failureDiagnostic request fuel source (.edge q.label edge.target edge.exit)
        (thrown := thrown)
      let fields := fields.map fun (k,v) =>
        if k == "destination" || (k == "source" && edge.target == q.label) then
          (k,v.setObjVal! "requiredKnowledge" edge.required) else (k,v)
      return fields ++ [q.witness]

/-- **The record of a refusal carrying its diagnostic's data**, of unit
`i`'s own graph or, after `code c: `, of its code `c`'s (over that graph's
request and source map, `RequestJson.failureDiagnostic`), the deferred
`detail` forced here: of a step refused for having no derivation
(`expression at node l`) whose preconditions do not all hold, the node's
obligation with the step's preconditions (`preconditionsJson`); of a
return refused for its postcondition, the return's node obligation with
the postcondition's facts (`returnFactsJson`); of an edge refused for what
its target requires (`edge from node l into …`, also as the regional
fallback's refusal), the edge's obligation, its target requiring the facts
it requires, with the edge's facts (`edgeFactsJson`). -/
def FilePlans.refusalRecord (f : FilePlans) (fuel : Nat) (i : Nat) (w : String)
    (detail : Option (Thunk (Option (SinglePass.RefusalDetail (EquationStore.CheckedLabel f.F.equations f.F.primitive))))) :
    Option RefusalRecord := do
  let .ok (.graph _ _ r) := (f.plans[i]?).getD (.error "") | none
  -- (the regional fallback's refusal, its walk's refusal after its prefix)
  let w := if w.startsWith "footprint by spine regions: " then (w.drop 28).toString else w
  let (ci, w) : Option Nat × String := if w.startsWith "code " then
      match (w.drop 5).toString.splitOn ": " with
      | n :: rest => (n.toNat?, ": ".intercalate rest)
      | [] => (none, w)
    else (none, w)
  let diagnostic := fun (e : CertificateProducer.Failure _) (requirements : List (Nat × HeapKnowledge.Knowledge))
      (thrown : Option (Ty _)) => match ci with
    | some c => do
      let q ← r.codes[c]?
      let code ← r.codeSources[c]?
      pure (RequestJson.failureDiagnostic (q.asRequest r.toRequest) fuel code.sourceMap e requirements (thrown := thrown))
    | none => pure (RequestJson.failureDiagnostic r.toRequest fuel r.sourceMap e requirements (thrown := thrown))
  let node := fun label witness => do
    if let some c := ci then
      guard (r.codes[c]?.isSome && r.codeSources[c]?.isSome)
    let unit ← f.fr.unitReferences[i]?
    let q : NodeRecord := ⟨unit, ci, label, witness, none⟩
    return (⟨Thunk.mk fun _ => (diagnostic (.expression label) [] none).getD [] ++ [witness], q⟩ : RefusalRecord)
  if w.startsWith "expression at node " then
    let l ← refusalLabel w "expression at node "
    let .step d ← (← detail).get | none
    guard (d.signatures.any fun s => s.atoms.any (!·.2) || s.requires.any (!·.2.2))
    return ← node l ("preconditions", preconditionsJson d)
  if w.startsWith "return at node " then
    let l ← refusalLabel w "return at node "
    let .postcondition d ← (← detail).get | none
    guard (d.facts.any (!·.2))
    return ← node l ("postcondition", returnFactsJson d)
  guard (w.startsWith "edge from node ")
  let .edge d ← (← detail).get | none
  let fields ← diagnostic (.edge d.source d.target d.exit) [(d.target, d.required)] d.thrown
  let request ← match ci with
    | none => pure r.toRequest
    | some c => r.codes[c]?.map (·.asRequest r.toRequest)
  let thrown ← d.thrown.mapM fun ty => (handlerTypes request r.searchLabels d.source).idxOf? ty
  let unit ← f.fr.unitReferences[i]?
  let witness := ("edgeFacts", edgeFactsJson d)
  let ref : NodeRecord := ⟨unit, ci, d.source, witness, some ⟨d.target, d.exit, toJson d.required, thrown⟩⟩
  return ⟨Thunk.mk fun _ => fields ++ [witness], ref⟩

/-- **A pass refusal as a check reports it**: with `located`, the source
obligation it names (`locatedRefusal`) before the pass's own text `raw`,
and, for a refusal carrying its diagnostic's data (`refusalRecord`), that
obligation's record after them; the pass's own text alone otherwise. -/
inductive PassDiagnostic where
  | text (reason : String)
  | before (unit : UnitRef) (rendered : String)
  | expression (unit : UnitRef) (index : Nat) (exhausted : Bool) (rendered : String)
  | located (message : LocatedMessage) (raw : String) (record : Option RefusalRecord)

def PassDiagnostic.render : PassDiagnostic → String
  | .text reason | .before _ reason | .expression _ _ _ reason => reason
  | .located message raw record =>
    let text := s!"{message.render}\n{raw}"
    match record with
    | none => text
    | some fields => RequestJson.withDiagnostic text fields.fields.get

def FilePlans.refusalData (f : FilePlans) (fuel : Nat) (located : Bool) (i : Nat) (w raw : String)
    (detail : Option (Thunk (Option (SinglePass.RefusalDetail (EquationStore.CheckedLabel f.F.equations f.F.primitive))))) :
    PassDiagnostic :=
  if !located then .text raw else match f.locatedRefusal i w with
    | some message => .located message raw (f.refusalRecord fuel i w detail)
    | none => .text raw

def FilePlans.placeRefusal (f : FilePlans) (fuel : Nat) (located : Bool) (i : Nat) (w raw : String)
    (detail : Option (Thunk (Option (SinglePass.RefusalDetail (EquationStore.CheckedLabel f.F.equations f.F.primitive))))) :
    String :=
  (f.refusalData fuel located i w raw detail).render

/-- The single forward pass over each member of a group
(`FilePlans.passMember`), no certificate built: per member its line, its
outcome and counts; the group's verdict, the first member's refusal or
construct not handled, else the group's dependencies. -/
def FilePlans.passGroup (f : FilePlans) (fuel : Nat) (group : List Nat) (compare : Bool := false) (debugNode : Nat := 1000000000) (repeats : Nat := 1) («given» : Option (Std.HashMap String Json) := none)
    (observe : Option String := none) (counting : Bool := false) (located : Bool := false) :
    List String × Except String (List String) :=
  -- (`located`: a refusal's text the source obligation it names, the
  -- pass's own text on the next line, `FilePlans.locatedRefusal`; a
  -- refusal before the pass named at its unit where it names no place)
  let (lines, failed) := group.foldl (init := (([] : List String), (none : Option String))) fun (lines, failed) i =>
    match f.passMember fuel i compare debugNode repeats given observe counting with
    | .ok m =>
      let failure := match m.outcome with
        | .accepted => none
        | .refused w _ pre => some (f.placeRefusal fuel located i w s!"single pass: {m.outcome} ({w.length})" pre)
        | .notHandled w => some s!"single pass: {m.outcome} ({w.length})"
        | o => some s!"single pass: {o} ({(toString o).length})"
      (lines ++ [s!"{m.name}: {m.outcome}; {m.line}"], failed.orElse fun _ => failure)
    | .error reason =>
      let reason := if !located || (reason.splitOn " at [").length > 1 then reason else
        match f.fr.units[i]? with
        | some (fn, _, _) => s!"source refusal at [{fn.namePos.1},{fn.namePos.2}): {reason}"
        | none => reason
      (lines ++ [s!"refused before the pass: {reason.take 200}"], failed.orElse fun _ => some reason)
  (lines, match failed with
    | some reason => .error reason
    | none => .ok (f.dependencies group))

end Verification.SourceClaimJson
