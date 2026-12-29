module

public import Verification.Source.Claims.Elaboration
public import Verification.Verifier.Programs.SinglePass
public import Verification.Verifier.Programs.CodeConditions

public section

/-! Callback-postcondition (`@resultElementsFrom`) proposal, closure filtering,
and single-pass certification helpers. -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-- Confinement table for a nested closure code request: `some none` when the
code does not claim `preservesPublicHeap`, `some (some cf)` when a valid
`preservesPublicParams := some (0, false)` table is proposed, and `none` when
no valid table exists. -/
def codeConfinement {σ ι : Type} [LabelStore.Labels ι]
    (G : NormalGraph ι) (rq : RequestJson.Request σ ι) (eff : CallEffects.Effect) :
    Option (Option LocalConfinement.Table) :=
  if !eff.preservesPublicHeap then some none
  else
    let cf := LocalConfinement.propose G rq.program rq.claims rq.start none
      (enableNoConfined := true) (preservesPublicParams := some (0, false)) (skipAllocs := true)
    if cf.modHolders.isNone && cf.preservesPublicParams == some (0, false) &&
       cf.modConfinedEntry.isEmpty && cf.modCellsEntry.isEmpty && cf.modClosureEntry.isEmpty then
      some (some cf)
    else none


/-- Base code entry with `capturePre` and `returnBody` cleared, for reusing
`codeConditions` and `codeBound`. -/
def cbPostBase {ι : Type} (ce : CodeEntry ι) : CodeEntry ι :=
  { ce with capturePre := [], returnBody := [] }

/-- Conditions for certifying a callback code entry with `capturePre` and `returnBody`. -/
def cbPostConditions {ι : Type} (ce : CodeEntry ι) : Bool :=
  ce.spine.isNone && ProgramTyping.codeConditions (cbPostBase ce) &&
    !ce.returnBody.isEmpty &&
    ce.capturePre.all (fun F => F.envOnly && F.entryTerms.isEmpty) &&
    ce.returnBody.all (fun B => (B.toReturnFact (2 + ce.arity)).isSome)

/-- Entry index atoms for certifying a callback code entry: the signature's own
`pre` plus each `capturePre` fact shifted past receiver and `arity` parameters. -/
def cbPostEntryIndices {ι : Type} (ce : CodeEntry ι) : List HeapKnowledge.IndexAtom :=
  GraphCode.codeEntryIndices ce ++
    ce.capturePre.map (fun F => { fact := F.map (· + (1 + ce.arity)) })

/-- Return-point `ensures` checked by `SinglePass.run` for a callback code entry:
each `returnBody` clause translated to slot `0` (result) and captures at `2 + arity`. -/
def cbPostEnsures {ι : Type} (ce : CodeEntry ι) : List HeapKnowledge.IndexFact :=
  ce.returnBody.filterMap (·.toReturnFact (2 + ce.arity))

/-- Combine closed frame bounds across `resultElementsFrom` calls for proposal
filtering: keep the strongest change (`.keep` > `.grow` > `.any`) so an
effectful call does not suppress clauses valid for a stricter call. Soundness
is enforced per-call by `PromiseCalls.callbackResultEveryAtoms`. -/
def joinResultElementsClosed : Option Footprints.Closed → Option Footprints.Closed → Option Footprints.Closed
  | none, b => b
  | a, none => a
  | some a, some b =>
    let best : Footprints.Change → Footprints.Change → Footprints.Change
      | .keep, _ | _, .keep => .keep
      | .grow, _ | _, .grow => .grow
      | a, b => if a == b then a else .any
    some { value := best a.value b.value, array := best a.array b.array, view := best a.view b.view }

/-- Strongest closed bound across any `resultElementsFrom` arrow reachable from type `A`. -/
def tyResultElementsClosed {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) :
    Option Footprints.Closed :=
  let fromArrows := fun (L : List (CallEffects.Arrow (Ty ι))) (S : List (CallEffects.RestArrow (Ty ι))) =>
    let a := L.foldl (fun acc row =>
      if row.effect.resultElementsFrom.isSome then joinResultElementsClosed acc row.effect.schema.normal.frame.closed? else acc) none
    S.foldl (fun acc row =>
      if row.effect.resultElementsFrom.isSome then joinResultElementsClosed acc row.effect.schema.normal.frame.closed? else acc) a
  (PositiveRules.expand G A).foldl (fun acc cl =>
    match cl with
    | .arrs L S | .callable _ _ L S _ => joinResultElementsClosed acc (fromArrows L S)
    | .ctors L S _ _ _ =>
      let a := L.foldl (fun acc row =>
        if row.effect.resultElementsFrom.isSome then joinResultElementsClosed acc row.effect.schema.normal.frame.closed? else acc) acc
      S.foldl (fun acc row =>
        if row.effect.resultElementsFrom.isSome then joinResultElementsClosed acc row.effect.schema.normal.frame.closed? else acc) a
    | _ => acc) none

/-- If `r` has local code entries and calls any function with `@resultElementsFrom`,
return the combined closed frame bound across those calls (used as both a zero-cost
gate and the `BodyClause.preservedByClosed` filter). -/
def unitResultElementsClosed {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι) : Option Footprints.Closed :=
  if r.codes.isEmpty then none
  else
    (r.program.zip r.claims).foldl (fun acc (node, c) =>
      match node.expression with
      | .invoke (.var f) _ _ | .construct (.var f) _ =>
        match c.context[f]? with
        | some A => joinResultElementsClosed acc (tyResultElementsClosed G A)
        | none => acc
      | _ => acc) none

/-- Whether a `Bound` refers to the returned element (`.elem` or `.project`). -/
def boundMentionsElem : HeapKnowledge.Bound → Bool
  | .elem | .project .. => true
  | _ => false

/-- Whether a `BodyClause` constrains the returned element itself. -/
def bodyClauseMentionsElem : HeapKnowledge.BodyClause → Bool
  | .clause c => c.vars.any boundMentionsElem
  | .guarded (.self _) _ _ => true
  | .guarded _ _ b => bodyClauseMentionsElem b
  | .either a b => bodyClauseMentionsElem a || bodyClauseMentionsElem b

/-- Translate a return-point `Term` (slot `0` = returned value, `capMap` maps pushed slot
to capture index `ci`) into a `Bound`. -/
def termToBound (capMap : List (Nat × Nat)) (t : HeapKnowledge.Term) : Option HeapKnowledge.Bound :=
  if t.atEntry then none
  else if t.slot == 0 then
    if t.kind == .value && t.path.isEmpty then some .elem
    else some (.project t.kind t.path)
  else
    (capMap.find? (·.1 == t.slot)).map fun (_, ci) => .free ⟨t.kind, ci, t.path, false⟩

/-- Translate an unconditional return-point `IndexFact` into a `BodyClause` over `.elem`
and immutable captures. -/
def indexFactToBodyClause (capMap : List (Nat × Nat)) :
    HeapKnowledge.IndexFact → Option HeapKnowledge.BodyClause
  | .linear F => (F.mapVars (termToBound capMap)).map fun F' => .clause (.atom F')
  | .int 0 => some (.clause (.atom (.le [(.elem, 1)] (2 ^ 53 - 1))))
  | .guarded 0 [] g B => (indexFactToBodyClause capMap B).map (.guarded (.self []) g)
  | .either A B => do
      let a ← indexFactToBodyClause capMap A
      let b ← indexFactToBodyClause capMap B
      pure (.either a b)
  | _ => none

/-- Extract candidate element-only `BodyClause`s preserved by `targetClosed` that hold
at every reachable non-vacuous `.ret` node of a closure's walk. Untrusted proposal:
every proposed clause is independently certified by `SinglePass.run` via `cbPostEnsures`. -/
def extractReturnBody {σ ι : Type} [DecidableEq ι]
    (G : NormalGraph ι) (rq : RequestJson.Request σ ι) (ce0 : CodeEntry ι)
    (codeFramed : List (Nat × List Confinement.FrameSpec))
    (targetClosed : Footprints.Closed) (walk : SinglePass.Walk ι) :
    List HeapKnowledge.BodyClause :=
  let capOffset := 2 + ce0.arity
  let retSets : List (List HeapKnowledge.BodyClause) :=
    (List.range rq.program.length).filterMap fun l => do
      let nd ← rq.program[l]?
      guard (nd.continuation matches .ret)
      let lbl ← walk.labels[l]?
      guard lbl.visited
      let c ← rq.claims[l]?
      guard (!(ExpressionEffects.emptyType G c.type || c.context.any (ExpressionEffects.emptyType G ·)))
      let entry ← lbl.entry
      let st ← lbl.stepped
      let stK := SinglePass.keptStep
        (HeapExpressionRules.framedReadContext G c.context)
        (HeapExpressionRules.directTypeSpineQuery G c.context)
        (SinglePass.framedAt codeFramed l) entry st
      let capMap : List (Nat × Nat) := (List.range ce0.captures.length).filterMap fun ci =>
        (entry.names.idxOf? (1 + ce0.arity + ci)).map fun j => (j + 1, ci)
      let capSlots := capMap.map Prod.fst
      let (k, _, _) := SinglePass.materialize
        { names := st.result :: entry.names, store := stK.store }
        (c.context.length + 1) (0 :: capSlots) false
      let kOut := KnowledgeExpand.expandLinks
        (HeapKnowledge.setsCtx (HeapKnowledge.typeSets G c.context) 1) k
      let kSelfIndices := if capSlots.isEmpty then [] else
        HeapKnowledge.eliminateIndices capSlots kOut.indices
      let clauses := ((kOut.indices ++ kSelfIndices).filterMap fun a =>
        if a.cond.isSome then none
        else match indexFactToBodyClause capMap a.fact with
          | some B =>
            if bodyClauseMentionsElem B &&
                B.preservedByClosed targetClosed &&
                (B.toReturnFact capOffset).isSome then some B
            else none
          | none => none).eraseDups
      pure clauses
  match retSets with
  | [] => []
  | first :: rest => rest.foldl (fun acc xs => acc.filter xs.contains) first

/-- Run one provisional start-first tracing walk on `r` (with `cbPosts := []`) to
observe the caller's entry store at each `.makeAt` closure allocation and project
env-only facts onto the captured slots (`capturePre`). Untrusted proposal:
independently certified on the closure and re-checked at the call site. -/
def proposeCapturePre {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (pool : List (Ty ι)) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (baseCodes : CodeEntry ι → Bool) (sumsAnswers : CertificateProducer.Answered G)
    (givenFresh : Array (List Nat)) :
    CodeEntry ι → List HeapKnowledge.IndexFact :=
  let primPool := pool.filter fun T => match T with
    | [] => true
    | [i] => (G i).all fun
      | .undef | .nul | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _ | .bigint | .bigintLit _ => true
      | _ => false
    | _ => false
  let traceEntries : Array (Option SinglePass.State) :=
    match SinglePass.setup G I primPool (min fuel 2) r.program r.claims r.start r.inputs
        r.goal r.assertions r.cuts [] r.entryIndices [] knownEv baseCodes r.aliases
        .ordinary sumsAnswers #[] 1000000000 none #[] #[] [] #[] r.entrySeparation
        none true false none false [] givenFresh with
    | .error _ => #[]
    | .ok (env, σ0) =>
      let q := if σ0.queue.contains r.start then r.start :: σ0.queue.filter (· != r.start) else σ0.queue
      match SinglePass.drive (SinglePass.visit G I env) (env.n + 1) { σ0 with queue := q } with
      | .ok σ => σ.trace.entries
      | .error stop => stop.trace.entries
  let mkSites : List (Nat × List Tm × List (ControlFlow.Continuation × Option ControlFlow.Target) × Nat × Nat × List HeapKnowledge.IndexFact) :=
    r.program.zipIdx.filterMap fun (nd, l) =>
      match nd.expression with
      | .makeAt (.graph ar E K st caps .call false _) _ _ =>
        if caps.isEmpty then some (ar, E, K, st, 0, [])
        else match (traceEntries[l]?).join with
        | some entry =>
          let capNames := caps.filterMap fun
            | .var s => entry.names[s]?
            | _ => none
          if capNames.length == caps.length then
            let (kCap, _, _) := SinglePass.materialize
              { names := capNames, store := entry.store }
              capNames.length (List.range capNames.length) false
            let fs := (kCap.indices.filterMap fun a =>
              if a.cond.isNone && a.fact.envOnly && a.fact.entryTerms.isEmpty &&
                  a.fact.slots.all (· < caps.length) then some a.fact else none).eraseDups
            some (ar, E, K, st, caps.length, fs)
          else none
        | none => none
      | _ => none
  fun ce =>
    let matching := mkSites.filterMap fun (ar, E, K, st, nCaps, fs) =>
      if ar == ce.arity && E == ce.exprs && K == ce.conts && st == ce.start && nCaps == ce.captures.length then
        some fs
      else none
    match matching with
    | [] => []
    | first :: rest => rest.foldl (fun acc xs => acc.filter xs.contains) first

/-- Callback argument types passed at `@resultElementsFrom` call sites of `r`,
used to restrict `computeCbPostCodes` to closures eligible as callbacks there. -/
def unitResultElementsCbArgs {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι) : List (Ty ι) :=
  (r.program.zip r.claims).foldl (fun acc (node, c) =>
    let (f?, args) : Option Nat × List Tm := match node.expression with
      | .invoke (.var f) _ args => (some f, args)
      | .construct (.var f) args => (some f, args)
      | _ => (none, [])
    match f?.bind fun f => c.context[f]? with
    | none => acc
    | some A =>
      let idxs : List Nat := (PositiveRules.expand G A).foldl (fun is cl =>
        match cl with
        | .arrs L S | .callable _ _ L S _ =>
          is ++ L.filterMap (·.effect.resultElementsFrom) ++ S.filterMap (·.effect.resultElementsFrom)
        | .ctors L S _ _ _ =>
          is ++ L.filterMap (·.effect.resultElementsFrom) ++ S.filterMap (·.effect.resultElementsFrom)
        | _ => is) []
      idxs.foldl (fun acc' idx =>
        match (args[idx]? : Option Tm) with
        | some (Tm.var s) => match c.context[s]? with
          | some T => if acc'.contains T then acc' else acc' ++ [T]
          | none => acc'
        | _ => acc') acc) []

/-- Whether `e` matches any `@resultElementsFrom` callback argument type in `cbArgs`. -/
def codeMatchesCbArgs {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (cbArgs : List (Ty ι)) (e : CodeEntry ι) : Bool :=
  cbArgs.any fun cbTy =>
    (PositiveRules.expand G cbTy).any fun cl =>
      match cl with
      | .arrs L S | .callable _ _ L S _ =>
        L.any (fun a => e.arity ≤ a.arguments.length &&
          (e.row.result.isEmpty || a.result.isEmpty || e.row.result.any a.result.contains ||
            (!e.row.arguments.isEmpty && e.row.arguments.take e.arity == a.arguments.take e.arity))) ||
        !S.isEmpty
      | _ => false

/-- Certify one inline closure with capture preconditions and element-only return
postconditions (`CbPostCodeAccepted`) via `SinglePass.run`. Returns `(none, sumsAnswers)`
unchanged when ineligible or not accepted. -/
def checkCbPostCodeOne {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (baseCodes : CodeEntry ι → Bool)
    (targetClosed : Footprints.Closed)
    (capPreOf : CodeEntry ι → List HeapKnowledge.IndexFact)
    (sumsAnswers : CertificateProducer.Answered G)
    (cand : CodeRequest ι × Nat) :
    Option (CodeEntry ι) × CertificateProducer.Answered G :=
  let (q, ci) := cand
  let e := q.entry
  if !e.spine.isNone || !ProgramTyping.codeConditions (cbPostBase e) ||
      !e.row.effect.pre.isEmpty || !e.row.effect.requires.isNone ||
      !e.row.effect.preClean.isEmpty || !e.row.effect.promise.isNone then
    (none, sumsAnswers)
  else
    let rq := q.asRequest r.toRequest
    match codeConfinement G rq e.row.effect with
    | none => (none, sumsAnswers)
    | some codeConf =>
      let codeFramed := (codeConf.map (·.framedFull)).getD []
      let codeBnd := ProgramTyping.codeBound (cbPostBase e)
      let hints := (r.codeHints[ci]?).getD {}
      let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
      let tryWith := fun (capPre : List HeapKnowledge.IndexFact) =>
        let ce0 : CodeEntry ι := { e with capturePre := capPre, returnBody := [] }
        match SinglePass.runWalk G I codePool fuel rq.program rq.claims rq.start rq.inputs
            e.goal hints.requirements hints.cuts hints.candidates (cbPostEntryIndices ce0) [] knownEv
            baseCodes r.aliases .ordinary sumsAnswers #[] 1000000000 codeBnd #[] #[] [] #[] {}
            none false false none false codeFramed with
        | .ok (σ, _) =>
          let rb := extractReturnBody G rq ce0 codeFramed targetClosed σ.walk
          let ce : CodeEntry ι := { e with capturePre := capPre, returnBody := rb }
          if cbPostConditions ce then
            let (o, _, a, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
              ce.goal hints.requirements hints.cuts hints.candidates (cbPostEntryIndices ce) [] knownEv
              baseCodes r.aliases .ordinary sumsAnswers #[] 1000000000 codeBnd #[] #[] (cbPostEnsures ce) #[] {}
              none false false none false codeFramed codeConf
            match o with
            | .accepted => (some ce, a)
            | _ => (none, sumsAnswers)
          else (none, sumsAnswers)
        | .error _ => (none, sumsAnswers)
      let capPre := capPreOf e
      let res := tryWith capPre
      if res.1.isSome || capPre.isEmpty then res else tryWith []

/-- Certify eligible callback-postcondition closures in order, keeping every accepted
`CodeEntry` and threading its read summaries. -/
def checkCbPostCodes {ι A : Type}
    (step : A → CodeRequest ι × Nat → Option (CodeEntry ι) × A) :
    List (CodeRequest ι × Nat) → A → List (CodeEntry ι) × A
  | [], a => ([], a)
  | x :: rest, a =>
    let (ce?, a₁) := step a x
    let (restCes, a₂) := checkCbPostCodes step rest a₁
    match ce? with
    | some ce => (ce :: restCes, a₂)
    | none => (restCes, a₂)

/-- Certify callback-postcondition code entries when `r` has nested code requests and
calls a function with `@resultElementsFrom`. Zero overhead otherwise. -/
def computeCbPostCodes {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceElaboration.SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (pool : List (Ty ι)) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι))
    (baseCodes : CodeEntry ι → Bool)
    (accCodes : List (CodeRequest ι × Nat))
    (sumsAnswers : CertificateProducer.Answered G)
    (givenFresh : Array (List Nat)) :
    List (CodeEntry ι) × CertificateProducer.Answered G :=
  match unitResultElementsClosed G r with
  | none => ([], sumsAnswers)
  | some targetClosed =>
    let cbArgs := unitResultElementsCbArgs G r
    let eligible := accCodes.filter fun (q, _) =>
      let e := q.entry
      e.spine.isNone && ProgramTyping.codeConditions (cbPostBase e) &&
        e.row.effect.pre.isEmpty && e.row.effect.requires.isNone &&
        e.row.effect.preClean.isEmpty && e.row.effect.promise.isNone &&
        codeMatchesCbArgs G cbArgs e
    if eligible.isEmpty then ([], sumsAnswers)
    else
      let capPreOf := if eligible.all (·.1.entry.captures.isEmpty) then fun _ => []
        else proposeCapturePre G I r pool fuel knownEv baseCodes sumsAnswers givenFresh
      checkCbPostCodes
        (checkCbPostCodeOne G I r vocabBase fuel knownEv baseCodes targetClosed capPreOf)
        eligible sumsAnswers


end Verification.SourceClaimJson
