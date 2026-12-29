module

public import Verification.Verifier.Programs.LocalConfinement.Defs

@[expose] public section

namespace Verification.LocalConfinement

open Verification Footprints HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates CertificateProducer
open Verification.TolerantFrames.Reach
open Verification.Confinement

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
  if post.owned.isEmpty && post.ownedArr.isEmpty && post.ownedSpines.isEmpty && post.holders.isEmpty &&
      post.publicSlots.isEmpty && post.freshFields.isEmpty && post.directPublic.isEmpty && post.noConfined.isEmpty &&
      post.modConfined.isEmpty && post.modCells.isEmpty && post.modClosure.isEmpty &&
      post.publicSpines.isEmpty then
    if srcIdx.all (· < sz) then return {}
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
  if !post.modCells.isEmpty then bits := markBits bits post.modCells 512
  if !post.modClosure.isEmpty then bits := markBits bits post.modClosure 1024
  if !post.publicSpines.isEmpty then bits := markBits bits post.publicSpines 2048
  let mut owned : List Nat := []
  let mut ownedArr : List Nat := []
  let mut ownedSpines : List Nat := []
  let mut holders : List Nat := []
  let mut publicSlots : List Nat := []
  let mut freshFields : List Nat := []
  let mut directPublic : List Nat := []
  let mut noConfined : List Nat := []
  let mut modConfined : List Nat := []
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
      if (b &&& 512) != 0 then modCells := j :: modCells
      if (b &&& 1024) != 0 then modClosure := j :: modClosure
      if (b &&& 2048) != 0 then publicSpines := j :: publicSpines
  return NodeConf.mk owned ownedArr ownedSpines holders publicSlots freshFields directPublic noConfined modConfined modCells modClosure publicSpines

/-- Specialized 4-field `mapOutFast` for `privOnly = true` sweeps. -/
def mapOutPrivFast (post : NodeConf) (srcWidth : Nat) (srcIdx : Array Nat) : NodeConf := Id.run do
  let dstWidth := srcIdx.size
  if dstWidth == 0 then return {}
  let sz := srcWidth + 1
  if post.owned.isEmpty && post.ownedArr.isEmpty && post.ownedSpines.isEmpty && post.holders.isEmpty then
    if srcIdx.all (· < sz) then return {}
  let mut bits : Array UInt8 := Array.replicate sz 0
  for x in post.owned do
    if h : x < bits.size then bits := bits.set x (bits[x] ||| 1)
  for x in post.ownedArr do
    if h : x < bits.size then bits := bits.set x (bits[x] ||| 2)
  for x in post.ownedSpines do
    if h : x < bits.size then bits := bits.set x (bits[x] ||| 4)
  for x in post.holders do
    if h : x < bits.size then bits := bits.set x (bits[x] ||| 8)
  let mut owned : List Nat := []
  let mut ownedArr : List Nat := []
  let mut ownedSpines : List Nat := []
  let mut holders : List Nat := []
  for k in [:dstWidth] do
    let j := dstWidth - 1 - k
    let s := srcIdx[j]!
    let b : UInt8 := if s < sz then bits[s]! else 8
    if b != 0 then
      if (b &&& 1) != 0 then owned := j :: owned
      if (b &&& 2) != 0 then ownedArr := j :: ownedArr
      if (b &&& 4) != 0 then ownedSpines := j :: ownedSpines
      if (b &&& 8) != 0 then holders := j :: holders
  return { owned, ownedArr, ownedSpines, holders }

def mapOut (post : NodeConf) (srcWidth : Nat) (pushed : Bool) (mapping : Mapping) (dstWidth : Nat) : NodeConf :=
  mapOutFast post srcWidth (edgeSrcIndices pushed mapping dstWidth)

def mergePrivConf (a b : NodeConf) : NodeConf :=
  if a.owned == b.owned && a.ownedArr == b.ownedArr && a.ownedSpines == b.ownedSpines && a.holders == b.holders then a
  else
  { owned := listInter a.owned b.owned
    ownedArr := listInter a.ownedArr b.ownedArr
    ownedSpines := listInter a.ownedSpines b.ownedSpines
    holders := listUnion a.holders b.holders }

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
  inertSlots : List Nat := []
  isPlainAlloc : Bool := false
  callPreservesCp : Bool := false
  callPreservesCpHeap : Bool := false
  callPublicResult : Bool := false
  callKeepsClosed : Bool := false
  boundedWriteVal : Option Nat := none
  enablePubSpines : Bool := false
  callNoPrivLeak : Bool := false
  deriving Inhabited

/-- Collect every slot index that `plainAllocInNc`, `.writeAt`, `boundedWriteVal`,
or `callOperandsInNc` may query against `inNc` at depth `d`. -/
def ncUsedValSlots (width d : Nat) : Tm → List Nat
  | .var i => if i < d then [] else if i - d < width then [i - d] else []
  | _ => []

def ncUsedFlatSlots (width d : Nat) : Tm → List Nat
  | .var i => if i < d then [] else if i - d < width then [i - d] else []
  | .readAt _ a => ncUsedValSlots width d a
  | .makeAt .absent _ args | .arrLit args => args.flatMap (ncUsedValSlots width d)
  | .setElem a b c => ncUsedFlatSlots width d a ++ ncUsedFlatSlots width d b ++ ncUsedFlatSlots width d c
  | .writeAt _ _ b => ncUsedFlatSlots width d b
  | _ => []

def ncUsedSlots (width : Nat) (boundedWriteVal : Option Nat) (expr : Tm) : List Nat :=
  let fromPlain := match expr with
    | .letE a b => ncUsedFlatSlots width 0 a ++ ncUsedFlatSlots width 1 b
    | t => ncUsedFlatSlots width 0 t
  let fromCall := match expr with
    | .invoke .. | .construct .. =>
        ncUsedValSlots width 0 (ExpressionEffects.receiverOf expr) ++
        (ExpressionEffects.actualsOf expr).flatMap (ncUsedValSlots width 0)
    | _ => []
  let fromBounded := match boundedWriteVal with | some v => [v] | none => []
  (fromPlain ++ fromCall ++ fromBounded).eraseDups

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
  let boundedWriteVal := if enableNoConfined then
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
  let inertSlots : List Nat :=
    if isPlainAlloc || callPreservesCp || boundedWriteVal.isSome ||
        (enableNoConfined && (match node.expression with | .writeAt _ (.var _) _ => true | _ => false)) ||
        ((enableNoConfined || enableDirectPublic) && !effs.isEmpty &&
          (match node.expression with | .invoke .. | .construct .. => true | _ => false)) then
      let ctxArr := c.context.toArray
      (ncUsedSlots width boundedWriteVal node.expression).filter fun i =>
        match ctxArr[i]? with | some T => inertTy G T | none => false
    else []
  let callPublicResult := (enableNoConfined || enableDirectPublic) && !effs.isEmpty &&
    (match node.expression with | .invoke .. | .construct .. => true | _ => false) &&
    effs.all fun eff => eff.promise.isNone &&
      (eff.publicResult ||
        (eff.preservesClosedPublic && callOperandsInNc width (fun i => inertSlots.contains i) node.expression))
  let callKeepsClosed := enableNoConfined &&
    (likelySpec.any (specKeepsClosedPublic G c.context []) ||
     callNoSpecFrames.any fun fr => specKeepsClosedPublic G c.context [] (CallEffects.EffectSpec.ofFootprint fr))
  let callNoPrivLeak := match node.expression with
    | .invoke (.var f) _ _ => f < width && effs.any (·.preservesClosedOut)
    | _ => false
  { width, inspect, isInert, writeRhsInert, readStableFrom, isFreshArr,
    likelySpec, likelySpecFrame, retAliasSlot, callFrames, callNoSpecFrames, callSpecs,
    exits := normalExits node, inertSlots, isPlainAlloc, callPreservesCp, callPreservesCpHeap,
    callPublicResult, callKeepsClosed, boundedWriteVal,
    enablePubSpines := enableDirectPublic, callNoPrivLeak }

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
  let isNplCall := m.callNoPrivLeak && match node.expression with
    | .invoke (.var f) _ _ => !pre.holders.contains f
    | _ => false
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
          else if !flatPriv && isNplCall then
            (if isInert then { sh with ownedArr := [] } else { sh with ownedArr := [], holders := 0 :: sh.holders }, false)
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
        let inNc := fun i => pre.noConfined.contains i || m.inertSlots.contains i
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
    let psPost :=
      if !m.enablePubSpines then []
      else
        let shPs := pre.publicSpines.map (· + 1)
        let add0 := m.callPublicResult || isFreshPlainArrLit width node.expression ||
          (m.inspect && (isNullishTerm node.expression || match node.expression with
            | .var i => i < width && pre.publicSpines.contains i
            | _ => false))
        if add0 then 0 :: shPs else shPs
    ({ base with publicSlots := pub, freshFields := freshFieldsPostN width node.expression pre, directPublic := dpub, noConfined := ncPost, modConfined := modConfinedPostN width node.expression pre, modCells := modCellsPostN width node.expression pre, modClosure := modClosurePostN width node.expression pre, publicSpines := psPost }, esc)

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

/-- Iterative reverse post-order traversal from `start` over `edgeSrcs` and
node handlers, so dataflow sweeps visit predecessors before merges and converge
in 2–3 passes instead of FIFO exponential diamond re-queuing. -/
def computeRpo (nodes : Array Node) (edgeSrcs : Array (Array (Nat × Array Nat))) (start : Nat) : Array Nat := Id.run do
  let n := nodes.size
  if start ≥ n then return #[]
  let mut visited : Array Bool := Array.replicate n false
  let mut post : Array Nat := #[]
  -- Iterative DFS stack: `(node, nextChildIdx)`.
  let mut stack : Array (Nat × Nat) := #[(start, 0)]
  visited := visited.set! start true
  while !stack.isEmpty do
    let (u, idx) := stack.back!
    let es := edgeSrcs.getD u #[]
    let hOpt := (nodes[u]?).bind (·.handler)
    let total := es.size + (if hOpt.isSome then 1 else 0)
    if idx < total then
      stack := stack.set! (stack.size - 1) (u, idx + 1)
      let v : Nat :=
        if h : idx < es.size then (es[idx]).1
        else match hOpt with | some t => t.label | none => n
      if v < n && !visited[v]! then
        visited := visited.set! v true
        stack := stack.push (v, 0)
    else
      stack := stack.pop
      post := post.push u
  return post.reverse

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
    (privOnly : Bool := false)
    (rpoOrder : Option (Array Nat) := none)
    (startHolders : List Nat := []) : Array NodeConf × Bool := Id.run do
  let n := nodes.size
  let order : Array Nat := match rpoOrder with
    | some o => o
    | none => computeRpo nodes edgeSrcs start
  let mut allocArr := Array.replicate n false
  for a in allocPriv do
    if a < n then allocArr := allocArr.set! a true
  let mut reached := Array.replicate n false
  let mut dirty := Array.replicate n false
  let mut esc := Array.replicate n false
  let mut tbl : Array NodeConf := Array.replicate n {}
  let mut nvCache : Array (Option (Array Bool)) := if privOnly || nonViewAt.isNone then #[] else Array.replicate n none
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
    let sh := sortDedup startHolders
    tbl := tbl.set! start (if privOnly then { holders := sh } else {
      holders := sh
      publicSlots := sortDedup startPublic
      directPublic := sortDedup startDirectPublic
      noConfined := sortDedup startNoConfined
      modConfined := sortDedup startModConfined
      modCells := sortDedup startModCells
      modClosure := sortDedup startModClosure
      publicSpines := sortDedup startPublicCells })
  for _ in [:24] do
    let mut anyChanged := false
    for l in order do
      if !dirty[l]! then continue
      dirty := dirty.set! l false
      let some node := nodes[l]? | continue
      let m := metas.getD l {}
      let pre := tbl.getD l {}
      let (postN, e) := proposePostNMeta node m pre (allocArr.getD l false) (extraCallSpec l) extraConf forceNc flatPriv privOnly
      esc := esc.set! l e
      for (dst, srcIdx) in edgeSrcs.getD l #[] do
        let out0 := if privOnly then mapOutPrivFast postN m.width srcIdx else mapOutFast postN m.width srcIdx
        let out ←
          if privOnly || out0.publicSpines.isEmpty then pure out0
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
                publicSpines := out0.publicSpines.filter fun j => nv.getD j false }
        if !reached[dst]! then
          reached := reached.set! dst true
          tbl := tbl.set! dst out
          dirty := dirty.set! dst true
          anyChanged := true
        else
          let cur := tbl.getD dst {}
          let merged := if privOnly then mergePrivConf cur out else mergeConf cur out
          if merged != cur then
            tbl := tbl.set! dst merged
            dirty := dirty.set! dst true
            anyChanged := true
      if let some t := node.handler then
        if t.label < n then
          let cur := tbl.getD t.label {}
          let emptyH : NodeConf := { holders := cur.holders }
          if !reached[t.label]! then
            reached := reached.set! t.label true
            tbl := tbl.set! t.label {}
            dirty := dirty.set! t.label true
            anyChanged := true
          else
            let merged := if privOnly then mergePrivConf cur emptyH else mergeConf cur emptyH
            if merged != cur then
              tbl := tbl.set! t.label merged
              dirty := dirty.set! t.label true
              anyChanged := true
    if !anyChanged then break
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
    (modCellsEntry : List Nat := []) (modClosureEntry : List Nat := [])
    (noPrivLeakParams : Option Nat := none) : Table := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  let forceNc := preservesPublicParams.isSome
  let forceNpl := noPrivLeakParams.isSome
  let useNc := (enableNoConfined && publicEntry.isSome) || forceNc
  let hasCall := P.any fun node => match node.expression with
    | .invoke .. | .construct .. => true
    | _ => false
  if !hasCall && !forcePublic && !forceNc && !forceNpl then
    return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩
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
  if allocs.isEmpty && !hasModCall && !forcePublic && !forceNc && !forceNpl then
    return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩
  let edgeSrcs := buildEdgeSrcs metas
  let withNulls := fun (cs : List Nat) => if cs.isEmpty then [] else cs ++ nullNodes
  let startWidth := ((cls[start]?).map (·.context.length)).getD 0
  let startHolders : List Nat :=
    match noPrivLeakParams with
    | some nArgs =>
        let startCtx := ((cls[start]?).map (·.context)).getD []
        (List.range (min nArgs startWidth)).filter fun i => !inertTy G (startCtx.getD i [])
    | none => []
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
              isConfArrElemWrite m.width nc node.expression ||
              (m.callNoPrivLeak && match node.expression with
                | .invoke (.var f) _ _ => !nc.holders.contains f
                | _ => false) then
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
            (enableDirectPublic && !nc.publicSpines.isEmpty) ||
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
  let rpo := computeRpo nodes edgeSrcs start
  let runPriv := fun (allocList : List Nat) (flat : Bool) =>
    runFixedPointMeta nodes metas edgeSrcs start allocList [] extraCallSpec extraConf [] [] false [] [] none [] flat [] true (some rpo) startHolders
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
    if esc0 && !skipAllocs && !forceNpl then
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
  let (tbl, _) := runFixedPointMeta nodes metas edgeSrcs start finalAllocs startPub extraCallSpec extraConf startDirPub startNc forceNc startMc startPubCells nonViewOpt startMCells useFlat startMClos false (some rpo) startHolders
  let (framed, outside, modOutside, modOutsidePaths, callFrameNodesOut) := collect tbl
  if framed.isEmpty && outside.isEmpty && modOutside.isEmpty && !forcePublic && !forceNc && !forceNpl then
    return ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩
  let mhOpt := if modOutside.isEmpty && !forcePublic && !forceNc then none else publicEntry
  let keepMc := forceNc || !(mhOpt.isNone && !forcePublic)
  let throwOnlyList : List Nat :=
    if !forceNc && !forceNpl then []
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
        tbl.map (fun nc => { nc with publicSlots := [], freshFields := [], directPublic := [], publicSpines := [], noConfined := if forceNc then nc.noConfined else [], modConfined := if keepMc then nc.modConfined else [], modClosure := if keepMc then nc.modClosure else [] })
      else tbl
    if throwOnlyList.isEmpty then base
    else base.mapIdx fun l nc => if throwMask.getD l false then { nc with noConfined := [] } else nc
  let pathsFinal := if mhOpt.isNone && !forcePublic then [] else modOutsidePaths
  let cfFinal := if mhOpt.isNone && !forcePublic then [] else callFrameNodesOut
  return ⟨tblFinal, framed, if useFlat then chosen else withNulls chosen, outside, mhOpt, modOutside, pathsFinal, preservesPublicParams, if keepMc then startMc else [], throwOnlyList, cfFinal, if keepMc && forceNc && !startMc.isEmpty then startMCells else [], if keepMc then startMClos else [], useFlat, noPrivLeakParams⟩

/-- Compute nodes that can reach `.ret` and collect the reachable `canRet`
nodes from `start` via `normalExits`, returning `none` if any reachable `canRet`
node has a handler reaching `.ret` or (when `noMod = true`) fails a fast
necessary condition for `ClosedPublic` preservation. -/
def preservesPublicReach (G : NormalGraph ι) (nodes : Array Node) (cls : Array (PointClaim ι))
    (start : Nat) (noMod : Bool) : Option (Array Nat) := Id.run do
  let n := nodes.size
  if start >= n then return none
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
  let mut visited := Array.replicate n false
  let mut queue : List Nat := [start]
  visited := visited.set! start true
  let mut reach : Array Nat := #[]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | l :: rest =>
      queue := rest
      let some node := nodes[l]? | continue
      if !canRet[l]! then continue
      if let some t := node.handler then
        if t.label < n && canRet[t.label]! then return none
      if noMod then
        if let some c := cls[l]? then
          let width := c.context.length
          let expr := node.expression
          let maybeNonCall :=
            (Purity.inspectTerm expr && checkScope width expr) ||
            isPlainAllocHead expr ||
            (match expr with | .writeAt _ (.var _) _ => true | _ => false) ||
            (IndexWrites.boundedSlots expr).isSome
          if !maybeNonCall then
            let effs := callEffectsOfNode G c node
            let isCall := match expr with | .invoke .. | .construct .. => true | _ => false
            let callOk := effs.any fun eff =>
              (isCall && eff.promise.isNone && (eff.preservesClosedPublic || eff.preservesClosedPublicHeap)) ||
              match PromiseCalls.callerSpec eff expr with
              | some sp => specKeepsClosedPublic G c.context [] sp
              | none => specKeepsClosedPublic G c.context [] (CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff expr))
            if !callOk then return none
      reach := reach.push l
      for (t, _) in normalExits node do
        if t.label < n && !visited[t.label]! then
          visited := visited.set! t.label true
          queue := t.label :: queue
  return some reach

/-- Run one `ClosedPublic` preservation check over precomputed `metas`,
`edgeSrcs`, and reachable `canRet` nodes `reach`. -/
def checkPreservesPublicOne (G : NormalGraph ι) (nodes : Array Node) (cls : Array (PointClaim ι))
    (metas : Array ProposeNodeMeta) (edgeSrcs : Array (Array (Nat × Array Nat)))
    (reach : Array Nat) (start startWidth np : Nat)
    (publicEntry : Option (List Nat)) (startMc startMCells startMClos : List Nat)
    (needRes : Bool) : Bool := Id.run do
  if np > startWidth then return false
  let startNc := match publicEntry with
    | some mh => (List.range startWidth).filter (!mh.contains ·)
    | none => List.range np
  let (tbl, _) := runFixedPointMeta nodes metas edgeSrcs start [] [] (fun _ => none) false [] startNc true startMc [] none startMCells false startMClos false
  for l in reach do
    let some node := nodes[l]? | continue
    let m := metas.getD l {}
    let pre := tbl.getD l {}
    let inNc := fun i => pre.noConfined.contains i || m.inertSlots.contains i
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
  return true

/-- Fast untrusted check whether every reachable node of `(P, claims, start)`
passes the callee-side `ClosedPublic` preservation check for `np` entry
parameter slots (`needRes = true` for `preservesPublic`, `needRes = false` for
`preservesPublicHeap`). -/
def proposePreservesPublicOk (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start np : Nat) (publicEntry : Option (List Nat) := none) (modConfinedEntry : List Nat := [])
    (needRes : Bool := true) (modCellsEntry : List Nat := [])
    (modClosureEntry : List Nat := []) : Bool :=
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  if start >= n then false
  else
    let startWidth := ((cls[start]?).map (·.context.length)).getD 0
    if np > startWidth then false
    else
      let startMc := modConfinedEntry.filter (· < startWidth)
      let startMCells := modCellsEntry.filter (· < startWidth)
      let startMClos := modClosureEntry.filter (· < startWidth)
      match preservesPublicReach G nodes cls start (startMc.isEmpty && startMClos.isEmpty) with
      | none => false
      | some reach =>
        let metas : Array ProposeNodeMeta := (List.range n).toArray.map fun l =>
          match nodes[l]?, cls[l]? with
          | some node, some c => buildProposeNodeMeta G node c false true
          | _, _ => {}
        let edgeSrcs := buildEdgeSrcs metas
        checkPreservesPublicOne G nodes cls metas edgeSrcs reach start startWidth np publicEntry startMc startMCells startMClos needRes

/-- Fast untrusted `(preservesPublic, preservesPublicHeap)` proposal sharing
reachability, early non-preserving-call rejection, and `ProposeNodeMeta` across
the up-to-three `ClosedPublic` checks. -/
def proposePreservesPublicPair (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start np : Nat) (publicEntry pubForNc : Option (List Nat))
    (modConfinedEntry modCellsEntry modClosureEntry : List Nat) (onlyPph : Bool) : Bool × Bool :=
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  if start >= n then (false, false)
  else
    let startWidth := ((cls[start]?).map (·.context.length)).getD 0
    let startMc := modConfinedEntry.filter (· < startWidth)
    let startMCells := modCellsEntry.filter (· < startWidth)
    let startMClos := modClosureEntry.filter (· < startWidth)
    match preservesPublicReach G nodes cls start (startMc.isEmpty && startMClos.isEmpty) with
    | none => (false, false)
    | some reach =>
      let metas : Array ProposeNodeMeta := (List.range n).toArray.map fun l =>
        match nodes[l]?, cls[l]? with
        | some node, some c => buildProposeNodeMeta G node c false true
        | _, _ => {}
      let edgeSrcs := buildEdgeSrcs metas
      let ok (npArg : Nat) (needRes : Bool) (pub : Option (List Nat)) : Bool :=
        checkPreservesPublicOne G nodes cls metas edgeSrcs reach start startWidth npArg pub startMc startMCells startMClos needRes
      if !onlyPph && ok 0 true pubForNc then (true, true)
      else if !onlyPph && ok np true pubForNc then (true, false)
      else if ok 0 false publicEntry then (false, true)
      else (false, false)

/-- Fast untrusted check whether every reachable `canRet` node of
`(P, claims, start)` passes the callee-side `noPrivLeak` check for `nArgs`
entry parameter slots (non-inert slots `< nArgs` seeded into `holders`). -/
def proposeNoPrivLeakOk (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start nArgs : Nat) : Bool := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  if start >= n then return false
  let startWidth := ((cls[start]?).map (·.context.length)).getD 0
  if nArgs > startWidth then return false
  let some reach := preservesPublicReach G nodes cls start false | return false
  let metas : Array ProposeNodeMeta := (List.range n).toArray.map fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => buildProposeNodeMeta G node c false false
    | _, _ => {}
  let edgeSrcs := buildEdgeSrcs metas
  let startCtx := ((cls[start]?).map (·.context)).getD []
  let startHolders := (List.range nArgs).filter fun i => !inertTy G (startCtx.getD i [])
  let (tbl, _) := runFixedPointMeta nodes metas edgeSrcs start [] [] (fun _ => none) false [] [] false [] [] none [] false [] true none startHolders
  for l in reach do
    let some node := nodes[l]? | continue
    let m := metas.getD l {}
    let pre := tbl.getD l {}
    let isNplCall := m.callNoPrivLeak && match node.expression with
      | .invoke (.var f) _ _ => !pre.holders.contains f
      | _ => false
    let stepOk :=
      freeSlotsNotIn m.width 0 pre.holders node.expression ||
      (noAllocInspect node.expression && checkScope m.width node.expression) ||
      (match node.expression with
       | .writeAt f (.var x) (.var y) =>
           f != arraySpineKey && x < m.width && y < m.width && !pre.holders.contains y
       | _ => false) ||
      isNplCall
    if !stepOk then return false
  return true

end Propose

end Verification.LocalConfinement
