module

public import Verification.Programs.EffectSpecCheck.Checker

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

/-! ## Untrusted `Table` proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def listInterP {α : Type} [BEq α] (a b : List α) : List α :=
  if a.isEmpty || b.isEmpty then [] else a.filter b.contains

def mergeSpecNode (spec : CallEffects.EffectSpec) (a b : SpecNode) : SpecNode :=
  let orFresh :=
    if a.orFresh.isEmpty && b.orFresh.isEmpty &&
        (!specSpinesGrow spec || (a.links.isEmpty && b.links.isEmpty)) then []
    else
      let orFreshA := (a.orFresh ++ (if specSpinesGrow spec then a.links else [])).eraseDups
      let orFreshB := (b.orFresh ++ (if specSpinesGrow spec then b.links else [])).eraseDups
      ((orFreshA.filter fun (j, x, q) => orFreshB.contains (j, x, q) || b.freshArr.contains j) ++
       (orFreshB.filter fun (j, _, _) => a.freshArr.contains j)).eraseDups
  let freshArrInter := listInterP a.freshArr b.freshArr
  let freshArrNull :=
    if a.freshArrNull.isEmpty && b.freshArrNull.isEmpty &&
        (a.freshArr.isEmpty || b.inert.isEmpty) && (b.freshArr.isEmpty || a.inert.isEmpty) then []
    else
      let faA := (a.freshArrNull ++ a.freshArr).eraseDups
      let faB := (b.freshArrNull ++ b.freshArr).eraseDups
      ((faA.filter fun j => (faB.contains j || b.inert.contains j) && !freshArrInter.contains j) ++
       (faB.filter fun j => a.inert.contains j && !freshArrInter.contains j)).eraseDups
  let freshObj :=
    let base := listInterP a.freshObj b.freshObj
    if (a.freshObj.isEmpty || b.inert.isEmpty) && (b.freshObj.isEmpty || a.inert.isEmpty) then base
    else
      let aIn := a.freshObj.filter fun j => b.inert.contains j
      let bIn := b.freshObj.filter fun j => a.inert.contains j
      (base ++ aIn ++ bIn).eraseDups
  let freshView :=
    let base := listInterP a.freshView b.freshView
    if (a.freshView.isEmpty || b.inert.isEmpty) && (b.freshView.isEmpty || a.inert.isEmpty) then base
    else
      let aNil := a.freshView.filter fun p => p.2.isEmpty && b.inert.contains p.1
      let bNil := b.freshView.filter fun p => p.2.isEmpty && a.inert.contains p.1
      (base ++ aNil ++ bNil).eraseDups
  let linksInter := listInterP a.links b.links
  let linkOrInert :=
    let base := listInterP a.linkOrInert b.linkOrInert
    let aFromB := if a.links.isEmpty || b.inert.isEmpty then [] else
      a.links.filterMap fun (j, x, q) => if q.isEmpty && b.inert.contains j then some (j, x) else none
    let bFromA := if b.links.isEmpty || a.inert.isEmpty then [] else
      b.links.filterMap fun (j, x, q) => if q.isEmpty && a.inert.contains j then some (j, x) else none
    let aLoi := if a.linkOrInert.isEmpty || b.inert.isEmpty then [] else
      a.linkOrInert.filter fun p => b.inert.contains p.1
    let bLoi := if b.linkOrInert.isEmpty || a.inert.isEmpty then [] else
      b.linkOrInert.filter fun p => a.inert.contains p.1
    let aLoiLink := if a.linkOrInert.isEmpty || b.links.isEmpty then [] else
      a.linkOrInert.filter fun p => b.links.contains (p.1, p.2, [])
    let bLoiLink := if b.linkOrInert.isEmpty || a.links.isEmpty then [] else
      b.linkOrInert.filter fun p => a.links.contains (p.1, p.2, [])
    let raw := base ++ aFromB ++ bFromA ++ aLoi ++ bLoi ++ aLoiLink ++ bLoiLink
    if raw.isEmpty then [] else raw.eraseDups
  { links := linksInter
    freshSpines := listInterP a.freshSpines b.freshSpines
    freshArr := freshArrInter
    freshArrNull := freshArrNull
    freshObj := freshObj
    freshObjExact := listInterP a.freshObjExact b.freshObjExact
    freshArrFields := listInterP a.freshArrFields b.freshArrFields
    freshObjArr := listInterP a.freshObjArr b.freshObjArr
    freshView := freshView
    freshViewCells := listInterP a.freshViewCells b.freshViewCells
    orFresh := orFresh
    orFreshCell := listInterP a.orFreshCell b.orFreshCell
    modOwned := listInterP a.modOwned b.modOwned
    modOwnedArr := listInterP a.modOwnedArr b.modOwnedArr
    modOwnedView := listInterP a.modOwnedView b.modOwnedView
    modNested := listInterP a.modNested b.modNested
    modLazy := listInterP a.modLazy b.modLazy
    modClosure := listInterP a.modClosure b.modClosure
    modGetFn := listInterP a.modGetFn b.modGetFn
    inert := listInterP a.inert b.inert
    freshClosures := listInterP a.freshClosures b.freshClosures
    purePrefix := a.purePrefix && b.purePrefix
    spinesExtendPrefix := a.spinesExtendPrefix && b.spinesExtendPrefix
    linkOrInert := linkOrInert }

def mergeHandlerSpecNode (a b : SpecNode) : SpecNode :=
  { links := listInterP a.links b.links
    freshObj := listInterP a.freshObj b.freshObj
    freshObjExact := listInterP a.freshObjExact b.freshObjExact
    freshView := listInterP a.freshView b.freshView
    modOwned := listInterP a.modOwned b.modOwned
    modOwnedView := listInterP a.modOwnedView b.modOwnedView
    modNested := listInterP a.modNested b.modNested
    modClosure := listInterP a.modClosure b.modClosure
    modGetFn := listInterP a.modGetFn b.modGetFn
    inert := listInterP a.inert b.inert
    freshClosures := listInterP a.freshClosures b.freshClosures
    purePrefix := a.purePrefix && b.purePrefix
    spinesExtendPrefix := a.spinesExtendPrefix && b.spinesExtendPrefix
    linkOrInert := listInterP a.linkOrInert b.linkOrInert }

def filterNatSrc (xs : List Nat) (srcIdx : Array Nat) : List Nat :=
  if xs.isEmpty then []
  else Id.run do
    let sz := LocalConfinement.maxNatList xs + 1
    let mut mask := Array.replicate sz false
    for x in xs do
      if x < sz then mask := mask.set! x true
    let dstWidth := srcIdx.size
    let mut out : List Nat := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      if mask.getD srcIdx[j]! false then
        out := j :: out
    return out

def mapKeyedSrc {α β : Type} (xs : List α) (keyOf : α → Nat) (mk : Nat → α → β) (srcIdx : Array Nat) : List β :=
  if xs.isEmpty then []
  else Id.run do
    let sz := xs.foldl (fun m a => let k := keyOf a; if k > m then k else m) 0 + 1
    let mut buckets : Array (List α) := Array.replicate sz []
    for a in xs do
      let k := keyOf a
      if k < sz then buckets := buckets.set! k (a :: buckets[k]!)
    let dstWidth := srcIdx.size
    let mut out : List β := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      for a in buckets.getD srcIdx[j]! [] do
        out := mk j a :: out
    return out

def mapOutSpecFast (post : SpecNode) (srcIdx : Array Nat) : SpecNode :=
  let dstWidth := srcIdx.size
  { links := mapKeyedSrc post.links (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    freshSpines := filterNatSrc post.freshSpines srcIdx
    freshArr := filterNatSrc post.freshArr srcIdx
    freshArrNull := filterNatSrc post.freshArrNull srcIdx
    freshObj := filterNatSrc post.freshObj srcIdx
    freshObjExact := filterNatSrc post.freshObjExact srcIdx
    freshArrFields := filterNatSrc post.freshArrFields srcIdx
    freshObjArr := filterNatSrc post.freshObjArr srcIdx
    freshView := mapKeyedSrc post.freshView (·.1) (fun j (_, q) => (j, q)) srcIdx
    freshViewCells := mapKeyedSrc post.freshViewCells (·.1) (fun j (_, q) => (j, q)) srcIdx
    orFresh := mapKeyedSrc post.orFresh (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    orFreshCell := mapKeyedSrc post.orFreshCell (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    modOwned := filterNatSrc post.modOwned srcIdx
    modOwnedArr := filterNatSrc post.modOwnedArr srcIdx
    modOwnedView := filterNatSrc post.modOwnedView srcIdx
    modNested := filterNatSrc post.modNested srcIdx
    modLazy := filterNatSrc post.modLazy srcIdx
    modClosure := filterNatSrc post.modClosure srcIdx
    modGetFn := if post.modGetFn.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        let sj := srcIdx[j]!
        slots.filterMap fun r => if post.modGetFn.contains (sj, srcIdx[r]!) then some (j, r) else none
    inert := filterNatSrc post.inert srcIdx
    freshClosures := if post.freshClosures.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        let sj := srcIdx[j]!
        (post.freshClosures.filter (·.1 == sj)).filterMap fun (_, idx, cs) =>
          match cs.mapM (fun oc => match oc with
            | none => some none
            | some c => (slots.find? fun u => srcIdx[u]! == c).map some) with
          | some cs' => some (j, idx, cs')
          | none => none
    purePrefix := post.purePrefix
    spinesExtendPrefix := post.spinesExtendPrefix
    linkOrInert := mapKeyedSrc post.linkOrInert (·.1) (fun j (_, x) => (j, x)) srcIdx }

def mapOutSpec (post : SpecNode) (pushed : Bool) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  mapOutSpecFast post (LocalConfinement.edgeSrcIndices pushed m dstWidth)

def filterNatHand (xs : List Nat) (rawSlots : Array Nat) : List Nat :=
  if xs.isEmpty then []
  else Id.run do
    let sz := LocalConfinement.maxNatList xs + 1
    let mut mask := Array.replicate sz false
    for x in xs do
      if x < sz then mask := mask.set! x true
    let dstWidth := rawSlots.size
    let mut out : List Nat := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      match rawSlots[j]! with
      | 0 => pure ()
      | s + 1 => if mask.getD s false then out := j :: out
    return out

def mapKeyedHand {α β : Type} (xs : List α) (keyOf : α → Nat) (mk : Nat → α → β) (rawSlots : Array Nat) : List β :=
  if xs.isEmpty then []
  else Id.run do
    let sz := xs.foldl (fun m a => let k := keyOf a; if k > m then k else m) 0 + 1
    let mut buckets : Array (List α) := Array.replicate sz []
    for a in xs do
      let k := keyOf a
      if k < sz then buckets := buckets.set! k (a :: buckets[k]!)
    let dstWidth := rawSlots.size
    let mut out : List β := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      match rawSlots[j]! with
      | 0 => pure ()
      | s + 1 =>
        for a in buckets.getD s [] do
          out := mk j a :: out
    return out

def mapHandlerSpecFast (pre : SpecNode) (rawSlots : Array Nat) : SpecNode :=
  let dstWidth := rawSlots.size
  { links := mapKeyedHand pre.links (·.1) (fun j (_, x, q) => (j, x, q)) rawSlots
    freshObj := filterNatHand pre.freshObj rawSlots
    freshObjExact := filterNatHand pre.freshObjExact rawSlots
    freshView := if pre.freshView.isEmpty then [] else
      let emptyKs := pre.freshView.filterMap fun (k, q) => if q.isEmpty then some k else none
      (filterNatHand emptyKs rawSlots).map fun j => (j, [])
    modOwned := filterNatHand pre.modOwned rawSlots
    modOwnedView := filterNatHand pre.modOwnedView rawSlots
    modNested := filterNatHand pre.modNested rawSlots
    modClosure := filterNatHand pre.modClosure rawSlots
    modGetFn := if pre.modGetFn.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        match rawSlots[j]! with
        | 0 => []
        | k₁ + 1 =>
          slots.filterMap fun r =>
            match rawSlots[r]! with
            | 0 => none
            | k₂ + 1 => if pre.modGetFn.contains (k₁, k₂) then some (j, r) else none
    inert := filterNatHand pre.inert rawSlots
    freshClosures := if pre.freshClosures.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        match rawSlots[j]! with
        | 0 => []
        | k + 1 =>
          (pre.freshClosures.filter (·.1 == k)).filterMap fun (_, idx, cs) =>
            match cs.mapM (fun oc => match oc with
              | none => some none
              | some c => (slots.find? fun u =>
                  match rawSlots[u]! with | 0 => false | u' + 1 => u' == c).map some) with
            | some cs' => some (j, idx, cs')
            | none => none
    linkOrInert := mapKeyedHand pre.linkOrInert (·.1) (fun j (_, x) => (j, x)) rawSlots }

def mapHandlerSpec (pre : SpecNode) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  mapHandlerSpecFast pre (LocalConfinement.edgeSrcIndices true m dstWidth)

def clauseHeadTag : PositiveNormalization.Clause (Ty ι) → Nat
  | .top | .source => 0
  | .str | .strLit _ => 1
  | .num | .numLit _ => 2
  | .bool | .boolLit _ => 3
  | .nul => 4
  | .undef => 5
  | .bigint => 6
  | .symbol => 7
  | .arrs _ _ | .ctors .. => 8
  | .callable .. => 9
  | .refs f _ _ _ _ _ _ | .dict f _ _ _ _ _ _ _ _ =>
    if f.any (·.1 == arraySpineKey) then 10 else 11
  | _ => 0

def termHeadTags (G : NormalGraph ι) (c : PointClaim ι) : Tm → List Nat
  | .str _ => [1]
  | .num _ => [2]
  | .tru | .fls => [3]
  | .nul => [4]
  | .undef => [5]
  | .bigint _ => [6]
  | .sym _ => [7]
  | .var j => match c.context[j]? with
    | some A => (expand G A).map clauseHeadTag
    | none => [0]
  | _ => [0]

def headTagsCompat (a p : List Nat) : Bool :=
  a.isEmpty || p.isEmpty || a.any (· == 0) || p.any (· == 0) ||
  a.any fun t =>
    p.contains t ||
    (t == 9 && (p.contains 8 || p.contains 11)) ||
    (p.contains 9 && (t == 8 || t == 11))

/-- Collect candidate call effects from the callee type of `t` in `c.context`,
filtering fixed overloads by argument count and clause head compatibility.
Untrusted: `checkNode` checks the actual selected effect. -/
def callCandidateEffects (G : NormalGraph ι) (c : PointClaim ι) (t : Tm) : List CallEffects.Effect :=
  let args : List Tm := match t with
    | .invoke _ _ xs => xs
    | .construct _ xs => xs
    | _ => []
  let argTags : List (List Nat) := args.map (termHeadTags G c)
  let argsCompat (params : List (Ty ι)) : Bool :=
    params.length == argTags.length &&
    (argTags.zip params).all fun (atags, pty) =>
      headTagsCompat atags ((expand G pty).map clauseHeadTag)
  let filterFixed {α : Type} (getArgs : α → List (Ty ι)) (getEff : α → CallEffects.Effect)
      (xs : List α) : List CallEffects.Effect :=
    let compat := xs.filter fun x => argsCompat (getArgs x)
    let chosen := if !compat.isEmpty then compat
      else
        let arity := xs.filter fun x => (getArgs x).length == args.length
        if !arity.isEmpty then arity else xs
    chosen.map getEff
  let filterRest {α : Type} (getFixed : α → List (Ty ι)) (getEff : α → CallEffects.Effect)
      (xs : List α) : List CallEffects.Effect :=
    let compat := xs.filter fun x =>
      let fp := getFixed x
      fp.length ≤ argTags.length &&
      (argTags.zip fp).all fun (atags, pty) => headTagsCompat atags ((expand G pty).map clauseHeadTag)
    let chosen := if !compat.isEmpty then compat else xs
    chosen.map getEff
  let effectsOfTy (F : Ty ι) : List CallEffects.Effect :=
    (expand G F).flatMap fun cl => match cl with
      | .arrs a v =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | .ctors a v .. =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | .callable _ _ a v _ =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | _ => []
  let fromClause (k : PropKey) (cl : PositiveNormalization.Clause (Ty ι)) : List CallEffects.Effect :=
    let fromMethods (ms : List (MethodMembers.Sig (Ty ι))) : List CallEffects.Effect :=
      (ms.filter (·.key == k)).flatMap fun m =>
        let fa := filterFixed (·.arguments) (·.effect) m.calls
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) m.rests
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
  let effs : List CallEffects.Effect := match t with
    | .invoke (.var fi) _ _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .construct (.var fi) _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .invoke (.readAt k (.var obj)) _ _ => match c.context[obj]? with | some O => effectsOfField O k | none => []
    | _ => []
  effs.eraseDups

/-- Precomputed per-node classification for `proposeTable` so `expand G` runs at
most once per node rather than once per fixed-point iteration. -/
inductive NodeHint
  | skip
  | pure (fieldReadOk resInert : Bool)
  | pureThrow
  | fieldWrite (extOk keepsC keepsF : Bool)
  | elemWrite (extOk withinOk keepsF : Bool)
  | call (resInert : Bool) (effs : List CallEffects.Effect)

def classifyNode (G : NormalGraph ι) (skip : Bool) (c : PointClaim ι) (node : Node) : NodeHint :=
  if skip then .skip
  else
    let width := c.context.length
    let t := node.expression
    let resInert := LocalConfinement.inertTy G c.type
    if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
      let fieldReadOk := match t with
        | .readAt (.str f) (.var j) =>
          match c.context[j]? with
          | some A => G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)
          | none => false
        | _ => false
      .pure fieldReadOk resInert
    else if isPureThrow width t then
      .pureThrow
    else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
      let frame := ExpressionEffects.fieldWriteFrame i f
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      let keepsF := stepKeepsFields frame
      .fieldWrite extOk keepsC keepsF
    else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
      let frame := ExpressionEffects.elemWriteFrame i δ
      let extOk := stepSpinesExtend frame
      let withinOk := stepSpinesWithin frame
      let keepsF := stepKeepsFields frame
      .elemWrite extOk withinOk keepsF
    else
      .call resInert (callCandidateEffects G c t)

def proposeStepHint (G : NormalGraph ι) (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (ce : ConfinedEntry) (owned : List Nat) (freshCodes : List (CodeEntry ι)) (inTys : List (Ty ι))
    (c : PointClaim ι) (node : Node) (hint : NodeHint) (pre : SpecNode) (usePlainFresh : Bool := false) : SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  match hint with
  | .skip =>
    { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
      freshObjExact := sh.freshObjExact,
      freshView := sh.freshView.filter (·.2.isEmpty),
      modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
      modNested := sh.modNested, modClosure := sh.modClosure,
      modGetFn := sh.modGetFn, inert := sh.inert, freshClosures := sh.freshClosures,
      linkOrInert := sh.linkOrInert }
  | .pure fieldReadOk resInert =>
    let resIn := if resInert then [0] else []
    let outLinks := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          (pre.links.filter fun (j', x, q) =>
            j' == j && ((pre.purePrefix && PropKey.str f != arraySpineKey) || specKeepsBaseRegion spec pub inWidth (.path x q (.str f)))).map
            fun (_, x, q) => (0, x, q ++ [f])
        else []
      | _ => []
    let outFreshSpines := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrNull := match t with
      | .var j => if pre.freshArrNull.contains j then [0] else []
      | .readAt (.str _) (.var j) =>
        if fieldReadOk && j < width && pre.freshArrFields.contains j then [0] else []
      | _ => []
    let outFreshObj := match t with
      | .var j => if pre.freshObj.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ =>
        if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t ||
           isFreshObjElemRead width pre.freshObjArr t then [0] else []
    let outFreshObjExact := match t with
      | .var j => if pre.freshObjExact.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrFields := match t with
      | .var j => if pre.freshArrFields.contains j then [0] else []
      | .makeAt .absent _ es =>
        if es.all (fun e => isInertLit e || match e with
          | .var u => u < width && (pre.freshArr.contains u || pre.freshArrNull.contains u || pre.inert.contains u)
          | _ => false) then [0] else []
      | _ => []
    let outFreshObjArr := match t with
      | .var j => if pre.freshObjArr.contains j then [0] else []
      | _ => if isFreshObjArrLitTerm width pre.freshObj pre.inert t then [0] else []
    let outFreshView := match t with
      | .var j => (pre.freshView.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshView ks es
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          pre.freshView.filterMap fun (j', q) =>
            if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
            else none
        else []
      | _ => []
    let outFreshViewCells := match t with
      | .var j => (pre.freshViewCells.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshViewCells ks es
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          pre.freshViewCells.filterMap fun (j', q) =>
            if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
            else none
        else []
      | _ => []
    let outOrFresh := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    let outModOwned := match t with
      | .var j => if pre.modOwned.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedArr := match t with
      | .var j => if pre.modOwnedArr.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedView := match t with
      | .var j => if pre.modOwnedView.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModNested := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModClosure := match t with
      | .var j => if pre.modClosure.contains j then [0] else []
      | _ => []
    let outModGetFn := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    let outInert := match t with
      | .var j => if pre.inert.contains j then [0] else resIn
      | _ => if isInertLit t then [0] else resIn
    let outFreshClosures := match t with
      | .var j => (pre.freshClosures.filter (·.1 == j)).map fun (_, idx, cs) => (0, idx, cs.map (Option.map (· + 1)))
      | _ => match matchFreshCode G inTys c.context pre freshCodes t with
        | some (idx, cs) => [(0, idx, cs.map (Option.map (· + 1)))]
        | none => []
    let outLinkOrInert := match t with
      | .var j => (pre.linkOrInert.filter (·.1 == j)).map fun (_, x) => (0, x)
      | _ => []
    { links := if outLinks.isEmpty then sh.links else (outLinks ++ sh.links).eraseDups
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      freshArrNull := outFreshArrNull ++ sh.freshArrNull
      freshObj := outFreshObj ++ sh.freshObj
      freshObjExact := outFreshObjExact ++ sh.freshObjExact
      freshArrFields := outFreshArrFields ++ sh.freshArrFields
      freshObjArr := outFreshObjArr ++ sh.freshObjArr
      freshView := if outFreshView.isEmpty then sh.freshView else (outFreshView ++ sh.freshView).eraseDups
      freshViewCells := if outFreshViewCells.isEmpty then sh.freshViewCells else (outFreshViewCells ++ sh.freshViewCells).eraseDups
      orFresh := if outOrFresh.isEmpty then sh.orFresh else (outOrFresh ++ sh.orFresh).eraseDups
      orFreshCell := if outOrFreshCell.isEmpty then sh.orFreshCell else (outOrFreshCell ++ sh.orFreshCell).eraseDups
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modOwnedView := outModOwnedView ++ sh.modOwnedView
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modClosure := outModClosure ++ sh.modClosure
      modGetFn := if outModGetFn.isEmpty then sh.modGetFn else (outModGetFn ++ sh.modGetFn).eraseDups
      inert := outInert ++ sh.inert
      freshClosures := if outFreshClosures.isEmpty then sh.freshClosures else (outFreshClosures ++ sh.freshClosures).eraseDups
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := if outLinkOrInert.isEmpty then sh.linkOrInert else (outLinkOrInert ++ sh.linkOrInert).eraseDups }
  | .pureThrow => sh
  | .fieldWrite extOk keepsC keepsF =>
    if isFreshCellWrite width spec pre t then
      { sh with
        freshArrFields := []
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else
      let keepsLazy := keepsC || (extOk && match t with
        | .writeAt kw (.var _) (.var u) => kw == cellKey && u < width && pre.modOwnedArr.contains u && pre.modOwnedView.contains u
        | _ => false)
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        freshArrNull := if extOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshArrFields := if extOk && keepsF then sh.freshArrFields else []
        freshObjArr := if extOk then sh.freshObjArr else []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if extOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if extOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
  | .elemWrite extOk withinOk keepsF =>
    if isFreshCellWrite width spec pre t then
      { sh with
        freshArrFields := []
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if withinOk then sh.freshArr else []
        freshArrNull := if withinOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshArrFields := if withinOk then sh.freshArrFields else []
        freshObjArr := []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if withinOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if withinOk then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
  | .call resInert effs =>
    let resIn := if resInert then [0] else []
    if isFreshCellWrite width spec pre t then
      { sh with
        freshArrFields := []
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else if isModClosureCall width spec false pre t then
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := sh.freshArr
        freshArrNull := sh.freshArrNull
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshArrFields := sh.freshArrFields
        freshObjArr := sh.freshObjArr
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := []
        orFresh := []
        orFreshCell := []
        modOwned := 0 :: sh.modOwned
        modOwnedArr := []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        linkOrInert := sh.linkOrInert }
    else if (matchFreshClosureCall G c.context false pre freshCodes t).isSome then
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := sh.freshArr
        freshArrNull := sh.freshArrNull
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := sh.freshObjArr
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        orFresh := sh.orFresh
        orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        modOwned := sh.modOwned
        modOwnedArr := sh.modOwnedArr
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        purePrefix := pre.purePrefix
        spinesExtendPrefix := pre.spinesExtendPrefix
        linkOrInert := sh.linkOrInert }
    else
      let feasible := effs.filter fun e => callFitsSpec spec pub inWidth false pre t e
      let effs' := if feasible.isEmpty then effs else feasible
      let nonempty := !effs'.isEmpty
      let extOk := nonempty && effs'.all fun e => stepSpinesExtend e.schema.normal.frame || e.spec.any specStepSpinesExtend
      let withinOk := nonempty && effs'.all fun e => stepSpinesWithin e.schema.normal.frame e.schema.normal.ensures || e.spec.any specStepSpinesWithin
      let keepNonConf := usePlainFresh && nonempty && effs'.all fun e => e.spec.any specStepSpinesKeepNonConfined
      let withinNonConf := withinOk || keepNonConf
      let keepsCK := nonempty && effs'.all fun e => stepKeepsCellKey e.schema.normal.frame || e.spec.any specStepKeepsCellKey
      let keepsLazy := withinOk && keepsCK
      let keepsF := nonempty && effs'.all fun e => stepKeepsFields e.schema.normal.frame || e.spec.any specStepKeepsFields
      let keepsOwnF := nonempty && effs'.all fun e => stepKeepsOwnFields e.schema.normal.frame || e.spec.any specStepKeepsOwnFields
      let keepsAll := nonempty && effs'.all fun e => e.schema.normal.frame.all (·.2 == .keep) || e.spec.any specStepKeepsAll
      let keepsObjArr := keepsAll || (nonempty && effs'.all fun e => isFreshObjAppendCall width pre t e)
      let freshRes := nonempty && effs'.all fun e => e.poly.isNone && e.schema.normal.freshRegionResult
      let freshObj := nonempty && effs'.all fun e => e.poly.isNone && e.schema.normal.freshObjectResult
      let freshAF := nonempty && effs'.all fun e => e.poly.isNone && e.schema.normal.freshArrFieldsResult
      let freshObjElem := keepsAll && effs'.any fun e => isFreshObjElemReadCall width pre.freshObjArr t e
      let freshView := nonempty && effs'.all fun e => e.poly.isNone && e.schema.normal.freshBufferResult
      let returnsRecv := nonempty && effs'.all fun e => e.schema.normal.returnsReceiver
      let isNestedGet := match t with
        | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
        | _ => false
      let keptOFC := if withinOk then
          if keepsCK then sh.orFreshCell
          else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        else []
      let keptMA := if withinOk then sh.modOwnedArr
        else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
      let basePost : SpecNode := {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := (if freshRes then [0] else []) ++ (if withinNonConf then sh.freshArr else [])
        freshArrNull := if withinNonConf then sh.freshArrNull else []
        freshObj := (if freshObj || freshObjElem then [0] else []) ++ sh.freshObj
        freshObjExact := (if freshObj then [0] else []) ++ sh.freshObjExact
        freshArrFields := (if freshAF then [0] else []) ++ (if withinOk && keepsF then sh.freshArrFields else [])
        freshObjArr := if keepsObjArr then sh.freshObjArr else []
        freshView := (if freshView then [(0, [])] else []) ++
          (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
        freshViewCells := (if freshView then [(0, [])] else []) ++
          (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
           else if keepNonConf then sh.freshViewCells.filter (·.2.isEmpty) else [])
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := keptOFC
        modOwned := (if freshObj || isNestedGet then [0] else []) ++ sh.modOwned
        modOwnedArr := (if freshView && freshObj then [0] else []) ++ keptMA
        modOwnedView := (if freshView then [0] else []) ++ sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        purePrefix := pre.purePrefix && keepsOwnF
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
      if returnsRecv then
        match callPosSlot t 0 with
        | some r => copyReceiverToResult r basePost
        | none => basePost
      else basePost

/-- Compute for each node `l < pArr.size` whether any path from `l` can reach a
`.ret` node. Nodes that cannot reach `.ret` (except `start`) may be marked
`throwOnly` when `onThrow = false`. -/
def computeThrowOnly (pArr : Array Node) (start : Nat) : Array Bool := Id.run do
  let n := pArr.size
  let mut preds : Array (List Nat) := Array.replicate n []
  let mut canRet : Array Bool := Array.replicate n false
  let mut q : Array Nat := #[]
  for l in List.range n do
    match pArr[l]? with
    | some node =>
      let isThrow := match node.expression with | .throw _ => true | _ => false
      if !isThrow then
        if node.continuation matches .ret then
          canRet := canRet.set! l true
          q := q.push l
        for (t, _) in LocalConfinement.normalExits node do
          if t.label < n then
            preds := preds.set! t.label (l :: preds.getD t.label [])
      match node.handler with
      | some t =>
        if t.label < n then
          preds := preds.set! t.label (l :: preds.getD t.label [])
      | none => pure ()
    | none => pure ()
  let mut head : Nat := 0
  while head < q.size do
    let u := q[head]!
    head := head + 1
    for p in preds.getD u [] do
      if !canRet.getD p false then
        canRet := canRet.set! p true
        q := q.push p
  let mut res : Array Bool := Array.replicate n false
  for l in List.range n do
    if l != start && !canRet.getD l false then
      res := res.set! l true
  return res

/-- Propose an untrusted `Table` for checking `spec` on `(P, claims, start)` via
worklist greatest-fixed-point propagation from `start`, seeded with `ce`. -/
def proposeTable (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (spec : CallEffects.EffectSpec) (ce : ConfinedEntry := {})
    (skipNodes : Nat → Bool := fun _ => false)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (confOwned : Nat → List Nat := fun _ => [])
    (freshCodes : List (CodeEntry ι) := [])
    (allowThrowOnly : Bool := false)
    (inTys : List (Ty ι) := []) : Table := Id.run do
  let pArr := P.toArray
  let cArr := claims.toArray
  let n := pArr.size
  let toArr : Array Bool := if allowThrowOnly then computeThrowOnly pArr start else Array.replicate n false
  let mut reached : Array Bool := Array.replicate n false
  let mut nodes : Array SpecNode := Array.replicate n {}
  let mut hints : Array (Option NodeHint) := Array.replicate n none
  let mut dirty : Array Bool := Array.replicate n false
  if start < n then
    let startWidth := match cArr[start]? with | some c => c.context.length | none => 0
    let initLinks := (List.range startWidth).map fun i => (i, i, [])
    reached := reached.set! start true
    dirty := dirty.set! start true
    nodes := nodes.set! start {
      links := initLinks
      modOwned := ce.modOwned
      modOwnedArr := ce.modOwnedArr
      modOwnedView := ce.modOwnedArr
      modNested := ce.modNested
      modLazy := ce.modLazy
      modClosure := ce.modClosure
      purePrefix := true
      spinesExtendPrefix := true
    }
  let widths : Array Nat := cArr.map (·.context.length)
  let edgeSrcs : Array (Array (Nat × Array Nat)) := pArr.map fun node =>
    ((LocalConfinement.normalExits node).filterMap fun (t, pushed) =>
      if t.label < n && !toArr.getD t.label false then
        some (t.label, LocalConfinement.edgeSrcIndices pushed t.mapping (widths.getD t.label 0))
      else none).toArray
  let order : Array Nat := LocalConfinement.computeRpo pArr edgeSrcs start
  let mut anyDirty : Bool := start < n
  let maxPasses := 64
  for _ in [:maxPasses] do
    if !anyDirty then break
    anyDirty := false
    for l in order do
      if !dirty.getD l false then continue
      dirty := dirty.set! l false
      if toArr.getD l false then continue
      match pArr[l]?, cArr[l]? with
      | some node, some cl =>
        let hint := match hints.getD l none with
          | some h => h
          | none => classifyNode G (skipNodes l) cl node
        if (hints.getD l none).isNone then
          hints := hints.set! l (some hint)
        let pre := nodes.getD l {}
        let post := proposeStepHint G spec pub inWidth ce (confOwned l) freshCodes inTys cl node hint pre allowThrowOnly
        for (dst, srcIdx) in edgeSrcs.getD l #[] do
          let cand := mapOutSpecFast post srcIdx
          if !reached.getD dst false then
            reached := reached.set! dst true
            nodes := nodes.set! dst cand
            dirty := dirty.set! dst true
            anyDirty := true
          else
            let old := nodes.getD dst {}
            let merged := mergeSpecNode spec old cand
            if merged != old then
              nodes := nodes.set! dst merged
              dirty := dirty.set! dst true
              anyDirty := true
        match node.handler with
        | none => pure ()
        | some t =>
          if t.label < n && !toArr.getD t.label false then
            let dstWidth := widths.getD t.label 0
            let cand := mapHandlerSpec pre t.mapping dstWidth
            if !reached.getD t.label false then
              reached := reached.set! t.label true
              nodes := nodes.set! t.label cand
              dirty := dirty.set! t.label true
              anyDirty := true
            else
              let old := nodes.getD t.label {}
              let merged := mergeHandlerSpecNode old cand
              if merged != old then
                nodes := nodes.set! t.label merged
                dirty := dirty.set! t.label true
                anyDirty := true
      | _, _ => pure ()
  if allowThrowOnly then
    for l in List.range n do
      if toArr.getD l false then
        nodes := nodes.set! l { throwOnly := true }
  return { nodes }

/-- Untrusted diagnostic explaining why `checkNode` refused label `l`. -/
def diagnoseNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := [])
    (freshObj : Bool := false) (freshArrFields : Bool := false) : String :=
  let pre := tbl.at l
  if useThrowOnly && !onThrow && pre.throwOnly then s!"effect spec at node {l}: throwOnly"
  else
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  if skipNodes l then s!"effect spec at node {l}: skip-edge"
  else match extraSpec with
  | some csp =>
    if !extraFitsSpec spec pub inWidth needExc pre csp then s!"effect spec at node {l}: extraSpec"
    else s!"effect spec at node {l}: extra-edge"
  | none =>
    match stepCheck G images codes sums spec needExc c node stepK deriv pre pub inWidth ce owned freshCodes inTys useThrowOnly with
    | some post =>
      let retOk := match node.continuation with
        | .ret => (!freshRegion || post.freshArr.contains 0) && (!freshObj || post.freshObjExact.contains 0) && (!freshArrFields || post.freshArrFields.contains 0)
        | _ => true
      if !retOk then s!"effect spec at node {l}: freshReturn"
      else s!"effect spec at node {l}: edge"
    | none =>
      let t := node.expression
      if (ExpressionEffects.denseWriteSlot G c.context stepK t).isSome then s!"effect spec at node {l}: denseWrite"
      else if (ExpressionEffects.fieldWriteStep G c.context t).isSome then s!"effect spec at node {l}: fieldWrite"
      else if (ExpressionEffects.elemWriteStep G c.context t).isSome then s!"effect spec at node {l}: elemWrite"
      else match deriv with
      | none => s!"effect spec at node {l}: no-deriv"
      | some d =>
        if !LocalConfinement.derivChecked G images codes sums c node stepK d then s!"effect spec at node {l}: derivChecked"
        else if !ExpressionEffects.selectedOperands d then s!"effect spec at node {l}: selectedOperands"
        else match ExpressionEffects.selectedEffect d with
        | none => s!"effect spec at node {l}: no-selectedEffect"
        | some eff => s!"effect spec at node {l}: callFitsSpec(spec={eff.spec.isSome},frame={eff.schema.normal.frame.length},sExt={pre.spinesExtendPrefix})"

end Propose

end Verification.EffectSpecCheck



