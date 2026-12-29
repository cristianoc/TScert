module

public import Verification.Verifier.Programs.PolyCalls.GoalCheckers

@[expose] public section

namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 10: Untrusted proposers (`proposeClosureTable`, `proposeEntryLinks`, `proposeOwnSpec`, `proposePolyGoal`) -/

def invertMapping (m? : Option (List Nat)) (dstWidth : Nat) (src : Nat) : List Nat :=
  match m? with
  | none => if src < dstWidth then [src] else []
  | some _ => (List.range dstWidth).filter fun s' => slot m? s' == src

/-- Untrusted fixed-point proposer for `ClosureTable`. -/
def proposeClosureTable {ι : Type} (P : Program) (claims : List (PointClaim ι))
    (start : Nat) : ClosureTable := Id.run do
  let n := P.length
  let nodes := P.toArray
  let cls := claims.toArray
  let widthAt (l : Nat) : Nat := ((cls[l]?).map (·.context.length)).getD 0
  let mut reached : Array Bool := Array.replicate n false
  let mut dirty : Array Bool := Array.replicate n false
  let mut tbl : Array (List (Nat × ClosureOrigin)) := Array.replicate n []
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
  let exitsArr : Array (List (Target × Bool)) := nodes.map LocalConfinement.normalExits
  let mapOut (expr : Tm) (pre : List (Nat × ClosureOrigin)) (t : Target) (pushed : Bool)
      (dstW : Nat) : List (Nat × ClosureOrigin) := Id.run do
    let mapCaps (caps : List Nat) : Option (List Nat) :=
      caps.mapM fun c =>
        let targetSrc := if pushed then c + 1 else c
        (invertMapping t.mapping dstW targetSrc).head?
    let mut out : List (Nat × ClosureOrigin) := []
    if pushed then
      match expr with
      | .makeAt (.graph ar E K st caps k rest comp) _ _ =>
        if let some cs := caps.mapM (fun c => match c with | .var i => some i | _ => none) then
          if let some cs' := mapCaps cs then
            let orig' : ClosureOrigin := ⟨ar, E, K, st, cs', k, rest, comp⟩
            for s' in invertMapping t.mapping dstW 0 do
              out := (s', orig') :: out
      | _ => pure ()
    for (s, orig) in pre do
      let targetSrc := if pushed then s + 1 else s
      if let some cs' := mapCaps orig.capSlots then
        let orig' : ClosureOrigin := { orig with capSlots := cs' }
        for s' in invertMapping t.mapping dstW targetSrc do
          if !out.contains (s', orig') then
            out := (s', orig') :: out
    return out.reverse
  let maxIters := n * 4 + 8
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if reached.getD l false && dirty.getD l false then
        dirty := dirty.set! l false
        let some node := nodes[l]? | continue
        let pre := tbl.getD l []
        for (t, pushed) in exitsArr.getD l [] do
          if t.label < n then
            let cand := mapOut node.expression pre t pushed (widthAt t.label)
            if !reached.getD t.label false then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label cand
              dirty := dirty.set! t.label true
              changed := true
            else
              let old := tbl.getD t.label []
              let inter := old.filter cand.contains
              if inter.length != old.length then
                tbl := tbl.set! t.label inter
                dirty := dirty.set! t.label true
                changed := true
        if let some h := node.handler then
          if h.label < n then
            if !reached.getD h.label false then
              reached := reached.set! h.label true
              tbl := tbl.set! h.label []
              dirty := dirty.set! h.label true
              changed := true
            else if !(tbl.getD h.label []).isEmpty then
              tbl := tbl.set! h.label []
              dirty := dirty.set! h.label true
              changed := true
    if !changed then break
  return ⟨tbl⟩

/-- Untrusted fixed-point proposer for `EntryLinkTable`. -/
def proposeEntryLinks {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩) : EntryLinkTable := Id.run do
  let n := P.length
  let nodes := P.toArray
  let cls := claims.toArray
  let widthAt (l : Nat) : Nat := ((cls[l]?).map (·.context.length)).getD 0
  let sw := if start < n then widthAt start else 0
  let exitsArr : Array (List (Target × Bool)) := nodes.map LocalConfinement.normalExits
  let retAliasArr : Array (Option Nat) := (List.range n).toArray.map fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => LocalConfinement.callLikelyRetAliasSlot G c node
    | _, _ => none
  let ownedArr : Array (List Nat) := (List.range n).toArray.map fun l =>
    let nc := conf.at l
    nc.owned.filter nc.holders.contains
  let allEntry : List Nat := List.range sw
  let mut reached : Array Bool := Array.replicate n false
  let mut dirty : Array Bool := Array.replicate n false
  let mut tbl : Array EntryLinkNode := Array.replicate n {}
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
    let idPairs := allEntry.map fun i => (i, i)
    tbl := tbl.set! start {
      links := idPairs
      modOwned := ce.modOwned
      maybeOwned := idPairs
    }
  let bucketPairs (sz : Nat) (ps : List (Nat × Nat)) : Array (List Nat) := Id.run do
    let mut b : Array (List Nat) := Array.replicate sz []
    for (s, e) in ps do
      if s < sz then
        b := b.modify s (e :: ·)
    return b
  let mapOut (srcW : Nat) (expr : Tm) (retAlias : Option Nat) (preOwned : List Nat) (pre : EntryLinkNode)
      (t : Target) (pushed : Bool) (dstW : Nat) : EntryLinkNode := Id.run do
    let linksBySrc := bucketPairs srcW pre.links
    let maybeBySrc := bucketPairs srcW pre.maybeOwned
    let mut modFlags : Array Bool := Array.replicate srcW false
    for s in pre.modOwned do
      if s < srcW then modFlags := modFlags.set! s true
    let mut ownedFlags : Array Bool := Array.replicate srcW false
    for s in preOwned do
      if s < srcW then ownedFlags := ownedFlags.set! s true
    let mut links' : List (Nat × Nat) := []
    let mut mod' : List Nat := []
    let mut maybe' : List (Nat × Nat) := []
    let freshObj := Purity.inspectTerm expr && ProgramCertificates.checkScope srcW expr && LocalConfinement.isFreshObjectTerm expr
    for s' in List.range dstW do
      let src := slot t.mapping s'
      if pushed && src == 0 then
        if freshObj then
          for e in allEntry do
            maybe' := (s', e) :: maybe'
        let srcSlot? : Option Nat := match expr with
          | .var i => some i
          | _ => retAlias
        if let some i := srcSlot? then
          for e in linksBySrc.getD i [] do
            links' := (s', e) :: links'
          if modFlags.getD i false then mod' := s' :: mod'
          if !freshObj then
            if ownedFlags.getD i false then
              for e in allEntry do
                maybe' := (s', e) :: maybe'
            else
              for e in maybeBySrc.getD i [] do
                maybe' := (s', e) :: maybe'
      else
        let oldSlot := if pushed then src - 1 else src
        for e in linksBySrc.getD oldSlot [] do
          links' := (s', e) :: links'
        if modFlags.getD oldSlot false then mod' := s' :: mod'
        if ownedFlags.getD oldSlot false then
          for e in allEntry do
            maybe' := (s', e) :: maybe'
        else
          for e in maybeBySrc.getD oldSlot [] do
            maybe' := (s', e) :: maybe'
    return ⟨links'.reverse, mod'.reverse, maybe'.reverse⟩
  let interPairs (dstW : Nat) (old cand : List (Nat × Nat)) : List (Nat × Nat) :=
    if old.isEmpty || cand.isEmpty then []
    else if old.length ≤ 8 && cand.length ≤ 8 then
      old.filter cand.contains
    else
      let cb := bucketPairs dstW cand
      old.filter fun (s, e) => (cb.getD s []).contains e
  let maxIters := n * 4 + 8
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if reached.getD l false && dirty.getD l false then
        dirty := dirty.set! l false
        let some node := nodes[l]? | continue
        let pre := tbl.getD l {}
        let preOwned := ownedArr.getD l []
        let retAlias := retAliasArr.getD l none
        for (t, pushed) in exitsArr.getD l [] do
          if t.label < n then
            let dstW := widthAt t.label
            let cand := mapOut (widthAt l) node.expression retAlias preOwned pre t pushed dstW
            if !reached.getD t.label false then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label cand
              dirty := dirty.set! t.label true
              changed := true
            else
              let old := tbl.getD t.label {}
              let interL := interPairs dstW old.links cand.links
              let interM := old.modOwned.filter cand.modOwned.contains
              let interMO := interPairs dstW old.maybeOwned cand.maybeOwned
              if interL.length != old.links.length || interM.length != old.modOwned.length ||
                  interMO.length != old.maybeOwned.length then
                tbl := tbl.set! t.label ⟨interL, interM, interMO⟩
                dirty := dirty.set! t.label true
                changed := true
        if let some h := node.handler then
          if h.label < n then
            if !reached.getD h.label false then
              reached := reached.set! h.label true
              tbl := tbl.set! h.label {}
              dirty := dirty.set! h.label true
              changed := true
            else
              let old := tbl.getD h.label {}
              if !old.links.isEmpty || !old.modOwned.isEmpty || !old.maybeOwned.isEmpty then
                tbl := tbl.set! h.label {}
                dirty := dirty.set! h.label true
                changed := true
    if !changed then break
  return ⟨tbl⟩

/-- Extract the polymorphic arrow signature (if unique/present) at an `.invoke (.var f) _ args` node. -/
def polyCallSignatureAt {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (c : PointClaim ι) (expr : Tm) : Option (CallEffects.Arrow (Ty ι) × CallEffects.PolyEffect) :=
  match expr with
  | .invoke (.var f) _ args =>
    match c.context[f]? with
    | some F =>
      (PositiveRules.expand G F).findSome? fun cl =>
        let pick := fun (L : List (CallEffects.Arrow (Ty ι))) =>
          L.findSome? fun a =>
            match a.effect.poly with
            | some pe => if args.length ≤ a.arguments.length then some (a, pe) else none
            | none => none
        match cl with
        | .arrs L _ => pick L
        | .callable _ _ L _ _ => pick L
        | _ => none
    | none => none
  | _ => none

/-- Non-semantic diagnostic explaining why `checkGoalNode` refused at node `l`. -/
def diagnoseGoalNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : String :=
  let retAliasAt : Option Nat :=
    if LocalConfinement.freeSlotsNotIn c.context.length 0 (g.scopedSlots.at l) node.expression then
      LocalConfinement.callRetAliasSlot G images codes sums c node stepK deriv
    else none
  if !checkClosureNode g.closures l node then s!"poly effect at node {l}: closure table"
  else if !(match g.selfPoly with | none => true | some sp => checkEntryLinksNode sp.links c.context.length l node retAliasAt (conf.at l).owned) then
    s!"poly effect at node {l}: entry links"
  else if !(match g.selfPoly with | none => true | some sp => checkBeforeCbNode g sp l node) then
    s!"poly effect at node {l}: beforeCb"
  else
    let instAt := g.callInsts.find? (·.node == l)
    match instAt with
    | none =>
      let isPolyCall : Bool := match deriv with
        | some d => match ExpressionEffects.selectedEffect d with
          | some eff => eff.poly.isSome
          | none => false
        | none => false
      if isPolyCall then s!"poly effect at node {l}: missing callInst (polyCodes={polyCodes.length})"
      else
        match g.selfPoly with
        | none => s!"poly effect at node {l}: selfPoly step (no sp)"
        | some sp =>
          match sp.cbNodes.find? (·.node == l) with
          | some _ => s!"poly effect at node {l}: cbNode"
          | none =>
            let nc := conf.at l
            let width := c.context.length
            let noCbYet := sp.isBeforeCb l
            let mc := LocalConfinement.modCallSpec G images codes sums c node stepK deriv
            let mo := mapSelfOwn sp l
            match mc, mo with
            | none, _ => s!"poly effect at node {l}: selfPoly step (no modCallSpec)"
            | _, none => s!"poly effect at node {l}: selfPoly step (no mapSelfOwn)"
            | some callSpec, some ownAtNode =>
              let entryPub := isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
              let maybeOwn := isMaybeOwnedCovered sp l inputs.length conf.modHolders
              let emb := checkOwnEmbed width nc noCbYet callSpec ownAtNode entryPub maybeOwn ||
                checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn
              let oc := !sp.pe.ownConfined ||
                specOnlyPublicOrPriv nc callSpec entryPub ||
                ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                 (invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression ||
                  invokeNoPrivLeak G images codes sums c node stepK deriv (sp.links.at l).links sp inputs.length))
              let kb := sp.pe.bounds.all fun B_j =>
                specReadsNoHeap B_j ||
                match mapEffectSpec (selfNodeSlot sp l) B_j with
                | none => false
                | some B_jAt => specPreservesSame callSpec B_jAt (fun x => nc.publicSlots.contains x)
              s!"poly effect at node {l}: selfPoly step (emb={emb} oc={oc} kb={kb} noCb={noCbYet} ownConf={sp.pe.ownConfined} call={repr callSpec} own={repr ownAtNode})"
    | some ci =>
      if checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci then
        s!"poly effect at node {l}: selfPoly"
      else
        match deriv, node.expression with
        | some d, .invoke (.var fnSlot) _ argTms =>
          let nc := conf.at ci.node
          let width := c.context.length
          let derivOk :=
            (ProgramCertificates.claim d).term == node.expression &&
            (ProgramCertificates.claim d).type == c.type &&
            PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
            polyTree G images stepK codes sums d
          if !derivOk then s!"poly effect at node {l}: derivOk"
          else match ExpressionEffects.selectedEffect d, polyDerivParamTys d with
          | some eff, some paramTys =>
            match eff.poly with
            | none => s!"poly effect at node {l}: no callee poly"
            | some calleePe =>
              match mapCallEffectSpec G c.context node.expression calleePe.own with
              | none => s!"poly effect at node {l}: map own"
              | some ownAtCaller =>
                let noCbYet : Bool := match g.selfPoly with | none => true | some sp => sp.isBeforeCb ci.node
                let nonScopedLinks : HeapLinks.Links :=
                  stepK.links.filter fun lk =>
                    !(g.scopedSlots.at ci.node).contains lk.cell &&
                    !(g.scopedSlots.at ci.node).contains lk.value
                let badVar := ci.insts.zipIdx.findSome? fun (ik, k) =>
                  match checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik with
                  | some _ => none
                  | none =>
                    let detail := match ik with
                      | .empty => "empty"
                      | .closed spec cbSlot pIdx =>
                        match polyCodes[pIdx]? with
                        | none => "closed:no-pce"
                        | some pce =>
                          match pce.kind with
                          | .closed codeSpec =>
                            let e := pce.entry
                            match (g.closures.at ci.node).find? (fun (p : Nat × ClosureOrigin) => p.1 == cbSlot) with
                            | none => "closed:no-orig"
                            | some (_, orig) =>
                              let origOk := orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
                                orig.start == e.start && orig.kind == Invoke.call && orig.rest == false &&
                                orig.capSlots.length == e.captures.length &&
                                (orig.capSlots.zip e.captures).all fun (cs, capTy) => cs < width && c.context.getD cs [] == capTy
                              let cbsForK := calleePe.callbacks.filter (fun (cb : CallEffects.CallbackParamSpec) => cb.effectVar == k)
                              let cbsOk := cbsForK.all fun cb =>
                                argTms[cb.param]? == some (Tm.var cbSlot) &&
                                match extractCbArrowUnique G (paramTys.getD cb.param []) with
                                | some sig => cbRowMatches G e sig
                                | none => false
                              let B_at := (calleePe.bounds[k]?).bind (mapEffectSpec (callArgSlotOf node.expression))
                              let mapCap : Nat → Option Nat := fun s =>
                                if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
                              let mapOk := mapEffectSpec mapCap codeSpec == some spec
                              let withinOk := match B_at with | some B => checkWithinBound width nc spec B | none => false
                              s!"closed(orig={origOk},cbs={cbsOk},map={mapOk},within={withinOk},owned={nc.owned},ownedArr={nc.ownedArr},pub={nc.publicSlots},hold={nc.holders})"
                          | _ => "closed:wrong-kind"
                      | .forwardVar .. => "forwardVar"
                      | .joinInline outerVar extra cbSlot pIdx fr =>
                        match g.selfPoly with
                        | none => "joinInline:no-sp"
                        | some sp =>
                          match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp ci.node)),
                                (sp.cbEntrySlots.find? (fun (p : Nat × Nat) => p.1 == outerVar)).map (fun (p : Nat × Nat) => p.2),
                                polyCodes[pIdx]? with
                          | some B_outerAt, some outerEntrySlot, some pce =>
                            match pce.kind, (g.closures.at ci.node).find? (fun (p : Nat × ClosureOrigin) => p.1 == cbSlot) with
                            | .wrapper _ capCbIdx _ _, some (_, orig) =>
                              let e := pce.entry
                              let outerCbTy := inputs.getD outerEntrySlot []
                              let outerArrow := extractCbArrowUnique G outerCbTy
                              let outerCbSlot := orig.capSlots.getD capCbIdx 0
                              let origOk := orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
                                orig.start == e.start && orig.kind == Invoke.call && orig.rest == false &&
                                orig.capSlots.length == e.captures.length &&
                                (orig.capSlots.zip e.captures).all (fun (cs, capTy) => cs < width && c.context.getD cs [] == capTy) &&
                                (sp.links.at ci.node).links.contains (outerCbSlot, outerEntrySlot) &&
                                extractCbArrowUnique G (e.captures.getD capCbIdx []) == outerArrow
                              let B_at := (calleePe.bounds[k]?).bind (mapEffectSpec (callArgSlotOf node.expression))
                              let withinOk := match B_at with
                                | some B => checkWithinBound width nc extra (if fr.isEmpty then B else stripPrivKeep nc B)
                                | none => false
                              let ownOuter := mapSelfOwn sp ci.node
                              let ownEmb := match ownOuter with | some oo => checkOwnEmbed width nc noCbYet extra oo | none => false
                              let nlOk := !sp.pe.ownConfined || specOnlyPublicOrPriv nc extra || (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
                                ci_idx == capCbIdx || isInertTy G (c.context.getD cs []) ||
                                (sp.links.at ci.node).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp inputs.length op)
                              let cbsForK := calleePe.callbacks.filter (fun (cb : CallEffects.CallbackParamSpec) => cb.effectVar == k)
                              let cbsOk := cbsForK.all fun cb =>
                                argTms[cb.param]? == some (Tm.var cbSlot) &&
                                (match extractCbArrowUnique G (paramTys.getD cb.param []) with
                                 | some sig => cbRowMatches G e sig
                                 | none => false) &&
                                (match B_at with | some B => checkForwardBound G outerCbTy outerCbSlot width nc fr B_outerAt B nonScopedLinks | none => false)
                              s!"joinInline(orig={origOk},within={withinOk},ownEmb={ownEmb},nl={nlOk},cbs={cbsOk},fr={fr.length},own={repr sp.pe.own})"
                            | _, _ => "joinInline:no-wrapper-or-orig"
                          | _, _, _ => s!"joinInline:missing(pIdx={pIdx},pces={polyCodes.length})"
                    some s!"var {k} ({detail})"
                match badVar with
                | some s => s!"poly effect at node {l}: {s}"
                | none =>
                  let varSpecs := ci.insts.zipIdx.filterMap fun (ik, k) =>
                    checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  let notConf := !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc
                  let anyFresh : Bool := ci.insts.any fun
                    | .forwardVar _ _ fr | .joinInline _ _ _ _ fr => !fr.isEmpty
                    | _ => false
                  let freshAnchAll : Bool := !anyFresh ||
                    ci.insts.zipIdx.all fun (ik, k) =>
                      let cbsK := calleePe.callbacks.filter (·.effectVar == k)
                      cbsK.isEmpty ||
                      (cbsK.all (fun cb => isInertCbParam G (paramTys.getD cb.param [])) &&
                       match ik with
                       | .empty => true
                       | .closed _ cbSlot _ | .joinInline _ _ cbSlot _ _ => cbSlot < width && !nc.holders.contains cbSlot
                       | .forwardVar _ cbLinkParam _ => cbLinkParam < width && !nc.holders.contains cbLinkParam)
                  let modGuardOk : Bool := ci.insts.zipIdx.all fun (ik, k) =>
                    let needsMod : Bool := match ik with
                      | .closed spec _ _ => spec.hasModState
                      | .joinInline _ extra _ _ _ => extra.hasModState
                      | _ => false
                    !needsMod || match calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression)) with
                      | some B_at => modStateBoundGuard totalSpec nc B_at nonScopedLinks
                      | none => false
                  let resEq := ci.resultSpec == totalSpec && ci.resultSpec.wf
                  let sameOk : Bool := match g.selfPoly with
                    | none => true
                    | some sp => sp.pe.bounds.all fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => nc.publicSlots.contains x)
                  s!"poly effect at node {l}: callInst post(notConf={notConf},fresh={freshAnchAll},mod={modGuardOk},resEq={resEq},same={sameOk})"
          | _, _ => s!"poly effect at node {l}: no sig"
        | _, _ => s!"poly effect at node {l}: non-invoke"

/-- Untrusted proposer for a polymorphic HOF's own effect `pe.own`, scanning
every non-callback node of `(P, claims)`. -/
def proposeOwnSpec {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat) (pe : CallEffects.PolyEffect)
    (receiverless : Bool) (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩)
    (extraSpecs : List (Nat × List CallEffects.EffectSpec) := []) : CallEffects.EffectSpec := Id.run do
  let links := proposeEntryLinks G P claims start ce conf
  let cbEntrySlots : List Nat := pe.callbacks.map fun c =>
    if receiverless then c.param else c.param + 1
  let mut entries : List (EffectRegion × Change) := []
  let addEntry (e : EffectRegion × Change) (acc : List (EffectRegion × Change)) :
      List (EffectRegion × Change) :=
    if acc.any (·.1 == e.1) then
      acc.map fun (R, c) => if R == e.1 then (R, c.max e.2) else (R, c)
    else acc ++ [e]
  let entryPosOf (ln : EntryLinkNode) (s : Nat) : Option Nat :=
    match (ln.links.find? (·.1 == s)).map (·.2) with
    | some e => some e
    | none =>
      let ms := ln.maybeOwned.filter (·.1 == s)
      if ms.length == 1 then ms.head?.map (·.2) else none
  let cls := claims.toArray
  for (node, l) in P.zipIdx do
    let some c := cls[l]? | continue
    let nc := conf.at l
    let width := c.context.length
    let ln := links.at l
    -- Skip bounded-callback call nodes
    let isCbNode : Bool := match node.expression with
      | .invoke (.var fnSlot) _ _ =>
        cbEntrySlots.any fun es => ln.links.contains (fnSlot, es)
      | _ => false
    if isCbNode then continue
    if Purity.inspectTerm node.expression && checkScope width node.expression then continue
    if LocalConfinement.isConfArrElemWrite width nc node.expression then continue
    -- Polymorphic nested call: add non-priv entries of callee's `own` and explicit closed/join effect args
    if let some (_, calleePe) := polyCallSignatureAt G c node.expression then
      let addSpecEntries (sp : CallEffects.EffectSpec) (acc : List (EffectRegion × Change)) :
          List (EffectRegion × Change) := Id.run do
        let mut out := acc
        for (R, ch) in sp.entries do
          if ch == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then continue
          match R with
          | .modState => out := addEntry (.modState, .any) out
          | .base (.field s fk) | .base (.path s [] fk) =>
            if let some origPos := entryPosOf ln s then
              let rowPos := if receiverless then origPos + 1 else origPos
              out := addEntry (.base (.field rowPos fk), ch) out
          | _ => pure ()
        return out
      if let some ownAt := mapCallEffectSpec G c.context node.expression calleePe.own then
        entries := addSpecEntries ownAt entries
      if let some (_, specsForL) := extraSpecs.find? (·.1 == l) then
        for sp in specsForL do
          entries := addSpecEntries sp entries
      continue
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if f != arraySpineKey && nc.owned.contains x then continue
      if let some origPos := entryPosOf ln x then
        let rowPos := if receiverless then origPos + 1 else origPos
        let ch : Change :=
          if fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []) then .scalar else .any
        entries := addEntry (.base (.field rowPos f), ch) entries
      else if ln.modOwned.contains x then
        entries := addEntry (.modState, .any) entries
    | _ =>
      if LocalConfinement.callLikelyConfined G c node nc then continue
      let callSp? := (LocalConfinement.callEffectsOfNode G c node).findSome? fun eff =>
        match PromiseCalls.callerSpec eff node.expression with
        | some sp => some sp
        | none =>
          if eff.poly.isNone then
            let fr := PromiseCalls.callerFrame eff node.expression
            if fr.any (fun (r, ch) => ch != .keep && match r with | .field .. | .path _ [] _ => true | _ => false) then
              some (CallEffects.EffectSpec.ofFootprint fr)
            else none
          else none
      if let some sp := callSp? then
        for (R, ch) in sp.entries do
          if ch == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then continue
          match R with
          | .modState => entries := addEntry (.modState, .any) entries
          | .base (.field s fk) | .base (.path s [] fk) =>
            if let some origPos := entryPosOf ln s then
              let rowPos := if receiverless then origPos + 1 else origPos
              entries := addEntry (.base (.field rowPos fk), .any) entries
          | _ => pure ()
  return { entries := entries, dflt := .keep }

/-- Untrusted proposer deciding `pe.ownConfined`: `true` when every own step,
nested polymorphic call, and inline `Join` wrapper closure in `P` satisfies the
`ownConfined = true` no-leak checks; `false` otherwise. -/
def proposeOwnConfined {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat) (pe : CallEffects.PolyEffect)
    (receiverless : Bool) (nParams : Nat) (nEntry : Nat)
    (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], [], [], [], [], false, none⟩)
    (extraSpecs : List (Nat × List CallEffects.EffectSpec) := []) : Bool := Id.run do
  if !pe.own.hasModState && pe.own.dflt == .keep then
    return true
  let links := proposeEntryLinks G P claims start ce conf
  let closures := proposeClosureTable P claims start
  let cbEntrySlots : List (Nat × Nat) := pe.callbacks.map fun c =>
    (c.effectVar, if receiverless then c.param else c.param + 1)
  let sp0 : SelfPoly := {
    pe := pe
    cbEntrySlots := cbEntrySlots
    receiverless := receiverless
    links := links
    confined := ce
    nParams := nParams
  }
  let cls := claims.toArray
  for (node, l) in P.zipIdx do
    let some c := cls[l]? | continue
    let nc := conf.at l
    let width := c.context.length
    let ln := links.at l
    if let .invoke (.var fnSlot) _ _ := node.expression then
      if cbEntrySlots.any (fun (_, es) => ln.links.contains (fnSlot, es)) then continue
    if Purity.inspectTerm node.expression && checkScope width node.expression then continue
    if LocalConfinement.isConfArrElemWrite width nc node.expression then continue
    if let some (_, calleePe) := polyCallSignatureAt G c node.expression then
      if let .invoke (.var fnSlot) _ argTms := node.expression then
        if let some ownAt := mapCallEffectSpec G c.context node.expression calleePe.own then
          let fnOwnOk := specOnlyPublicOrPriv nc ownAt ||
            (calleePe.ownConfined && ln.links.any fun (s, op) => s == fnSlot && isOwnCaptureSlot sp0 nEntry op)
          if !fnOwnOk then return false
        -- Check any inline wrapper closure passed to a callback with non-public/priv extra
        if let some (_, specsForL) := extraSpecs.find? (·.1 == l) then
          if specsForL.any (fun sp => !specOnlyPublicOrPriv nc sp) then
            for cb in calleePe.callbacks do
              if let some (.var cbSlot) := argTms[cb.param]? then
                if let some (_, orig) := (closures.at l).find? (·.1 == cbSlot) then
                  let capsOk := orig.capSlots.all fun cs =>
                    cbEntrySlots.any (fun (_, es) => ln.links.contains (cs, es)) ||
                    isInertTy G (c.context.getD cs []) ||
                    ln.links.any fun (s, op) => s == cs && isOwnCaptureSlot sp0 nEntry op
                  if !capsOk then return false
      continue
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if f != arraySpineKey && nc.owned.contains x then continue
      if ln.links.any (·.1 == x) then
        if !isInertTy G (c.context.getD y []) && !nc.publicSlots.contains x then return false
      else if ln.modOwned.contains x then
        if !isInertTy G (c.context.getD y []) then return false
    | _ =>
      if LocalConfinement.callLikelyConfined G c node nc then continue
      if let some sp := LocalConfinement.callLikelyModSpec G c node then
        let entryPub := isEntryPublicSlot conf.modHolders nEntry ln.links
        if !specOnlyPublicOrPriv nc sp entryPub &&
           !invokeNoLeak G c.context ln.links sp0 nEntry node.expression &&
           !invokeLikelyNoPrivLeak G c node ln.links sp0 nEntry then
          return false
  return true

/-- Untrusted proposer for a `PolyCalls.Goal` and its matching `LocalConfinement.Table`.
Returns `(goal, confTable)`. -/
def proposePolyGoal {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat)
    (selfPe? : Option CallEffects.PolyEffect)
    (receiverless : Bool)
    (ce : EffectSpecCheck.ConfinedEntry := {})
    (publicEntry : Option (List Nat) := none)
    (polyCodes : List (PolyCodeEntry ι) := [])
    (explicitCbEntrySlots? : Option (List (Nat × Nat)) := none)
    (nParams : Nat := 0) :
    Goal × LocalConfinement.Table := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let exitsArr : Array (List (Target × Bool)) := nodes.map LocalConfinement.normalExits
  let closures := proposeClosureTable P claims start
  -- Pass 1: initial confinement table (to inspect owned/ownedArr/holders at each call)
  let conf0 := LocalConfinement.propose G P claims start publicEntry (forcePublic := true) (enableDirectPublic := true)
  let buildGoal (conf : LocalConfinement.Table) : Goal := Id.run do
    let links := proposeEntryLinks G P claims start ce conf
    let selfPoly? : Option SelfPoly := selfPe?.map fun pe => Id.run do
      let cbEntrySlots : List (Nat × Nat) := match explicitCbEntrySlots? with
        | some cs => cs
        | none => pe.callbacks.map fun c =>
            (c.effectVar, if receiverless then c.param else c.param + 1)
      let sp0 : SelfPoly := {
        pe := pe
        cbEntrySlots := cbEntrySlots
        receiverless := receiverless
        links := links
        confined := ce
        cbNodes := []
        nParams := nParams
      }
      let mut cbNodes : List CbCallNode := []
      for (node, l) in P.zipIdx do
        match node.expression with
        | .invoke (.var fnSlot) _ _ =>
          let ln := links.at l
          if let some (cbVar, _) := cbEntrySlots.find? (fun (_, es) => ln.links.contains (fnSlot, es)) then
            if let some B_entry := pe.bounds[cbVar]? then
              if let some bndAt := mapEffectSpec (selfNodeSlot sp0 l) B_entry then
                cbNodes := cbNodes ++ [{
                  node := l
                  cbVar := cbVar
                  cbSlot := fnSlot
                  boundAtNode := bndAt
                  pubSlots := (conf.at l).publicSlots
                }]
        | _ => pure ()
      return { sp0 with cbNodes := cbNodes }
    let mut callInsts : List CallInst := []
    for (node, l) in P.zipIdx do
      let some c := cls[l]? | continue
      let some (arrow, calleePe) := polyCallSignatureAt G c node.expression | continue
      let .invoke (.var _) _ argTms := node.expression | continue
      let some ownAtCaller := mapCallEffectSpec G c.context node.expression calleePe.own | continue
      let nc := conf.at l
      let freshArgSlots : List Nat := argTms.filterMap fun a =>
        match a with
        | .var s => if nc.owned.contains s || nc.ownedArr.contains s then some s else none
        | _ => none
      let mut insts : List CallInstKind := []
      let mut varSpecs : List CallEffects.EffectSpec := []
      let mut allOk := true
      for k in List.range calleePe.bounds.length do
        let cbsForK := calleePe.callbacks.filter (·.effectVar == k)
        let firstCb? := cbsForK.head?
        match firstCb? with
        | none =>
          insts := insts ++ [.empty]
          varSpecs := varSpecs ++ [⟨[], .keep⟩]
        | some cb =>
          let argTm? := argTms[cb.param]?
          let isEmpty : Bool := match argTm? with
            | none | some .undef | some .nul => true
            | some (.var s) =>
              let T := c.context.getD s []
              (T.all fun i => G.plain i) && isUndefOrNulTy G T
            | _ => false
          if isEmpty then
            insts := insts ++ [.empty]
            varSpecs := varSpecs ++ [⟨[], .keep⟩]
          else
            match argTm? with
            | some (.var cbSlot) =>
              -- Check inline closure first (closed or Join wrapper)
              match (closures.at l).find? (·.1 == cbSlot) with
              | some (_, orig) =>
                let foundIdx? := polyCodes.zipIdx.findSome? fun (pce, idx) =>
                  let e := pce.entry
                  if e.spine.isNone && orig.arity == e.arity && orig.exprs == e.exprs &&
                     orig.conts == e.conts && orig.start == e.start && orig.kind == .call && !orig.rest &&
                     orig.capSlots.length == e.captures.length then
                    some (pce, idx)
                  else none
                match foundIdx? with
                | some (pce, idx) =>
                  let e := pce.entry
                  let mapCap (s : Nat) : Option Nat :=
                    if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
                  match pce.kind with
                  | .closed codeSpec =>
                    match mapEffectSpec mapCap codeSpec with
                    | some spec =>
                      insts := insts ++ [.closed spec cbSlot idx]
                      varSpecs := varSpecs ++ [spec]
                    | none => allOk := false
                  | .wrapper codeExtra capCbIdx _ _ =>
                    match selfPoly?, orig.capSlots[capCbIdx]?, mapEffectSpec mapCap codeExtra with
                    | some sp, some outerCbSlot, some extra =>
                      let ln := sp.links.at l
                      match sp.cbEntrySlots.find? (fun (_, es) => ln.links.contains (outerCbSlot, es)) with
                      | some (outerVar, _) =>
                        match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp l)) with
                        | some bOutAt =>
                          let bAtK := calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression))
                          let needFresh := match bAtK with
                            | some B => freshArgSlots.filter fun s =>
                                B.entries.any fun (R, ch) => ch == .keep && effectRegionRoot R == some s
                            | none => []
                          let fSlots := if isInertCbParam G (arrow.arguments.getD cb.param []) &&
                              !nc.holders.contains outerCbSlot then needFresh else []
                          insts := insts ++ [.joinInline outerVar extra cbSlot idx fSlots]
                          varSpecs := varSpecs ++ [combineSpecs extra bOutAt]
                        | none => allOk := false
                      | none => allOk := false
                    | _, _, _ => allOk := false
                | none => allOk := false
              | none =>
                -- Direct forwarding of enclosing HOF's callback parameter
                match selfPoly? with
                | some sp =>
                  let ln := sp.links.at l
                  match sp.cbEntrySlots.find? (fun (_, es) => ln.links.contains (cbSlot, es)) with
                  | some (outerVar, _) =>
                    match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp l)) with
                    | some bOutAt =>
                      let bAtK := calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression))
                      let needFresh := match bAtK with
                        | some B => freshArgSlots.filter fun s =>
                            B.entries.any fun (R, ch) => ch == .keep && effectRegionRoot R == some s
                        | none => []
                      let fSlots := if isInertCbParam G (arrow.arguments.getD cb.param []) &&
                          !nc.holders.contains cbSlot then needFresh else []
                      insts := insts ++ [.forwardVar outerVar cbSlot fSlots]
                      varSpecs := varSpecs ++ [bOutAt]
                    | none => allOk := false
                  | none => allOk := false
                | none => allOk := false
            | _ => allOk := false
      if allOk then
        let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
        callInsts := callInsts ++ [{
          node := l
          insts := insts
          resultSpec := totalSpec
          pubSlots := nc.publicSlots
          width := c.context.length
        }]
    let selfPolyFinal? := selfPoly?.map fun sp => Id.run do
      -- Fixed-point computation of `beforeCb`: start = true, join = &&, handler = false,
      -- cleared after any cbNode or forwarding/joinInline callInst.
      let n := nodes.size
      let mut mayRunArr : Array Bool := Array.replicate n false
      for cb in sp.cbNodes do
        if cb.node < n then mayRunArr := mayRunArr.set! cb.node true
      for ci in callInsts do
        if ci.node < n && ci.insts.any (fun | .forwardVar .. | .joinInline .. => true | .empty | .closed .. => false) then
          mayRunArr := mayRunArr.set! ci.node true
      let mut arr : Array Bool := Array.replicate n true
      let mut changed := true
      for _ in [0 : n + 2] do
        if !changed then break
        changed := false
        for l in [0 : n] do
          if let some node := nodes[l]? then
            let outVal := arr.getD l false && !mayRunArr.getD l false
            if !outVal then
              for (t, _) in exitsArr.getD l [] do
                if t.label < arr.size && arr.getD t.label false then
                  arr := arr.set! t.label false
                  changed := true
            if let some h := node.handler then
              if h.label < arr.size && arr.getD h.label false then
                arr := arr.set! h.label false
                changed := true
      return { sp with beforeCb := arr }
    return { selfPoly := selfPolyFinal?, callInsts := callInsts, closures := closures }
  let g0 := buildGoal conf0
  if g0.callInsts.isEmpty then
    return (g0, conf0)
  -- Pass 2: re-run confinement with `g0.extraCallSpecAt` so `publicSlots` (and `owned`/`ownedArr`
  -- when `selfPoly = none`) survive poly calls whose `resultSpec` touches only local/confined storage.
  let conf1 := LocalConfinement.propose G P claims start publicEntry
    (extraCallSpec := g0.extraCallSpecAt) (forcePublic := true) (extraConf := g0.selfPoly.isNone) (enableDirectPublic := true)
  let g1 := buildGoal conf1
  return (g1, conf1)


end Verification.PolyCalls
