module

public meta import Lean.Elab.Term
public meta import Lean.DocString
public import Lean.Data.Json
public meta import Verification.Programs.ProgramTyping
public meta import Verification.Programs.ProgramCertificates
public meta import Verification.Types.PositiveRules
public meta import Verification.Types.PositiveCertificates
public meta import Verification.Programs.HeapExpressionRules.Defs

@[expose] public section

/-! # Compile-time inductive rule extractor and structural formatter

`meta`-only companion module of `Verification.Source.RuleExport` (imported via
`meta import`, so none of its `MetaM` formatting code or `Lean.Elab`
dependencies are linked into the `verifier` executable).

`inductiveCatalogFields%` walks every rule-bearing inductive in the Lean kernel
environment (`HasTyWith`, `Rule`, `CallArrow`, `ArrowCert`, `StepEvidence`),
formats each constructor's premises and conclusion structurally over `Lean.Expr`,
validates the non-1:1 `Rule ↔ HasTyWith` certificate-link table at compile time,
and emits one pre-serialized JSON string literal. -/
namespace Verification.RuleExportMeta
open Lean

open Elab Term Meta in
private meta def ppExprOneLine (e : Expr) : MetaM String :=
  withOptions (fun o =>
    ((o.set `pp.unicode.fun true).set `pp.explicit false).set `pp.proofs false) do
    let fmt ← ppExpr e
    let s := fmt.pretty 10000
    let parts := s.splitOn "\n" |>.map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
    return " ".intercalate parts

private meta def cleanDocBlock (raw : String) : String :=
  let s := raw.trimAscii.toString
  let s := if s.startsWith "/--" then (s.drop 3).toString else s
  let s := if s.endsWith "-/" then (s.dropEnd 2).toString else s
  let lines := s.splitOn "\n" |>.map (fun l => l.trimAscii.toString)
  let rec collapse : List String → List String → List String
    | [], acc => acc.reverse
    | "" :: rest, acc =>
      match acc with
      | [] => collapse rest []
      | "" :: _ => collapse rest acc
      | _ => collapse rest ("" :: acc)
    | l :: rest, acc => collapse rest (l :: acc)
  let cleaned := collapse lines []
  let rec joinParas : List String → List String → List String → List String
    | [], [], acc => acc.reverse
    | [], cur, acc => (" ".intercalate cur.reverse :: acc).reverse
    | "" :: rest, [], acc => joinParas rest [] acc
    | "" :: rest, cur, acc => joinParas rest [] (" ".intercalate cur.reverse :: acc)
    | l :: rest, cur, acc => joinParas rest (l :: cur) acc
  "\n\n".intercalate (joinParas cleaned [] [])

private meta def extractCtorIdent (trimmed : String) : Option String :=
  if !trimmed.startsWith "|" then none
  else
    let rest := (trimmed.drop 1).trimAsciiStart.toString
    let chars := rest.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '\''
    if chars.isEmpty then none else some (String.ofList chars)

/-- Read `/-- ... -/` doc comments on constructors directly from the inductive's
source file when the environment's docMap does not retain them across module
boundaries. -/
private meta def readInductiveDocs (env : Environment) (indName : Name) : IO (Std.HashMap String String) := do
  let some modIdx := env.getModuleIdxFor? indName | return {}
  let modName := env.header.moduleNames[modIdx.toNat]!
  let relPath := "/".intercalate (modName.components.map (·.toString)) ++ ".lean"
  let path : System.FilePath := relPath
  if !(← path.pathExists) then return {}
  let contents ← IO.FS.readFile path
  let shortInd := indName.getString!
  let headerPrefix := s!"inductive {shortInd}"
  let lines := contents.splitOn "\n"
  let mut inDecl := false
  let mut seenWhere := false
  let mut inDoc := false
  let mut docBuf : List String := []
  let mut pendingDoc := ""
  let mut out : Std.HashMap String String := {}
  for line in lines do
    if !inDecl then
      if line.startsWith headerPrefix then
        let after := (line.drop headerPrefix.length).toString
        if after.isEmpty || after.startsWith " " || after.startsWith "{" || after.startsWith "(" || after.startsWith ":" then
          inDecl := true
          seenWhere := line.trimAscii.toString.endsWith "where"
    else if !seenWhere then
      if line.trimAscii.toString.endsWith "where" then
        seenWhere := true
    else
      let trimmed := line.trimAscii.toString
      if inDoc then
        docBuf := docBuf ++ [line]
        if trimmed.endsWith "-/" then
          inDoc := false
          pendingDoc := cleanDocBlock ("\n".intercalate docBuf)
          docBuf := []
      else if trimmed.isEmpty then
        continue
      else if !line.startsWith " " && !line.startsWith "\t" then
        break
      else if trimmed.startsWith "deriving" then
        break
      else if trimmed.startsWith "/--" then
        if trimmed.endsWith "-/" && trimmed.length >= 5 then
          pendingDoc := cleanDocBlock trimmed
        else
          inDoc := true
          docBuf := [line]
      else if let some ctor := extractCtorIdent trimmed then
        if !pendingDoc.isEmpty then
          out := out.insert ctor pendingDoc
          pendingDoc := ""
      else if trimmed.startsWith "--" then
        continue
      else
        pendingDoc := ""
  return out

/-- Context threaded through structural kernel-`Expr` formatting: the graph
variable `G`, the subtyping relation `R` (in `CallArrow`), and the label type
parameter `ι`. -/
private meta structure FmtCtx where
  graphVar? : Option FVarId := none
  relVar? : Option FVarId := none
  tyParam? : Option FVarId := none

private meta def wrapPrec (outer inner : Nat) (s : String) : String :=
  if inner < outer then s!"({s})" else s

open Meta in
private meta def isNormalGraphExpr (e : Expr) : MetaM Bool := do
  let ty ← whnf (← inferType e)
  return ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph

open Meta in
private meta def isImagesExpr (e : Expr) : MetaM Bool := do
  let ty ← whnf (← inferType e)
  return ty.getAppFn.constName? == some ``Verification.PositiveCertificates.InstanceImageCheck

open Meta in
private meta def isElemFnExpr (e : Expr) : MetaM Bool := do
  let ty ← whnf (← inferType e)
  match ty with
  | .forallE _ dom body _ =>
    if body.hasLooseBVars then return false
    return dom.getAppFn.constName? == some ``List && body.getAppFn.constName? == some ``Option
  | _ => return false

open Meta in
/-- True when `e` denotes a type (a union of labels `Ty ι` / `List ι`), so
`a ++ b` formats as type union `a | b` rather than list append `++`. -/
private meta def isTyExpr (ctx : FmtCtx) (e : Expr) : MetaM Bool := do
  let ty ← inferType e
  if ty.getAppFn.constName? == some ``Verification.ProgramTyping.Ty then return true
  let tyW ← whnf ty
  if tyW.getAppFn.constName? == some ``List then
    if let some elemTy := tyW.getAppArgs[0]? then
      if let some fv := ctx.tyParam? then
        return elemTy == Expr.fvar fv
  return false

open Meta in
/-- Collect only the explicit arguments of `fn` applied to `args`. -/
private meta def explicitArgsOf (fn : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  let mut ty ← inferType fn
  let mut out : Array Expr := #[]
  for arg in args do
    ty ← whnf ty
    match ty with
    | .forallE _ _ body bi =>
      if bi.isExplicit then out := out.push arg
      ty := body.instantiate1 arg
    | _ =>
      out := out.push arg
  return out

open Meta in
/-- True when `fnName`'s namespace matches the head type of `arg0`, so
`Type.method arg0 rest...` renders in dot notation `arg0.method(rest...)`. -/
private meta def isMethodOf (fnName : Name) (arg0 : Expr) : MetaM Bool := do
  let pfx := fnName.getPrefix
  if pfx.isAnonymous then return false
  let ty ← whnf (← inferType arg0)
  return ty.getAppFn.constName? == some pfx

private meta partial def collectListElems (e : Expr) : Option (List Expr) :=
  let rec go (cur : Expr) (acc : List Expr) : Option (List Expr) :=
    let cur := cur.consumeMData
    match cur.getAppFn.constName? with
    | some ``List.nil => some acc.reverse
    | some ``List.cons =>
      let args := cur.getAppArgs
      if args.size == 3 then go args[2]! (args[1]! :: acc) else none
    | _ => none
  go e []

private meta def isEmptyListExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.constName? == some ``List.nil

open Meta in
/-- Structural kernel-`Expr` formatter for calculus propositions, terms,
clauses, and types. Replaces downstream regex/string rewriting with direct
inspection of resolved Lean kernel names, structure projections, and
`NormalGraph`/`R`-typed arguments. -/
private meta partial def fmtExpr (ctx : FmtCtx) (prec : Nat) (e : Expr) : MetaM String := do
  let e := e.consumeMData
  match e with
  | .fvar fv =>
    let decl ← fv.getDecl
    return decl.userName.eraseMacroScopes.toString
  | .lit (.natVal n) => return toString n
  | .lit (.strVal s) => return reprStr s
  | .proj typeName idx struct =>
    let env ← getEnv
    let s ← fmtExpr ctx 90 struct
    if typeName == ``Prod then
      return s!"{s}.{idx + 1}"
    let fields := getStructureFields env typeName
    if h : idx < fields.size then
      return s!"{s}.{fields[idx]}"
    return s!"{s}.{idx + 1}"
  | .lam .. =>
    lambdaTelescope e fun xs body => do
      let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
      let b ← fmtExpr ctx 0 body
      return wrapPrec prec 5 s!"fun {" ".intercalate names.toList} => {b}"
  | .forallE .. =>
    fmtForall ctx prec e
  | .const fnName _ =>
    fmtConstApp ctx prec e fnName #[]
  | .app .. =>
    e.withApp fun fn args => do
      let fnC := fn.consumeMData
      match fnC with
      | .const fnName _ => fmtConstApp ctx prec fnC fnName args
      | .fvar fv =>
        if some fv == ctx.relVar? && args.size == 2 then
          let a ← fmtExpr ctx 45 args[0]!
          let b ← fmtExpr ctx 45 args[1]!
          return wrapPrec prec 40 s!"{a} <: {b}"
        let fStr ← fmtExpr ctx 90 fn
        let exp ← explicitArgsOf fn args
        let aStrs ← exp.mapM (fmtExpr ctx 0)
        return s!"{fStr}({", ".intercalate aStrs.toList})"
      | _ => ppExprOneLine e
  | _ => ppExprOneLine e

where
  fmtForall (ctx : FmtCtx) (prec : Nat) (e : Expr) : MetaM String := do
    match e with
    | .forallE _ dom body _ =>
      if !body.hasLooseBVars then
        let d ← fmtExpr ctx 21 dom
        let b ← fmtExpr ctx 20 body
        return wrapPrec prec 20 s!"{d} → {b}"
      else
        forallTelescope e fun xs body => do
          let rec renderBinders (i : Nat) (plain : Array String) : MetaM String := do
            let flushPlain (rest : String) : String :=
              if plain.isEmpty then rest else s!"∀ {" ".intercalate plain.toList}, {rest}"
            if h : i < xs.size then
              let x := xs[i]
              let d ← x.fvarId!.getDecl
              if !d.binderInfo.isExplicit then
                return ← renderBinders (i + 1) plain
              let xName := d.userName.eraseMacroScopes.toString
              if h2 : i + 1 < xs.size then
                let xNext := xs[i + 1]
                let dNext ← xNext.fvarId!.getDecl
                let tNext := dNext.type.consumeMData
                if tNext.getAppFn.constName? == some ``Membership.mem then
                  let mExp ← explicitArgsOf tNext.getAppFn tNext.getAppArgs
                  if mExp.size == 2 && mExp[1]! == x then
                    let coll ← fmtExpr ctx 45 mExp[0]!
                    let rest ← renderBinders (i + 2) #[]
                    return flushPlain s!"∀ {xName} ∈ {coll}, {rest}"
              if ← isProp d.type then
                let hyp ← fmtExpr ctx 21 d.type
                let rest ← renderBinders (i + 1) #[]
                return flushPlain s!"{hyp} → {rest}"
              return ← renderBinders (i + 1) (plain.push xName)
            else
              let b ← fmtExpr ctx 10 body
              return flushPlain b
          let rendered ← renderBinders 0 #[]
          return wrapPrec prec 10 rendered
    | _ => ppExprOneLine e

  fmtCallCode (ctx : FmtCtx) (e : Expr) : MetaM String := do
    let e := e.consumeMData
    e.withApp fun fn args => do
      match fn.consumeMData.constName? with
      | some ``Verification.CallCode.absent => return "absent"
      | some ``Verification.CallCode.bound =>
        let exp ← explicitArgsOf fn args
        if exp.size == 3 then
          let t ← fmtExpr ctx 0 exp[0]!
          let r ← fmtExpr ctx 0 exp[1]!
          let ps ← fmtExpr ctx 0 exp[2]!
          return s!"bind({t}, {r}, {ps})"
        fmtExpr ctx 0 e
      | some ``Verification.CallCode.graph =>
        let exp ← explicitArgsOf fn args
        if exp.size >= 5 then
          let arity ← fmtExpr ctx 0 exp[0]!
          let start ← fmtExpr ctx 0 exp[3]!
          let caps ← fmtExpr ctx 0 exp[4]!
          return s!"graph({arity}, {start}, {caps})"
        fmtExpr ctx 0 e
      | _ => fmtExpr ctx 0 e

  fmtTm (ctx : FmtCtx) (prec : Nat) (fnName : Name) (exp : Array Expr) : MetaM (Option String) := do
    match fnName with
    | ``Verification.Tm.nul => return some "null"
    | ``Verification.Tm.undef => return some "undefined"
    | ``Verification.Tm.tru => return some "true"
    | ``Verification.Tm.fls => return some "false"
    | ``Verification.Tm.var =>
      if exp.size == 1 then return some s!"var({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.Tm.num =>
      if exp.size == 1 then return some s!"num({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.Tm.str =>
      if exp.size == 1 then return some s!"str({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.Tm.bigint =>
      if exp.size == 1 then return some s!"bigint({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.Tm.readAt =>
      if exp.size == 2 then
        return some (wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[1]!}.{← fmtExpr ctx 90 exp[0]!}")
      return none
    | ``Verification.Tm.writeAt =>
      if exp.size == 3 then
        return some (wrapPrec prec 40 s!"{← fmtExpr ctx 85 exp[1]!}.{← fmtExpr ctx 90 exp[0]!} := {← fmtExpr ctx 40 exp[2]!}")
      return none
    | ``Verification.Tm.elemAt =>
      if exp.size == 2 then
        return some (wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[0]!}[{← fmtExpr ctx 0 exp[1]!}]")
      return none
    | ``Verification.Tm.setElem =>
      if exp.size == 3 then
        return some (wrapPrec prec 40 s!"{← fmtExpr ctx 85 exp[0]!}[{← fmtExpr ctx 0 exp[1]!}] := {← fmtExpr ctx 40 exp[2]!}")
      return none
    | ``Verification.Tm.truncSpine =>
      if exp.size == 2 then
        return some s!"take({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"
      return none
    | ``Verification.Tm.indexAt =>
      if exp.size == 2 then
        return some (wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[0]!}[{← fmtExpr ctx 0 exp[1]!}]")
      return none
    | ``Verification.Tm.lenOf =>
      if exp.size == 1 then return some s!"len({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.Tm.arith =>
      if exp.size == 3 then
        return some s!"arith({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
      return none
    | ``Verification.Tm.test =>
      if exp.size == 2 then
        return some s!"test({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"
      return none
    | ``Verification.Tm.ite =>
      if exp.size == 3 then
        return some (wrapPrec prec 25 s!"if {← fmtExpr ctx 0 exp[0]!} then {← fmtExpr ctx 0 exp[1]!} else {← fmtExpr ctx 25 exp[2]!}")
      return none
    | ``Verification.Tm.letE =>
      if exp.size == 2 then
        return some (wrapPrec prec 25 s!"let {← fmtExpr ctx 0 exp[0]!} in {← fmtExpr ctx 25 exp[1]!}")
      return none
    | ``Verification.Tm.invoke =>
      if exp.size == 3 then
        return some (wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[0]!}.call({← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})")
      return none
    | ``Verification.Tm.construct =>
      if exp.size == 2 then
        return some (wrapPrec prec 75 s!"new {← fmtExpr ctx 85 exp[0]!}({← fmtExpr ctx 0 exp[1]!})")
      return none
    | ``Verification.Tm.throw =>
      if exp.size == 1 then
        return some (wrapPrec prec 75 s!"throw {← fmtExpr ctx 75 exp[0]!}")
      return none
    | ``Verification.Tm.arrLit =>
      if exp.size == 1 then return some s!"[{← fmtExpr ctx 0 exp[0]!}]"
      return none
    | ``Verification.Tm.spread =>
      if exp.size == 1 then return some s!"...{← fmtExpr ctx 85 exp[0]!}"
      return none
    | ``Verification.Tm.merge =>
      if exp.size == 3 then
        return some s!"merge({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
      return none
    | ``Verification.Tm.makeKey =>
      if exp.size == 2 then
        return some s!"makeKey({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"
      return none
    | ``Verification.Tm.makeFn =>
      if exp.size == 2 then
        return some s!"fn({← fmtCallCode ctx exp[0]!})"
      return none
    | ``Verification.Tm.makeAt =>
      if exp.size == 3 then
        let callE := exp[0]!.consumeMData
        if callE.getAppFn.constName? == some ``Verification.CallCode.absent then
          return some s!"obj({← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
        if isEmptyListExpr exp[1]! && isEmptyListExpr exp[2]! then
          return some (← fmtCallCode ctx callE)
        return some s!"alloc({← fmtCallCode ctx callE}, {← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
      return none
    | _ => return none

  fmtClause (ctx : FmtCtx) (fnName : Name) (exp : Array Expr) : MetaM (Option String) := do
    match fnName with
    | ``Verification.PositiveNormalization.Clause.nul => return some "null"
    | ``Verification.PositiveNormalization.Clause.undef => return some "undefined"
    | ``Verification.PositiveNormalization.Clause.bool => return some "boolean"
    | ``Verification.PositiveNormalization.Clause.num => return some "number"
    | ``Verification.PositiveNormalization.Clause.str => return some "string"
    | ``Verification.PositiveNormalization.Clause.bigint => return some "bigint"
    | ``Verification.PositiveNormalization.Clause.symbol => return some "symbol"
    | ``Verification.PositiveNormalization.Clause.top => return some "unknown"
    | ``Verification.PositiveNormalization.Clause.source => return some "source"
    | ``Verification.PositiveNormalization.Clause.boolLit
    | ``Verification.PositiveNormalization.Clause.numLit
    | ``Verification.PositiveNormalization.Clause.strLit
    | ``Verification.PositiveNormalization.Clause.bigintLit =>
      if exp.size == 1 then return some s!"{fnName.getString!}({← fmtExpr ctx 0 exp[0]!})"
      return none
    | ``Verification.PositiveNormalization.Clause.list =>
      if exp.size == 2 then
        if isEmptyListExpr exp[1]! then return some s!"list({← fmtExpr ctx 0 exp[0]!})"
        return some s!"list({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"
      return none
    | _ => return none

  fmtConstApp (ctx : FmtCtx) (prec : Nat) (fn : Expr) (fnName : Name) (args : Array Expr) : MetaM String := do
    let env ← getEnv

    -- Non-class structure projections (`!projInfo.fromClass`) format as `recv.field`.
    -- Typeclass methods (`fromClass == true`, e.g. `HAdd.hAdd`, `Membership.mem`,
    -- `HAppend.hAppend`, `OfNat.ofNat`, `LT.lt`, `GetElem?.getElem?`) fall through
    -- to their infix/notation handlers below.
    if let some projInfo := env.getProjectionFnInfo? fnName then
      if !projInfo.fromClass then
        if projInfo.numParams < args.size then
          let recv := args[projInfo.numParams]!
          let rStr ← fmtExpr ctx 85 recv
          if fnName == ``Prod.fst then return s!"{rStr}.1"
          if fnName == ``Prod.snd then return s!"{rStr}.2"
          let base := s!"{rStr}.{fnName.getString!}"
          let extra := args.extract (projInfo.numParams + 1) args.size
          if extra.isEmpty then return base
          let eStrs ← extra.mapM (fmtExpr ctx 0)
          return s!"{base}({", ".intercalate eStrs.toList})"
        return fnName.getString!

    let exp ← explicitArgsOf fn args

    let fmtGraphSub (g : Expr) : MetaM String := do
      let gC := g.consumeMData
      let gSub ←
        if gC.fvarId? == ctx.graphVar? then pure "G"
        else fmtExpr ctx 0 gC
      return if gSub.length == 1 then s!"_{gSub}" else "_{" ++ gSub ++ "}"

    -- 1. Core calculus judgments
    if fnName == ``Verification.ProgramTyping.HasTyWith && exp.size == 6 then
      let subFmt ← fmtGraphSub exp[0]!
      let γ ← fmtExpr ctx 0 exp[3]!
      let t ← fmtExpr ctx 0 exp[4]!
      let a ← fmtExpr ctx 0 exp[5]!
      return wrapPrec prec 30 s!"{γ} ⊢{subFmt} {t} : {a}"

    if fnName == ``Verification.PositiveRules.CallArrow && exp.size == 6 then
      let l ← fmtExpr ctx 0 exp[3]!
      let s ← fmtExpr ctx 0 exp[4]!
      let q ← fmtExpr ctx 0 exp[5]!
      return wrapPrec prec 30 s!"{l}; {s} ⊢_R {q}"

    if fnName == ``Verification.ProgramTyping.Represents && exp.size == 3 then
      let subFmt ← fmtGraphSub exp[0]!
      let a ← fmtExpr ctx 45 exp[1]!
      let c ← fmtExpr ctx 45 exp[2]!
      return wrapPrec prec 40 s!"{a} ≡{subFmt} {c}"

    -- 2. Standard logic & equality connectives
    if fnName == ``Eq && exp.size == 2 then
      let lhs := exp[0]!.consumeMData
      let rhs := exp[1]!.consumeMData
      if rhs.getAppFn.constName? == some ``Bool.true then
        match lhs.getAppFn.constName? with
        | some ``Verification.ProgramTyping.BodySubtyping.check =>
          let lExp ← explicitArgsOf lhs.getAppFn lhs.getAppArgs
          if lExp.size >= 3 then
            let bsTy ← whnf (← inferType lExp[0]!)
            let bsArgs := bsTy.getAppArgs
            let subFmt ←
              if bsTy.getAppFn.constName? == some ``Verification.ProgramTyping.BodySubtyping && bsArgs.size >= 2 then
                fmtGraphSub bsArgs[bsArgs.size - 1]!
              else
                pure "_G"
            return wrapPrec prec 40 s!"{← fmtExpr ctx 45 lExp[1]!} <:{subFmt} {← fmtExpr ctx 45 lExp[2]!}"
        | some ``Verification.PositiveCertificates.checkUsing =>
          let lExp ← explicitArgsOf lhs.getAppFn lhs.getAppArgs
          if lExp.size >= 4 then
            let subFmt ← fmtGraphSub lExp[0]!
            return wrapPrec prec 40 s!"{← fmtExpr ctx 45 lExp[2]!} <:{subFmt} {← fmtExpr ctx 45 lExp[3]!}"
        | _ => pure ()
      if lhs.getAppFn.constName? == some ``GetElem?.getElem? &&
         rhs.getAppFn.constName? == some ``Option.some then
        let lExp ← explicitArgsOf lhs.getAppFn lhs.getAppArgs
        let rExp ← explicitArgsOf rhs.getAppFn rhs.getAppArgs
        if lExp.size == 2 && rExp.size == 1 then
          return wrapPrec prec 40 s!"{← fmtExpr ctx 85 lExp[0]!}[{← fmtExpr ctx 0 lExp[1]!}] = {← fmtExpr ctx 45 rExp[0]!}"
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 lhs} = {← fmtExpr ctx 45 rhs}"

    if fnName == ``Ne && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≠ {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``Not && exp.size == 1 then
      let inner := exp[0]!.consumeMData
      if inner.getAppFn.constName? == some ``Membership.mem then
        let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
        if mExp.size == 2 then
          return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[1]!} ∉ {← fmtExpr ctx 45 mExp[0]!}"
      return wrapPrec prec 75 s!"¬{← fmtExpr ctx 75 inner}"

    if fnName == ``And && exp.size == 2 then
      return wrapPrec prec 35 s!"{← fmtExpr ctx 36 exp[0]!} ∧ {← fmtExpr ctx 35 exp[1]!}"

    if fnName == ``Or && exp.size == 2 then
      return wrapPrec prec 30 s!"{← fmtExpr ctx 31 exp[0]!} ∨ {← fmtExpr ctx 30 exp[1]!}"

    if fnName == ``LE.le && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≤ {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``LT.lt && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} < {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``Membership.mem && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[1]!} ∈ {← fmtExpr ctx 45 exp[0]!}"

    if fnName == ``Exists && exp.size == 1 then
      let lam := exp[0]!.consumeMData
      if lam.isLambda then
        return ← lambdaTelescope lam fun xs body => do
          if h : 0 < xs.size then
            let x := xs[0]
            let xName := (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
            let b := body.consumeMData
            if b.getAppFn.constName? == some ``And then
              let aExp ← explicitArgsOf b.getAppFn b.getAppArgs
              if aExp.size == 2 then
                let lhs := aExp[0]!.consumeMData
                if lhs.getAppFn.constName? == some ``Membership.mem then
                  let mExp ← explicitArgsOf lhs.getAppFn lhs.getAppArgs
                  if mExp.size == 2 && mExp[1]! == x then
                    let coll ← fmtExpr ctx 45 mExp[0]!
                    let rest ← fmtExpr ctx 10 aExp[1]!
                    return wrapPrec prec 10 s!"∃ {xName} ∈ {coll}, {rest}"
            let bStr ← fmtExpr ctx 10 body
            return wrapPrec prec 10 s!"∃ {xName}, {bStr}"
          ppExprOneLine (mkAppN fn args)

    -- 3. Numeric literals & arithmetic
    if fnName == ``OfNat.ofNat && exp.size >= 1 then
      return ← fmtExpr ctx prec exp[0]!

    if fnName == ``HAdd.hAdd && exp.size == 2 then
      return wrapPrec prec 65 s!"{← fmtExpr ctx 65 exp[0]!} + {← fmtExpr ctx 66 exp[1]!}"

    if fnName == ``HSub.hSub && exp.size == 2 then
      return wrapPrec prec 65 s!"{← fmtExpr ctx 65 exp[0]!} - {← fmtExpr ctx 66 exp[1]!}"

    if fnName == ``HAppend.hAppend && exp.size == 2 then
      let fullE := mkAppN fn args
      if ← isTyExpr ctx fullE then
        return wrapPrec prec 55 s!"{← fmtExpr ctx 55 exp[0]!} | {← fmtExpr ctx 56 exp[1]!}"
      return wrapPrec prec 60 s!"{← fmtExpr ctx 60 exp[0]!} ++ {← fmtExpr ctx 61 exp[1]!}"

    if fnName == ``ite && exp.size == 3 then
      return wrapPrec prec 25 s!"if {← fmtExpr ctx 0 exp[0]!} then {← fmtExpr ctx 0 exp[1]!} else {← fmtExpr ctx 25 exp[2]!}"

    -- 4. Lists, tuples, options, indexing
    if fnName == ``List.nil then return "[]"

    if fnName == ``List.cons && exp.size == 2 then
      if let some elems := collectListElems (mkAppN fn args) then
        let strs ← elems.mapM (fmtExpr ctx 0)
        return s!"[{", ".intercalate strs}]"
      return wrapPrec prec 62 s!"{← fmtExpr ctx 63 exp[0]!} :: {← fmtExpr ctx 62 exp[1]!}"

    if fnName == ``Prod.mk && exp.size == 2 then
      return s!"({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"

    if fnName == ``Unit.unit then return "()"
    if fnName == ``Bool.true then return "true"
    if fnName == ``Bool.false then return "false"
    if fnName == ``Option.none then return "none"
    if fnName == ``Option.some && exp.size == 1 then
      return s!"some({← fmtExpr ctx 0 exp[0]!})"

    if fnName == ``GetElem?.getElem? && exp.size == 2 then
      return wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[0]!}[{← fmtExpr ctx 0 exp[1]!}]?"

    -- 5. Exhaustive `Tm` & `Clause` constructors
    if let some s ← fmtTm ctx prec fnName exp then return s
    if let some s ← fmtClause ctx fnName exp then return s

    -- 6. Structure constructors (`⟨a, b, ...⟩`)
    if fnName.getString! == "mk" && Lean.isStructure env fnName.getPrefix && !exp.isEmpty then
      let strs ← exp.mapM (fmtExpr ctx 0)
      return s!"⟨{", ".intercalate strs.toList}⟩"

    -- 7. Common `List.*` methods
    if fnName == ``List.length && exp.size == 1 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.length"
    if (fnName == ``List.map || fnName == ``List.take || fnName == ``List.drop) && exp.size == 2 then
      return s!"{← fmtExpr ctx 85 exp[1]!}.{fnName.getString!}({← fmtExpr ctx 0 exp[0]!})"
    if fnName == ``List.set && exp.size == 3 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.set({← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
    if fnName == ``List.zipIdx && exp.size >= 1 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.zipIdx"

    -- 8. Structural `G`-indexed and `R`-indexed predicate formatting (zero hardcoded lists!)
    if !exp.isEmpty then
      let mut graphSub? : Option String := none
      let mut hasRel := false
      let mut kept : Array Expr := #[]
      for a in exp do
        let aC := a.consumeMData
        let mut consumed := false
        if graphSub?.isNone then
          if ← isNormalGraphExpr aC then
            graphSub? := some (← fmtGraphSub aC)
            consumed := true
        if !consumed && graphSub?.isSome then
          if ← isImagesExpr aC then
            consumed := true
        if !consumed && !hasRel && ctx.relVar?.isSome then
          if aC.fvarId? == ctx.relVar? then
            hasRel := true
            consumed := true
          else if ← isElemFnExpr aC then
            consumed := true
        if !consumed then
          kept := kept.push a
      if let some subFmt := graphSub? then
        let kStrs ← kept.mapM (fmtExpr ctx 0)
        return s!"{fnName.getString!}{subFmt}({", ".intercalate kStrs.toList})"
      if hasRel then
        let kStrs ← kept.mapM (fmtExpr ctx 0)
        return s!"{fnName.getString!}_R({", ".intercalate kStrs.toList})"

    -- 9. Method syntax when `fnName`'s namespace matches `exp[0]`'s type
    if h : 0 < exp.size then
      if ← isMethodOf fnName exp[0] then
        let recv ← fmtExpr ctx 85 exp[0]
        if exp.size == 1 then
          return s!"{recv}.{fnName.getString!}"
        let rest ← (exp.extract 1 exp.size).mapM (fmtExpr ctx 0)
        return s!"{recv}.{fnName.getString!}({", ".intercalate rest.toList})"

    -- 10. Generic fallback: stripped short name applied to explicit arguments
    let short := fnName.getString!
    if exp.isEmpty then return short
    let eStrs ← exp.mapM (fmtExpr ctx 0)
    return s!"{short}({", ".intercalate eStrs.toList})"

open Elab Term Meta in
private meta def extractInductiveFamilyJson (famStr : String) (indName thmName : Name) : MetaM (Array Json) := do
  let env ← getEnv
  let ConstantInfo.inductInfo indVal ← getConstInfo indName
    | throwError "{indName} is not an inductive declaration"
  let fileDocs ← readInductiveDocs env indName
  let mut entries : Array Json := #[]
  for ctorName in indVal.ctors do
    let shortName := ctorName.getString!
    let doc := match ← findDocString? env ctorName with
      | some d => d.trimAscii.toString
      | none => fileDocs.getD shortName ""
    let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName
      | throwError "{ctorName} is not a constructor"
    let (params, fields, premises, conclusion) ←
      forallTelescope ctorVal.type fun fvars body => do
        let mut ctx : FmtCtx := {}
        for fv in fvars.toList.take indVal.numParams do
          let d ← fv.fvarId!.getDecl
          let ty ← whnf d.type
          if ty.isSort && d.userName.eraseMacroScopes == `ι then
            ctx := { ctx with tyParam? := some fv.fvarId! }
          else if ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph then
            ctx := { ctx with graphVar? := some fv.fvarId! }
          else if d.userName.eraseMacroScopes == `R then
            ctx := { ctx with relVar? := some fv.fvarId! }
        let bodyIsProp ← isProp body
        let mut ps : Array Json := #[]
        let mut fs : Array Json := #[]
        let mut hs : Array Json := #[]
        for fvar in fvars.toList.drop indVal.numParams do
          let ldecl ← fvar.fvarId!.getDecl
          if bodyIsProp then
            if ← isProp ldecl.type then
              hs := hs.push (toJson (← fmtExpr ctx 0 ldecl.type))
            else
              ps := ps.push (Json.mkObj [("name", toJson ldecl.userName.eraseMacroScopes.toString),
                ("type", toJson (← ppExprOneLine ldecl.type))])
          else
            if ldecl.binderInfo.isExplicit then
              fs := fs.push (Json.mkObj [("name", toJson ldecl.userName.eraseMacroScopes.toString),
                ("type", toJson (← ppExprOneLine ldecl.type))])
            else
              ps := ps.push (Json.mkObj [("name", toJson ldecl.userName.eraseMacroScopes.toString),
                ("type", toJson (← ppExprOneLine ldecl.type))])
        let concl ← if bodyIsProp then fmtExpr ctx 0 body else pure ""
        pure (ps, fs, hs, concl)
    entries := entries.push (Json.mkObj [
      ("family", toJson famStr),
      ("inductive", toJson indName.toString),
      ("name", toJson shortName),
      ("declaration", toJson ctorName.toString),
      ("soundness", toJson thmName.toString),
      ("doc", toJson doc),
      ("params", Json.arr params),
      ("fields", Json.arr fields),
      ("premises", Json.arr premises),
      ("conclusion", toJson conclusion)
    ])
  return entries

/-- Compile-time check and pre-serialization of all five inductive rule
families plus the non-1:1 `Rule ↔ HasTyWith` certificate-link table into a
single JSON string fragment. -/
syntax "inductiveCatalogFields%" : term

open Elab Term Meta in
elab_rules : term
  | `(inductiveCatalogFields%) => do
    let typing ← extractInductiveFamilyJson "typing"
      ``Verification.ProgramTyping.HasTyWith ``Verification.ProgramTyping.HasTyUsing.sound
    let evidence ← extractInductiveFamilyJson "evidence"
      ``Verification.ProgramCertificates.Rule ``Verification.ProgramCertificates.checkTreeUsing_sound
    let arrow ← extractInductiveFamilyJson "arrow"
      ``Verification.PositiveRules.CallArrow ``Verification.PositiveCertificates.checkArrowWith_sound
    let arrowCert ← extractInductiveFamilyJson "arrowCert"
      ``Verification.PositiveCertificates.ArrowCert ``Verification.PositiveCertificates.checkArrowWith_sound
    let step ← extractInductiveFamilyJson "step"
      ``Verification.HeapExpressionRules.StepEvidence ``Verification.HeapExpressionRules.Checker.sound

    let typingLinks : List (Name × Name × String) := [
      (``Verification.ProgramCertificates.Rule.ifTrue, ``Verification.ProgramTyping.HasTyWith.ifTag, "recorded true answer"),
      (``Verification.ProgramCertificates.Rule.ifFalse, ``Verification.ProgramTyping.HasTyWith.ifTag, "recorded false answer"),
      (``Verification.ProgramCertificates.Rule.funGraph, ``Verification.ProgramTyping.HasTyWith.funScheme, "generic closure"),
      (``Verification.ProgramCertificates.Rule.alloc, ``Verification.ProgramTyping.HasTyWith.allocDict, "dictionary allocation"),
      (``Verification.ProgramCertificates.Rule.bindMember, ``Verification.ProgramTyping.HasTyWith.bindScheme, "quantified member (empty proofs)")
    ]
    let derivedLinks : List (Name × Name × String) := [
      (``Verification.ProgramCertificates.Rule.readSummary, ``Verification.ProgramCertificates.readSummary_sound, "derived via unionVar + readView + sub")
    ]
    let env ← getEnv
    let mut certLinksJson : Array Json := #[]
    let mut linkedEvidence : Std.HashSet String := {}
    for (evName, tyName, note) in typingLinks do
      if !env.contains evName then throwError "certLinks: unknown Rule constructor {evName}"
      if !env.contains tyName then throwError "certLinks: unknown HasTyWith constructor {tyName}"
      linkedEvidence := linkedEvidence.insert evName.getString!
      certLinksJson := certLinksJson.push (Json.mkObj [
        ("evidence", toJson evName.getString!),
        ("typing", toJson tyName.getString!),
        ("note", toJson note)
      ])
    for (evName, thmName, note) in derivedLinks do
      if !env.contains evName then throwError "certLinks: unknown Rule constructor {evName}"
      if !env.contains thmName then throwError "certLinks: unknown soundness theorem {thmName}"
      linkedEvidence := linkedEvidence.insert evName.getString!
      certLinksJson := certLinksJson.push (Json.mkObj [
        ("evidence", toJson evName.getString!),
        ("derived", toJson thmName.toString),
        ("note", toJson note)
      ])
    let ConstantInfo.inductInfo tyInd ← getConstInfo ``Verification.ProgramTyping.HasTyWith
      | throwError "HasTyWith is not an inductive"
    let ConstantInfo.inductInfo evInd ← getConstInfo ``Verification.ProgramCertificates.Rule
      | throwError "Rule is not an inductive"
    let tyShortNames : Std.HashSet String := tyInd.ctors.foldl (fun s n => s.insert n.getString!) {}
    for ctor in evInd.ctors do
      let sn := ctor.getString!
      if !tyShortNames.contains sn && !linkedEvidence.contains sn then
        throwError "ProgramCertificates.Rule.{sn} has no matching HasTyWith constructor and is missing from certLinks in RuleExportMeta.lean"

    let payload := Json.mkObj [
      ("typing", Json.arr typing),
      ("evidence", Json.arr evidence),
      ("arrow", Json.arr arrow),
      ("arrowCert", Json.arr arrowCert),
      ("step", Json.arr step),
      ("certLinks", Json.arr certLinksJson)
    ]
    let s := payload.compress
    let inner := ((s.drop 1).dropEnd 1).toString
    let innerStx : TSyntax `term := quote inner
    elabTerm innerStx (some (mkConst ``String))

end Verification.RuleExportMeta
