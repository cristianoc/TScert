module

public meta import Lean.Elab.Term
public meta import Lean.DocString
public meta import Lean.Meta.Eqns
public import Lean.Data.Json
public meta import Verification.Verifier.Programs.ProgramTyping
public meta import Verification.Verifier.Programs.ProgramCertificates
public meta import Verification.Verifier.Subtyping.PositiveRules
public meta import Verification.Verifier.Subtyping.PositiveCertificates
public meta import Verification.Verifier.Programs.HeapExpressionRules.Defs
public meta import Verification.Source.Lowering.Plans
public meta import Verification.Source.Synthesis

@[expose] public section

/-! # Compile-time inductive rule extractor and structural formatter

`meta`-only companion module of `Verification.Source.RuleExport` (imported via
`meta import`, so none of its `MetaM` formatting code or `Lean.Elab`
dependencies are linked into the `verifier` executable).

`inductiveCatalogFields%` walks every rule-bearing inductive in the Lean kernel
environment (`HasTyWith`, `Rule`, `CallArrow`, `ArrowCert`, `StepEvidence`),
formats each constructor's premises and conclusion structurally over `Lean.Expr`,
validates the non-1:1 `Rule ↔ HasTyWith` certificate-link table at compile time,
extracts every executable overload-selection and binder-matching policy
inductive in its verified `.order` execution order (checking completeness,
non-empty docstrings, and `env.contains` on every linked Lean implementation
declaration), and emits one pre-serialized JSON string literal. -/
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

/-- Read the `/-- ... -/` docstring immediately preceding `def <short>` from
its source file when the environment's docMap does not retain it across module
boundaries. -/
private meta def readDefDoc (env : Environment) (declName : Name) : IO String := do
  let some modIdx := env.getModuleIdxFor? declName | return ""
  let modName := env.header.moduleNames[modIdx.toNat]!
  let relPath := "/".intercalate (modName.components.map (·.toString)) ++ ".lean"
  let path : System.FilePath := relPath
  if !(← path.pathExists) then return ""
  let contents ← IO.FS.readFile path
  let short := declName.getString!
  let lines := contents.splitOn "\n"
  let mut inDoc := false
  let mut docBuf : List String := []
  let mut pendingDoc := ""
  for line in lines do
    let trimmed := line.trimAscii.toString
    if inDoc then
      docBuf := docBuf ++ [line]
      if trimmed.endsWith "-/" then
        inDoc := false
        pendingDoc := cleanDocBlock ("\n".intercalate docBuf)
        docBuf := []
    else if trimmed.startsWith "/--" then
      if trimmed.endsWith "-/" && trimmed.length >= 5 then
        pendingDoc := cleanDocBlock trimmed
      else
        inDoc := true
        docBuf := [line]
    else if trimmed.isEmpty || trimmed.startsWith "--" then
      continue
    else
      -- Match `def <short>`, `@[...] def <short>`, `partial def <short>`, etc.
      let tokens := trimmed.splitOn " " |>.filter (!·.isEmpty)
      let isTargetDef :=
        let rec findDef : List String → Bool
          | "def" :: nm :: _ =>
            nm == short || nm.startsWith s!"{short}(" || nm.startsWith s!"{short}:" || nm.startsWith s!"{short}\{"
          | _ :: rest => findDef rest
          | [] => false
        findDef tokens
      if isTargetDef then
        return pendingDoc
      if !trimmed.startsWith "@[" then
        pendingDoc := ""
  return ""

/-- Collect short names of non-constructor, non-projection `Verification.*`
functions called in `e` so pattern and lambda binders never shadow a called
function (e.g. `Stored.views` vs a `Clause.refs` field named `views`). -/
private meta def collectCalledFnShortNames (env : Environment) (e : Expr) : Std.HashSet String :=
  let rec go (acc : Std.HashSet String) : Expr → Std.HashSet String
    | .app f a =>
      let acc' := match f.getAppFn with
        | .const nm _ =>
          if nm.getRoot == `Verification && !env.isProjectionFn nm then
            match env.find? nm with
            | some (.defnInfo _) | some (.opaqueInfo _) => acc.insert nm.getString!
            | _ => acc
          else acc
        | _ => acc
      go (go acc' f) a
    | .lam _ t b _ => go (go acc t) b
    | .forallE _ t b _ => go (go acc t) b
    | .letE _ t v b _ => go (go (go acc t) v) b
    | .mdata _ x => go acc x
    | .proj _ _ x => go acc x
    | _ => acc
  go {} e

/-- Context threaded through structural kernel-`Expr` formatting: the graph
variable `G`, the equation store `T`, the subtyping relation `R` / `sub`, the
label type parameter `ι`, whether we are inside a `match` arm body (so nested
`match` expressions parenthesize unambiguously), and in-scope binder
disambiguation. -/
private meta structure FmtCtx where
  graphVar? : Option FVarId := none
  storeVar? : Option FVarId := none
  relVar? : Option FVarId := none
  tyParam? : Option FVarId := none
  inMatchArm : Bool := false
  usedNames : Std.HashSet String := {}
  rename : Std.HashMap FVarId String := {}

private meta def FmtCtx.bindVar (ctx : FmtCtx) (fv : FVarId) (base : String) : FmtCtx × String :=
  let rec pick : Nat → String → String
    | 0, s => s
    | n + 1, s => if ctx.usedNames.contains s then pick n (s ++ "'") else s
  let chosen := pick 8 base
  ({ ctx with usedNames := ctx.usedNames.insert chosen, rename := ctx.rename.insert fv chosen }, chosen)

private meta def wrapPrec (outer inner : Nat) (s : String) : String :=
  if inner < outer then s!"({s})" else s

open Meta in
private meta def isNormalGraphExpr (e : Expr) : MetaM Bool := do
  let ty ← whnf (← inferType e)
  return ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph

open Meta in
private meta def isStoreType (ty : Expr) : MetaM Bool := do
  if ty.consumeMData.getAppFn.constName? == some ``Verification.EquationStore.State then
    return true
  let tyW ← whnf ty
  return tyW.getAppFn.constName? == some ``Verification.EquationStore.State

open Meta in
private meta def isStoreExpr (e : Expr) : MetaM Bool := do
  isStoreType (← inferType e)

open Meta in
/-- True when `ty` is a binary Boolean/Prop subtyping predicate
`Ty _ → Ty _ → Bool | Prop | m Bool`, so its applications format as `A <: B`. -/
private meta def isSubRelType (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  match ty with
  | .forallE _ d1 b1 _ =>
    if b1.hasLooseBVars then return false
    if d1.consumeMData.getAppFn.constName? != some ``Verification.ProgramTyping.Ty then return false
    let b1W ← whnf b1
    match b1W with
    | .forallE _ d2 b2 _ =>
      if b2.hasLooseBVars then return false
      if d2.consumeMData.getAppFn.constName? != some ``Verification.ProgramTyping.Ty then return false
      let cod ← whnf b2
      if cod.isProp || cod.constName? == some ``Bool then return true
      -- Monadic predicate `m Bool` (e.g. `StateT ... Bool`).
      let codArgs := cod.getAppArgs
      return !codArgs.isEmpty && codArgs.back!.consumeMData.constName? == some ``Bool
    | _ => return false
  | _ => return false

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
/-- Strip `MData` and `Pure.pure` wrappers. -/
private meta partial def unwrapPure (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``Pure.pure then
    let exp ← explicitArgsOf e.getAppFn e.getAppArgs
    if exp.size == 1 then return ← unwrapPure exp[0]!
  return e

open Meta in
private meta def isBoolLit (e : Expr) (b : Bool) : MetaM Bool := do
  let e ← unwrapPure e
  return e.constName? == some (if b then ``Bool.true else ``Bool.false)

open Meta in
/-- True for Lean compiler-generated matchers (`getMatcherInfo?`) and sparse
pattern-match eliminators (`_sparseCasesOn_*`). -/
private meta def isMatcherName (fnName : Name) : MetaM Bool := do
  if (← getMatcherInfo? fnName).isSome then return true
  return fnName.getString!.startsWith "_sparseCasesOn"

open Meta in
/-- Unfold a single Lean compiler-generated matcher or `_sparseCasesOn_*`
eliminator into its underlying `casesOn` expression and beta-reduce. -/
private meta def unfoldMatcherApp? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let .const fnName us := fn | return none
  if !(← isMatcherName fnName) then return none
  let env ← getEnv
  let some (.defnInfo dVal) := env.find? fnName | return none
  let body := dVal.value.instantiateLevelParams dVal.levelParams us
  return some (← Core.betaReduce (mkAppN body e.getAppArgs))

private meta def countForallBinders : Expr → Nat
  | .mdata _ b => countForallBinders b
  | .forallE _ _ body _ => 1 + countForallBinders body
  | _ => 0

open Meta in
/-- Normalize an `Ind.casesOn` or `Ind.rec` application into `(indName, scrut, minors)`
where each minor is a lambda over `ctorVal.numFields` constructor fields with
induction-hypothesis binders dropped (when unused, as in `_sparseCasesOn_*`)
and any trailing arguments beta-reduced into each arm. -/
private meta def normalizeElim (fnName : Name) (args : Array Expr) : MetaM (Option (Name × Expr × Array Expr)) := do
  let env ← getEnv
  let indName := fnName.getPrefix
  let some (.inductInfo indVal) := env.find? indName | return none
  if fnName.getString! == "casesOn" then
    let scrutIdx := indVal.numParams + 1 + indVal.numIndices
    let endMinors := scrutIdx + 1 + indVal.ctors.length
    if endMinors > args.size then return none
    let scrut := args[scrutIdx]!
    let rawMinors := args.extract (scrutIdx + 1) endMinors
    let extra := args.extract endMinors args.size
    if extra.isEmpty then
      return some (indName, scrut, rawMinors)
    let mut out : Array Expr := #[]
    for h : i in [:indVal.ctors.length] do
      let ConstantInfo.ctorInfo ctorVal ← getConstInfo indVal.ctors[i] | return none
      let m ← lambdaBoundedTelescope rawMinors[i]! ctorVal.numFields fun ys body => do
        let reduced ← Core.betaReduce (mkAppN body extra)
        mkLambdaFVars ys reduced
      out := out.push m
    return some (indName, scrut, out)
  if fnName.getString! == "rec" then
    let some (.recInfo recVal) := env.find? fnName | return none
    let majorIdx := recVal.getMajorIdx
    let firstMinorIdx := recVal.getFirstMinorIdx
    if majorIdx >= args.size then return none
    let scrut := args[majorIdx]!
    let extra := args.extract (majorIdx + 1) args.size
    -- Compute the `forallE` arity of each minor from `recVal.type`.
    let minorArities ← forallBoundedTelescope recVal.type (some (firstMinorIdx + recVal.numMinors)) fun fvars _ => do
      let mut arr : Array Nat := #[]
      for k in [firstMinorIdx : firstMinorIdx + recVal.numMinors] do
        if h : k < fvars.size then
          let d ← fvars[k].fvarId!.getDecl
          arr := arr.push (countForallBinders d.type)
        else
          arr := arr.push 0
      pure arr
    let mut out : Array Expr := #[]
    for ctorName in indVal.ctors do
      let some mIdx := recVal.rules.findIdx? (·.ctor == ctorName) | return none
      let argIdx := firstMinorIdx + mIdx
      if argIdx >= args.size then return none
      let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName | return none
      let totalArity := minorArities.getD mIdx ctorVal.numFields
      let rawMinor := args[argIdx]!
      let m? ← lambdaBoundedTelescope rawMinor totalArity fun ys body => do
        let reduced ← Core.betaReduce (mkAppN body extra)
        let fieldVars := ys.extract 0 (min ctorVal.numFields ys.size)
        let ihVars := ys.extract (min ctorVal.numFields ys.size) ys.size
        if ihVars.any (fun v => reduced.containsFVar v.fvarId!) then
          return none
        return some (← mkLambdaFVars fieldVars reduced)
      let some m := m? | return none
      out := out.push m
    return some (indName, scrut, out)
  return none

open Meta in
/-- Structural kernel-`Expr` formatter for calculus propositions, terms,
clauses, types, and `@[expose]` decision predicates/helpers. Replaces downstream
regex/string rewriting with direct inspection of resolved Lean kernel names,
structure projections, `casesOn` eliminators, and `NormalGraph`/`R`-typed
arguments. -/
private meta partial def fmtExpr (ctx : FmtCtx) (prec : Nat) (e : Expr) : MetaM String := do
  let e := e.consumeMData
  match e with
  | .fvar fv =>
    if let some nm := ctx.rename.get? fv then return nm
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
  | .letE n ty val body _ =>
    if !body.hasLooseBVars then
      return ← fmtExpr ctx prec body
    let valC := val.consumeMData
    if n.hasMacroScopes && (valC.isFVar || valC.isConst || valC.isLit) then
      return ← fmtExpr ctx prec (body.instantiate1 val)
    let vStr ← fmtExpr ctx 0 val
    withLetDecl n ty val fun fv => do
      let (ctx', nm) := ctx.bindVar fv.fvarId! n.eraseMacroScopes.toString
      let bStr ← fmtExpr ctx' 0 (body.instantiate1 fv)
      return wrapPrec prec 15 s!"let {nm} := {vStr} in {bStr}"
  | .lam .. =>
    fmtLambda ctx prec e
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
  fmtLambda (ctx : FmtCtx) (prec : Nat) (e : Expr) : MetaM String := do
    lambdaBoundedTelescope e 1 fun xs body => do
      if xs.size == 1 then
        let x := xs[0]!
        let b := body.consumeMData
        -- Unwrap `fun p => Prod.casesOn p (fun a b => inner)` into `fun (a, b) => inner`.
        let bUnfolded ← match ← unfoldMatcherApp? b with
          | some b' => pure b'
          | none => pure b
        if bUnfolded.getAppFn.constName? == some ``Prod.casesOn then
          let pArgs := bUnfolded.getAppArgs
          if pArgs.size >= 5 && pArgs[3]!.consumeMData == x then
            return ← lambdaBoundedTelescope pArgs[4]! 2 fun ys inner => do
              if ys.size == 2 then
                let (ctx1, n0) := ctx.bindVar ys[0]!.fvarId! (← ys[0]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
                let (ctx2, n1) := ctx1.bindVar ys[1]!.fvarId! (← ys[1]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
                let bStr ← fmtExpr ctx2 0 inner
                return wrapPrec prec 5 s!"fun ({n0}, {n1}) => {bStr}"
              let (ctx', xName) := ctx.bindVar x.fvarId! (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
              let bStr ← fmtExpr ctx' 0 body
              return wrapPrec prec 5 s!"fun {xName} => {bStr}"
      lambdaTelescope e fun xs body => do
        let mut ctx' := ctx
        let mut names : Array String := #[]
        for x in xs do
          let raw := (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let (cNext, nm) := ctx'.bindVar x.fvarId! raw
          ctx' := cNext
          names := names.push nm
        let b ← fmtExpr ctx' 0 body
        return wrapPrec prec 5 s!"fun {" ".intercalate names.toList} => {b}"

  fmtBoolNot (ctx : FmtCtx) (prec : Nat) (inner : Expr) : MetaM String := do
    let inner ← unwrapPure inner
    match inner.getAppFn.constName? with
    | some ``BEq.beq =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 2 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[0]!} ≠ {← fmtExpr ctx 45 mExp[1]!}"
    | some ``List.contains =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 2 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[1]!} ∉ {← fmtExpr ctx 45 mExp[0]!}"
    | some ``List.elem =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 2 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[0]!} ∉ {← fmtExpr ctx 45 mExp[1]!}"
    | some ``List.isEmpty =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 1 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[0]!} ≠ []"
    | some ``Option.isNone =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 1 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[0]!} ≠ none"
    | some ``Option.isSome =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 1 then
        return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[0]!} = none"
    | some ``Bool.not =>
      let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
      if mExp.size == 1 then
        return ← fmtExpr ctx prec mExp[0]!
    | _ => pure ()
    return wrapPrec prec 75 s!"¬{← fmtExpr ctx 75 inner}"

  unwrapEqTrue (e : Expr) : MetaM Expr := do
    let e := e.consumeMData
    if e.getAppFn.constName? == some ``Eq then
      let exp ← explicitArgsOf e.getAppFn e.getAppArgs
      if exp.size == 2 && exp[1]!.consumeMData.constName? == some ``Bool.true then
        return exp[0]!.consumeMData
    return e

  fmtBoolIf (ctx : FmtCtx) (prec : Nat) (condE tArm fArm : Expr) : MetaM String := do
    let condE ← unwrapEqTrue condE
    let tIsTrue ← isBoolLit tArm true
    let tIsFalse ← isBoolLit tArm false
    let fIsTrue ← isBoolLit fArm true
    let fIsFalse ← isBoolLit fArm false
    if tIsTrue && fIsFalse then return ← fmtExpr ctx prec condE
    if tIsFalse && fIsTrue then return ← fmtBoolNot ctx prec condE
    if fIsFalse then
      return wrapPrec prec 35 s!"{← fmtExpr ctx 35 condE} ∧ {← fmtExpr ctx 36 tArm}"
    if tIsTrue then
      return wrapPrec prec 30 s!"{← fmtExpr ctx 30 condE} ∨ {← fmtExpr ctx 31 fArm}"
    if tIsFalse then
      return wrapPrec prec 35 s!"{← fmtBoolNot ctx 35 condE} ∧ {← fmtExpr ctx 36 fArm}"
    return wrapPrec prec 25 s!"if {← fmtExpr ctx 0 condE} then {← fmtExpr ctx 0 tArm} else {← fmtExpr ctx 25 fArm}"

  fmtQuantLam (ctx : FmtCtx) (prec : Nat) (qSym : String) (coll lam : Expr) : MetaM String := do
    let collStr ← fmtExpr ctx 45 coll
    let lamC := lam.consumeMData
    if lamC.isLambda then
      lambdaBoundedTelescope lamC 1 fun xs body => do
        if xs.size == 1 then
          let x := xs[0]!
          let rawX := (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let b := body.consumeMData
          let bUnfolded ← match ← unfoldMatcherApp? b with
            | some b' => pure b'
            | none => pure b
          if bUnfolded.getAppFn.constName? == some ``Prod.casesOn then
            let pArgs := bUnfolded.getAppArgs
            if pArgs.size >= 5 && pArgs[3]!.consumeMData == x then
              return ← lambdaBoundedTelescope pArgs[4]! 2 fun ys inner => do
                if ys.size == 2 then
                  let (ctx1, n0) := ctx.bindVar ys[0]!.fvarId! (← ys[0]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
                  let (ctx2, n1) := ctx1.bindVar ys[1]!.fvarId! (← ys[1]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
                  let bStr ← fmtExpr ctx2 10 inner
                  return wrapPrec prec 10 s!"{qSym} ({n0}, {n1}) ∈ {collStr}, {bStr}"
                let (ctx', xName) := ctx.bindVar x.fvarId! rawX
                let bStr ← fmtExpr ctx' 10 body
                return wrapPrec prec 10 s!"{qSym} {xName} ∈ {collStr}, {bStr}"
          let (ctx', xName) := ctx.bindVar x.fvarId! rawX
          let bStr ← fmtExpr ctx' 10 body
          return wrapPrec prec 10 s!"{qSym} {xName} ∈ {collStr}, {bStr}"
        let lStr ← fmtExpr ctx 0 lamC
        return wrapPrec prec 10 s!"{qSym} x ∈ {collStr}, {lStr}(x)"
    else
      let lamTy ← whnf (← inferType lamC)
      match lamTy with
      | .forallE n dom _ _ =>
        let nm := if n.isAnonymous || n.hasMacroScopes then `x else n.eraseMacroScopes
        withLocalDeclD nm dom fun fv => do
          let (ctx', chosen) := ctx.bindVar fv.fvarId! nm.toString
          let appE ← Core.betaReduce (mkApp lamC fv)
          let bStr ← fmtExpr ctx' 10 appE
          return wrapPrec prec 10 s!"{qSym} {chosen} ∈ {collStr}, {bStr}"
      | _ =>
        let lStr ← fmtExpr ctx 0 lamC
        return wrapPrec prec 10 s!"{qSym} x ∈ {collStr}, {lStr}(x)"

  ctorShortName (ctorName : Name) : String :=
    match ctorName with
    | ``Verification.PositiveNormalization.Clause.nul => "null"
    | ``Verification.PositiveNormalization.Clause.undef => "undefined"
    | ``Verification.PositiveNormalization.Clause.bool => "boolean"
    | ``Verification.PositiveNormalization.Clause.num => "number"
    | ``Verification.PositiveNormalization.Clause.str => "string"
    | ``Verification.PositiveNormalization.Clause.bigint => "bigint"
    | ``Verification.PositiveNormalization.Clause.symbol => "symbol"
    | ``Verification.PositiveNormalization.Clause.top => "unknown"
    | _ => ctorName.getString!

  /-- Try to peel a single-pattern match on bound variable `v` at the head of `body`
  whose every other constructor arm formats to `fallback`, returning the updated
  formatting context, the nested pattern text, and the peeled inner body. -/
  peelFieldVar : Nat → FmtCtx → Expr → String → Expr → MetaM (Option (FmtCtx × String × Expr))
    | 0, _, _, _, _ => return none
    | fuel + 1, ctx, v, fallback, body => do
      let bodyU ← match ← unfoldMatcherApp? body with
        | some u => pure u
        | none => pure body.consumeMData
      let some fnName := bodyU.getAppFn.constName? | return none
      if fnName.getString! != "casesOn" && fnName.getString! != "rec" then return none
      let some (indName, scrut, minors) ← normalizeElim fnName bodyU.getAppArgs | return none
      if scrut.consumeMData != v then return none
      let env ← getEnv
      let some (.inductInfo indVal) := env.find? indName | return none
      if minors.size < indVal.ctors.length then return none

      if indName == ``List && minors.size >= 2 then
        let consIsFallback ← lambdaBoundedTelescope minors[1]! 2 fun ys consBody => do
          if ys.any (fun y => consBody.containsFVar y.fvarId!) then return false
          pure ((← fmtExpr ctx 0 consBody) == fallback)
        if consIsFallback && !minors[0]!.containsFVar v.fvarId! then
          return some (ctx, "[]", minors[0]!)
        if (← fmtExpr ctx 0 minors[0]!) == fallback then
          let res? ← lambdaBoundedTelescope minors[1]! 2 fun ys inner => do
            if ys.size != 2 then return none
            let hVar := ys[0]!
            let tVar := ys[1]!
            let (ctx1, hName) := ctx.bindVar hVar.fvarId! (← hVar.fvarId!.getDecl).userName.eraseMacroScopes.toString
            if let some (ctxT, "[]", bodyT) ← peelFieldVar fuel ctx1 tVar fallback inner then
              if bodyT.containsFVar v.fvarId! || bodyT.containsFVar tVar.fvarId! then return none
              if let some (ctxH, hPat, bodyH) ← peelFieldVar fuel ctxT hVar fallback bodyT then
                return some (ctxH, s!"[{hPat}]", bodyH)
              let hPat := if bodyT.containsFVar hVar.fvarId! then hName else "_"
              return some (ctxT, s!"[{hPat}]", bodyT)
            return none
          if res?.isSome then return res?
        return none

      if indName == ``Prod || indName == ``Bool || indName == ``Option then
        return none

      -- General inductive: succeed when exactly one constructor arm differs from `fallback`.
      let mut nonFallbackIdx? : Option Nat := none
      let mut moreThanOne := false
      for h : i in [:indVal.ctors.length] do
        let ctorName := indVal.ctors[i]
        let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName | continue
        let isFb ← lambdaBoundedTelescope minors[i]! ctorVal.numFields fun ys armBody => do
          if ys.any (fun y => armBody.containsFVar y.fvarId!) then return false
          pure ((← fmtExpr ctx 0 armBody) == fallback)
        if !isFb then
          if nonFallbackIdx?.isSome then
            moreThanOne := true
            break
          nonFallbackIdx? := some i
      if moreThanOne then return none
      let some idx := nonFallbackIdx? | return none
      let some ctorName := indVal.ctors[idx]? | return none
      let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName | return none
      let cShort := ctorShortName ctorName
      lambdaBoundedTelescope minors[idx]! ctorVal.numFields fun ys armBody => do
        if armBody.containsFVar v.fvarId! then return none
        let mut ctx' := ctx
        let mut curBody := armBody
        let mut patParts : Array String := #[]
        let mut hasNonWild := false
        for y in ys do
          if let some (ctxNext, yPat, nextBody) ← peelFieldVar fuel ctx' y fallback curBody then
            ctx' := ctxNext
            curBody := nextBody
            patParts := patParts.push yPat
            hasNonWild := true
          else if curBody.containsFVar y.fvarId! then
            let raw := (← y.fvarId!.getDecl).userName.eraseMacroScopes.toString
            let (ctxNext, nm) := ctx'.bindVar y.fvarId! raw
            ctx' := ctxNext
            patParts := patParts.push nm
            hasNonWild := true
          else
            patParts := patParts.push "_"
        let patStr :=
          if patParts.isEmpty then cShort
          else if !hasNonWild then s!"{cShort}(…)"
          else s!"{cShort}({", ".intercalate patParts.toList})"
        return some (ctx', patStr, curBody)

  fmtElim (ctx : FmtCtx) (prec : Nat) (fnName : Name) (args : Array Expr) : MetaM (Option String) := do
    let some (indName, scrut, minors) ← normalizeElim fnName args | return none
    let env ← getEnv
    let some (.inductInfo indVal) := env.find? indName | return none
    if minors.size < indVal.ctors.length then return none
    let wrapMatch (s : String) : String :=
      if ctx.inMatchArm || 15 < prec then s!"({s})" else s

    -- Standard `Prod`: destructure pair cleanly.
    if indName == ``Prod && minors.size >= 1 then
      let sC := scrut.consumeMData
      if sC.getAppFn.constName? == some ``Prod.mk then
        let sExp ← explicitArgsOf sC.getAppFn sC.getAppArgs
        if sExp.size == 2 then
          let reduced ← Core.betaReduce (mkAppN minors[0]! #[sExp[0]!, sExp[1]!])
          return some (← fmtExpr ctx prec reduced)
      return some (← lambdaBoundedTelescope minors[0]! 2 fun ys inner => do
        if ys.size == 2 then
          let (ctx1, n0) := ctx.bindVar ys[0]!.fvarId! (← ys[0]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let (ctx2, n1) := ctx1.bindVar ys[1]!.fvarId! (← ys[1]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let sStr ← fmtExpr { ctx with inMatchArm := false } 0 scrut
          let bStr ← fmtExpr ctx2 0 inner
          return wrapPrec prec 15 s!"let ({n0}, {n1}) := {sStr} in {bStr}"
        ppExprOneLine (mkAppN (mkConst fnName) args))

    -- Standard `Bool`: constructor order is `[false, true]`.
    if indName == ``Bool && minors.size >= 2 then
      return some (← fmtBoolIf ctx prec scrut minors[1]! minors[0]!)

    -- Standard `Option`: constructor order is `[none, some]`.
    if indName == ``Option && minors.size >= 2 then
      let noneArm := minors[0]!
      let someArm := minors[1]!
      if ← isBoolLit noneArm true then
        return some (← fmtQuantLam ctx prec "∀" scrut someArm)
      if ← isBoolLit noneArm false then
        return some (← fmtQuantLam ctx prec "∃" scrut someArm)
      let sStr ← fmtExpr { ctx with inMatchArm := false } 0 scrut
      let armCtx := { ctx with inMatchArm := true }
      let nStr ← fmtExpr armCtx 0 noneArm
      let someStr ← lambdaBoundedTelescope someArm 1 fun ys inner => do
        if ys.size == 1 then
          let (ctx', yName) := armCtx.bindVar ys[0]!.fvarId! (← ys[0]!.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let iStr ← fmtExpr ctx' 0 inner
          return s!"some({yName}) => {iStr}"
        return s!"some(x) => {← fmtExpr armCtx 0 someArm}(x)"
      return some (wrapMatch s!"match {sStr} with | {someStr} | none => {nStr}")

    -- Standard `List`: constructor order is `[nil, cons]`.
    if indName == ``List && minors.size >= 2 then
      let sStr ← fmtExpr { ctx with inMatchArm := false } 0 scrut
      let armCtx := { ctx with inMatchArm := true }
      let nilStr ← fmtExpr armCtx 0 minors[0]!
      let consRes ← lambdaBoundedTelescope minors[1]! 2 fun ys inner => do
        if ys.size == 2 then
          let hVar := ys[0]!
          let tVar := ys[1]!
          let (ctx1, hName) := armCtx.bindVar hVar.fvarId! (← hVar.fvarId!.getDecl).userName.eraseMacroScopes.toString
          let (ctx2, tName) := ctx1.bindVar tVar.fvarId! (← tVar.fvarId!.getDecl).userName.eraseMacroScopes.toString
          -- Case A: `tail` peels directly to `[]` with fallback `nilStr`.
          if let some (ctxT, "[]", bodyT) ← peelFieldVar 4 ctx1 tVar nilStr inner then
            if !bodyT.containsFVar tVar.fvarId! then
              if let some (ctxH, hPat, bodyH) ← peelFieldVar 4 ctxT hVar nilStr bodyT then
                return some (wrapMatch s!"match {sStr} with | [{hPat}] => {← fmtExpr ctxH 0 bodyH} | _ => {nilStr}")
              let hPat := if bodyT.containsFVar hVar.fvarId! then hName else "_"
              return some (wrapMatch s!"match {sStr} with | [{hPat}] => {← fmtExpr ctxT 0 bodyT} | _ => {nilStr}")
          -- Case B: `inner` eliminates `head` first and every non-`nilStr` arm peels `tail` to `[]`.
          let innerU ← match ← unfoldMatcherApp? inner with
            | some u => pure u
            | none => pure inner.consumeMData
          if let some hFn := innerU.getAppFn.constName? then
            if hFn.getString! == "casesOn" || hFn.getString! == "rec" then
              if let some (hInd, hScrut, hMinors) ← normalizeElim hFn innerU.getAppArgs then
                if hScrut.consumeMData == hVar && hInd != ``Prod && hInd != ``Bool && hInd != ``Option && hInd != ``List then
                  if let some (.inductInfo hIndVal) := env.find? hInd then
                    if hMinors.size >= hIndVal.ctors.length then
                      let mut ok := true
                      let mut collapsed : Array (String × String × Bool) := #[]
                      for h : j in [:hIndVal.ctors.length] do
                        let cName := hIndVal.ctors[j]
                        let ConstantInfo.ctorInfo cVal ← getConstInfo cName | do ok := false; break
                        let cShort := ctorShortName cName
                        let armRes? ← lambdaBoundedTelescope hMinors[j]! cVal.numFields fun cys cBody => do
                          if !cys.any (fun cy => cBody.containsFVar cy.fvarId!) &&
                             !cBody.containsFVar hVar.fvarId! && !cBody.containsFVar tVar.fvarId! &&
                             (← fmtExpr armCtx 0 cBody) == nilStr then
                            return some none
                          -- Peel fields against `nilStr`, then peel `tVar` to `[]`.
                          let mut ctxP := armCtx
                          let mut curB := cBody
                          let mut pParts : Array String := #[]
                          let mut hasNonWild := false
                          for cy in cys do
                            if let some (ctxNext, pPat, nextB) ← peelFieldVar 4 ctxP cy nilStr curB then
                              ctxP := ctxNext
                              curB := nextB
                              pParts := pParts.push pPat
                              hasNonWild := true
                            else if curB.containsFVar cy.fvarId! then
                              let raw := (← cy.fvarId!.getDecl).userName.eraseMacroScopes.toString
                              let (ctxNext, nm) := ctxP.bindVar cy.fvarId! raw
                              ctxP := ctxNext
                              pParts := pParts.push nm
                              hasNonWild := true
                            else
                              pParts := pParts.push "_"
                          if let some (ctxFinal, "[]", finalB) ← peelFieldVar 4 ctxP tVar nilStr curB then
                            if !finalB.containsFVar tVar.fvarId! && !finalB.containsFVar hVar.fvarId! then
                              let pStr :=
                                if pParts.isEmpty then cShort
                                else if !hasNonWild then s!"{cShort}(…)"
                                else s!"{cShort}({", ".intercalate pParts.toList})"
                              return some (some (s!"[{pStr}]", ← fmtExpr ctxFinal 0 finalB, hasNonWild))
                          return none
                        match armRes? with
                        | none => ok := false; break
                        | some none => pure ()
                        | some (some entry) => collapsed := collapsed.push entry
                      if ok && !collapsed.isEmpty then
                        -- Collapse multiple field-free arms sharing the exact same RHS into grouped or-patterns.
                        let allSameFieldFree :=
                          collapsed.size >= 2 &&
                          collapsed.all (fun (_, r, used) => !used && r == collapsed[0]!.2.1)
                        if allSameFieldFree then
                          let pats := " | ".intercalate (collapsed.map (·.1)).toList
                          return some (wrapMatch s!"match {sStr} with | {pats} => {collapsed[0]!.2.1} | _ => {nilStr}")
                        let armStrs := collapsed.map (fun (p, r, _) => s!"| {p} => {r}") |>.push s!"| _ => {nilStr}"
                        return some (wrapMatch s!"match {sStr} with {" ".intercalate armStrs.toList}")
          let iStr ← fmtExpr ctx2 0 inner
          let hPat := if inner.containsFVar hVar.fvarId! then hName else "_"
          let tPat := if inner.containsFVar tVar.fvarId! then tName else "_"
          if hPat == "_" && tPat == "_" && iStr == "false" && nilStr == "true" then
            return some (wrapPrec prec 40 s!"{sStr} = []")
          if hPat == "_" && tPat == "_" && iStr == "true" && nilStr == "false" then
            return some (wrapPrec prec 40 s!"{sStr} ≠ []")
          return some (wrapMatch s!"match {sStr} with | [] => {nilStr} | {hPat} :: {tPat} => {iStr}")
        return none
      if let some res := consRes then return some res

    -- General inductive elimination: pass 1 inspects arms and finds any shared
    -- field-free default RHS; pass 2 peels nested single-constructor field patterns
    -- sharing that default.
    let sStr ← fmtExpr { ctx with inMatchArm := false } 0 scrut
    let armCtx := { ctx with inMatchArm := true }
    let mut arms : Array (Nat × String × String × String × Bool) := #[]
    for h : i in [:indVal.ctors.length] do
      let ctorName := indVal.ctors[i]
      let minor := minors[i]!
      let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName | continue
      let ctorShort := ctorShortName ctorName
      let (pat, rhsStr, usesField) ← lambdaBoundedTelescope minor ctorVal.numFields fun ys body => do
        let mut ctx' := armCtx
        let mut patParts : Array String := #[]
        let mut used := false
        for y in ys do
          if body.containsFVar y.fvarId! then
            used := true
            let raw := (← y.fvarId!.getDecl).userName.eraseMacroScopes.toString
            let (cNext, nm) := ctx'.bindVar y.fvarId! raw
            ctx' := cNext
            patParts := patParts.push nm
          else
            patParts := patParts.push "_"
        let rhs ← fmtExpr ctx' 0 body
        let patStr :=
          if patParts.isEmpty then ctorShort
          else if !used then s!"{ctorShort}(…)"
          else s!"{ctorShort}({", ".intercalate patParts.toList})"
        pure (patStr, rhs, used)
      arms := arms.push (i, ctorShort, pat, rhsStr, usesField)

    -- Find the most common field-free RHS to collapse into `| _ => dflt` when ≥ 2 arms share it.
    let mut freq : Std.HashMap String Nat := {}
    for (_, _, _, rhs, used) in arms do
      if !used then
        freq := freq.insert rhs ((freq.getD rhs 0) + 1)
    let mut dfltRhs? : Option String := none
    let mut bestCnt : Nat := 1
    for (rhs, cnt) in freq.toList do
      if cnt > bestCnt then
        bestCnt := cnt
        dfltRhs? := some rhs

    if let some dflt := dfltRhs? then
      let nonDefault := arms.filter fun (_, _, _, rhs, used) => used || rhs != dflt
      -- Clean set-membership shorthand when all matching arms return `true` (or `false`) without using fields.
      if dflt == "false" && !nonDefault.isEmpty && nonDefault.all (fun (_, _, _, rhs, used) => !used && rhs == "true") then
        let names := nonDefault.map (·.2.1)
        if names.size == 1 then
          return some (wrapPrec prec 40 s!"{sStr} = {names[0]!}")
        return some (wrapPrec prec 40 s!"{sStr} ∈ \{{", ".intercalate names.toList}}")
      if dflt == "true" && !nonDefault.isEmpty && nonDefault.all (fun (_, _, _, rhs, used) => !used && rhs == "false") then
        let names := nonDefault.map (·.2.1)
        if names.size == 1 then
          return some (wrapPrec prec 40 s!"{sStr} ≠ {names[0]!}")
        return some (wrapPrec prec 40 s!"{sStr} ∉ \{{", ".intercalate names.toList}}")
      -- Pass 2: peel nested field patterns against `dflt` on each non-default arm.
      let mut armStrs : Array String := #[]
      for (i, ctorShort, pat, rhs, used) in nonDefault do
        if !used then
          armStrs := armStrs.push s!"| {pat} => {rhs}"
        else if let some ctorName := indVal.ctors[i]? then
          let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName | do
            armStrs := armStrs.push s!"| {pat} => {rhs}"
            continue
          let (pPat, pRhs) ← lambdaBoundedTelescope minors[i]! ctorVal.numFields fun ys body => do
            let mut ctx' := armCtx
            let mut curBody := body
            let mut patParts : Array String := #[]
            let mut hasNonWild := false
            for y in ys do
              if let some (ctxNext, yPat, nextBody) ← peelFieldVar 4 ctx' y dflt curBody then
                ctx' := ctxNext
                curBody := nextBody
                patParts := patParts.push yPat
                hasNonWild := true
              else if curBody.containsFVar y.fvarId! then
                let raw := (← y.fvarId!.getDecl).userName.eraseMacroScopes.toString
                let (ctxNext, nm) := ctx'.bindVar y.fvarId! raw
                ctx' := ctxNext
                patParts := patParts.push nm
                hasNonWild := true
              else
                patParts := patParts.push "_"
            let pStr :=
              if patParts.isEmpty then ctorShort
              else if !hasNonWild then s!"{ctorShort}(…)"
              else s!"{ctorShort}({", ".intercalate patParts.toList})"
            pure (pStr, ← fmtExpr ctx' 0 curBody)
          armStrs := armStrs.push s!"| {pPat} => {pRhs}"
        else
          armStrs := armStrs.push s!"| {pat} => {rhs}"
      armStrs := armStrs.push s!"| _ => {dflt}"
      return some (wrapMatch s!"match {sStr} with {" ".intercalate armStrs.toList}")
    else
      let armStrs := arms.map fun (_, _, pat, rhs, _) => s!"| {pat} => {rhs}"
      return some (wrapMatch s!"match {sStr} with {" ".intercalate armStrs.toList}")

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

    -- 0. Unfold compiler-generated pattern matchers (`getMatcherInfo?`, `_sparseCasesOn_*`)
    --    into `casesOn`, and format inductive `casesOn` eliminators structurally.
    if ← isMatcherName fnName then
      if let some unfolded ← unfoldMatcherApp? (mkAppN fn args) then
        return ← fmtExpr ctx prec unfolded

    if fnName.getString! == "casesOn" || fnName.getString! == "rec" then
      if let some s ← fmtElim ctx prec fnName args then
        return s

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

    -- 1. Core calculus judgments & subtyping predicates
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

    if fnName == ``Verification.SourceElaboration.within && exp.size == 3 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[1]!} <: {← fmtExpr ctx 45 exp[2]!}"

    if fnName == ``Verification.SourceElaboration.Synthesis.withinW && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} <: {← fmtExpr ctx 45 exp[1]!}"

    if (fnName == ``Pure.pure || fnName == ``Decidable.decide) && exp.size == 1 then
      return ← fmtExpr ctx prec exp[0]!

    -- 2. Standard logic, Boolean & equality connectives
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

    if fnName == ``BEq.beq && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} = {← fmtExpr ctx 45 exp[1]!}"

    if (fnName == ``Ne || fnName == ``bne) && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≠ {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``Not && exp.size == 1 then
      let inner := exp[0]!.consumeMData
      if inner.getAppFn.constName? == some ``Membership.mem then
        let mExp ← explicitArgsOf inner.getAppFn inner.getAppArgs
        if mExp.size == 2 then
          return wrapPrec prec 40 s!"{← fmtExpr ctx 45 mExp[1]!} ∉ {← fmtExpr ctx 45 mExp[0]!}"
      return wrapPrec prec 75 s!"¬{← fmtExpr ctx 75 inner}"

    if fnName == ``Bool.not && exp.size == 1 then
      return ← fmtBoolNot ctx prec exp[0]!

    if (fnName == ``And || fnName == ``Bool.and || fnName == ``andM) && exp.size == 2 then
      return wrapPrec prec 35 s!"{← fmtExpr ctx 35 exp[0]!} ∧ {← fmtExpr ctx 35 exp[1]!}"

    if (fnName == ``Or || fnName == ``Bool.or || fnName == ``orM) && exp.size == 2 then
      return wrapPrec prec 30 s!"{← fmtExpr ctx 30 exp[0]!} ∨ {← fmtExpr ctx 30 exp[1]!}"

    if (fnName == ``HOrElse.hOrElse || fnName == ``OrElse.orElse) && exp.size == 2 then
      let rhsE := match exp[1]!.consumeMData with
        | .lam _ _ body _ => if !body.hasLooseBVars then body else exp[1]!
        | other => other
      return wrapPrec prec 28 s!"{← fmtExpr ctx 29 exp[0]!} <|> {← fmtExpr ctx 28 rhsE}"

    if (fnName == ``LE.le || fnName == ``Nat.ble) && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≤ {← fmtExpr ctx 45 exp[1]!}"

    if (fnName == ``LT.lt || fnName == ``Nat.blt) && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} < {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``GE.ge && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≥ {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``GT.gt && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} > {← fmtExpr ctx 45 exp[1]!}"

    if (fnName == ``Membership.mem || fnName == ``List.contains) && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[1]!} ∈ {← fmtExpr ctx 45 exp[0]!}"

    if fnName == ``List.elem && exp.size == 2 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ∈ {← fmtExpr ctx 45 exp[1]!}"

    if fnName == ``List.isEmpty && exp.size == 1 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} = []"

    if fnName == ``Option.isSome && exp.size == 1 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} ≠ none"

    if fnName == ``Option.isNone && exp.size == 1 then
      return wrapPrec prec 40 s!"{← fmtExpr ctx 45 exp[0]!} = none"

    if (fnName == ``List.all || fnName == ``List.allM || fnName == ``Option.all) && exp.size == 2 then
      let firstIsFn := (← whnf (← inferType exp[0]!)).isForall
      let (coll, pred) := if firstIsFn then (exp[1]!, exp[0]!) else (exp[0]!, exp[1]!)
      return ← fmtQuantLam ctx prec "∀" coll pred

    if (fnName == ``List.any || fnName == ``List.anyM || fnName == ``Option.any) && exp.size == 2 then
      let firstIsFn := (← whnf (← inferType exp[0]!)).isForall
      let (coll, pred) := if firstIsFn then (exp[1]!, exp[0]!) else (exp[0]!, exp[1]!)
      return ← fmtQuantLam ctx prec "∃" coll pred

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

    -- 3. Numeric literals, arithmetic & conditionals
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

    if (fnName == ``ite || fnName == ``cond) && exp.size == 3 then
      return ← fmtBoolIf ctx prec exp[0]! exp[1]! exp[2]!

    -- 4. Lists, tuples, options, indexing, builtin labels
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

    if fnName == ``Verification.LabelStore.Labels.undef then return "undefined"
    if fnName == ``Verification.LabelStore.Labels.nul then return "null"
    if fnName == ``Verification.LabelStore.Labels.tru then return "true"
    if fnName == ``Verification.LabelStore.Labels.fls then return "false"

    if fnName == ``GetElem?.getElem? && exp.size == 2 then
      return wrapPrec prec 85 s!"{← fmtExpr ctx 85 exp[0]!}[{← fmtExpr ctx 0 exp[1]!}]?"

    -- 5. Exhaustive `Tm` & `Clause` constructors
    if let some s ← fmtTm ctx prec fnName exp then return s
    if let some s ← fmtClause ctx fnName exp then return s

    -- 6. Structure constructors (`⟨a, b, ...⟩`)
    if fnName.getString! == "mk" && Lean.isStructure env fnName.getPrefix && !exp.isEmpty then
      let strs ← exp.mapM (fmtExpr ctx 0)
      return s!"⟨{", ".intercalate strs.toList}⟩"

    -- 7. Common `List.*` & `Option.*` methods
    if fnName == ``List.length && exp.size == 1 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.length"
    if fnName == ``List.head? && exp.size == 1 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.head?"
    if fnName == ``List.lookup && exp.size == 2 then
      return s!"{← fmtExpr ctx 85 exp[1]!}.lookup({← fmtExpr ctx 0 exp[0]!})"
    if fnName == ``List.foldl && exp.size == 3 then
      return s!"{← fmtExpr ctx 85 exp[2]!}.foldl({← fmtExpr ctx 0 exp[0]!}, {← fmtExpr ctx 0 exp[1]!})"
    if (fnName == ``List.map || fnName == ``List.take || fnName == ``List.drop ||
        fnName == ``List.filter || fnName == ``List.filterMap || fnName == ``List.flatMap ||
        fnName == ``List.find? || fnName == ``Option.map || fnName == ``Option.bind) && exp.size == 2 then
      let firstIsFn := (← whnf (← inferType exp[0]!)).isForall
      let (recv, arg) := if firstIsFn || fnName == ``List.take || fnName == ``List.drop then (exp[1]!, exp[0]!) else (exp[0]!, exp[1]!)
      return s!"{← fmtExpr ctx 85 recv}.{fnName.getString!}({← fmtExpr ctx 0 arg})"
    if fnName == ``List.set && exp.size == 3 then
      return s!"{← fmtExpr ctx 85 exp[0]!}.set({← fmtExpr ctx 0 exp[1]!}, {← fmtExpr ctx 0 exp[2]!})"
    if fnName == ``List.zipIdx && exp.size >= 1 then
      let base := s!"{← fmtExpr ctx 85 exp[0]!}.zipIdx"
      if exp.size >= 2 then
        let startStr ← fmtExpr ctx 0 exp[1]!
        if startStr != "0" then return s!"{base}({startStr})"
      return base

    -- 8. Structural `G`-indexed, store-indexed, and `R`-indexed predicate formatting
    if !exp.isEmpty then
      let mut graphSub? : Option String := none
      let mut hasRel := false
      let mut droppedStore := false
      let mut kept : Array Expr := #[]
      for a in exp do
        let aC := a.consumeMData
        let mut consumed := false
        if graphSub?.isNone then
          if ← isNormalGraphExpr aC then
            graphSub? := some (← fmtGraphSub aC)
            consumed := true
        if !consumed then
          if ← isStoreExpr aC then
            droppedStore := true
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
        if kept.isEmpty then return s!"{fnName.getString!}{subFmt}"
        let kStrs ← kept.mapM (fmtExpr ctx 0)
        return s!"{fnName.getString!}{subFmt}({", ".intercalate kStrs.toList})"
      if hasRel then
        if kept.isEmpty then return s!"{fnName.getString!}_R"
        let kStrs ← kept.mapM (fmtExpr ctx 0)
        return s!"{fnName.getString!}_R({", ".intercalate kStrs.toList})"
      if droppedStore then
        if kept.isEmpty then return fnName.getString!
        let kStrs ← kept.mapM (fmtExpr ctx 0)
        return s!"{fnName.getString!}({", ".intercalate kStrs.toList})"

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

open Meta in
/-- Split top-level Boolean/propositional conjunctions into separate premises
for an inference rule's numerator. -/
private meta partial def splitConjuncts (e : Expr) : MetaM (List Expr) := do
  let e ← unwrapPure e
  if let some e' ← unfoldMatcherApp? e then
    return ← splitConjuncts e'
  match e.getAppFn.constName? with
  | some ``Bool.and | some ``And | some ``andM =>
    let exp ← explicitArgsOf e.getAppFn e.getAppArgs
    if exp.size == 2 then
      return (← splitConjuncts exp[0]!) ++ (← splitConjuncts exp[1]!)
  | some ``cond =>
    let exp ← explicitArgsOf e.getAppFn e.getAppArgs
    if exp.size == 3 && (← isBoolLit exp[2]! false) then
      return (← splitConjuncts exp[0]!) ++ (← splitConjuncts exp[1]!)
  | _ => pure ()
  return [e]

open Elab Term Meta in
/-- Extract per-constructor `(premises, conclusion)` directly from an `@[expose]`
dispatcher function `dispName` that pattern-matches on `indName`. -/
private meta def extractDispatcherArms (indName dispName : Name) :
    MetaM (Std.HashMap Name (Array String × String)) := do
  let env ← getEnv
  let ConstantInfo.inductInfo indVal ← getConstInfo indName
    | throwError "{indName} is not an inductive declaration"
  let ConstantInfo.defnInfo dispVal ← getConstInfo dispName
    | throwError "{dispName} is not an @[expose] definition"
  lambdaTelescope dispVal.value fun fvars body => do
    let mut ctx : FmtCtx := { usedNames := collectCalledFnShortNames env body }
    let mut discFv? : Option FVarId := none
    let mut conclArgs : Array String := #[]
    for fv in fvars do
      let d ← fv.fvarId!.getDecl
      let ty ← whnf d.type
      if ty.isSort && d.userName.eraseMacroScopes == `ι then
        ctx := { ctx with tyParam? := some fv.fvarId! }
      else if ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph then
        ctx := { ctx with graphVar? := some fv.fvarId! }
      else if ← isStoreType d.type then
        ctx := { ctx with storeVar? := some fv.fvarId! }
      else if ← isSubRelType d.type then
        ctx := { ctx with relVar? := some fv.fvarId! }
      else if ty.getAppFn.constName? == some indName then
        discFv? := some fv.fvarId!
      else if d.binderInfo.isExplicit then
        let raw :=
          if d.userName.isAnonymous || d.userName.hasMacroScopes then "x"
          else d.userName.eraseMacroScopes.toString
        let (ctxNext, nm) := ctx.bindVar fv.fvarId! raw
        ctx := ctxNext
        conclArgs := conclArgs.push nm
    let some discFv := discFv?
      | throwError "extractDispatcherArms ({dispName}): no parameter of type {indName}"
    let rec findElim : Nat → Expr → MetaM (Option (Name × Array Expr))
      | 0, _ => return none
      | fuel + 1, cur => do
        let cur := cur.consumeMData
        if let some head := cur.getAppFn.constName? then
          if head == indName ++ `casesOn || head == indName ++ `rec then
            return some (head, cur.getAppArgs)
        if let some cur' ← unfoldMatcherApp? cur then
          return ← findElim fuel cur'
        return none
    let some (elimName, cArgs) ← findElim 6 body
      | throwError "extractDispatcherArms ({dispName}): body head {body.getAppFn} does not dispatch on {indName}.casesOn or {indName}.rec"
    let some (_, scrut, minors) ← normalizeElim elimName cArgs
      | throwError "extractDispatcherArms ({dispName}): failed to normalize eliminator {elimName}"
    if scrut.consumeMData.fvarId? != some discFv then
      throwError "extractDispatcherArms ({dispName}): eliminator scrutinee is not the {indName} parameter"
    if minors.size < indVal.ctors.length then
      throwError "extractDispatcherArms ({dispName}): incomplete eliminator arms for {indName}"
    let dispShort := dispName.getString!
    let graphSub := if ctx.graphVar?.isSome then "_G" else ""
    let mut out : Std.HashMap Name (Array String × String) := {}
    for h : i in [:indVal.ctors.length] do
      let ctorName := indVal.ctors[i]
      let minor := minors[i]!
      let prems : Array String ←
        if ← isBoolLit minor true then
          pure #[]
        else
          let conjuncts ← splitConjuncts minor
          pure (← conjuncts.mapM (fmtExpr ctx 0)).toArray
      let allArgs := conclArgs.push ctorName.getString!
      let concl := s!"{dispShort}{graphSub}({", ".intercalate allArgs.toList})"
      out := out.insert ctorName (prems, concl)
    return out

open Elab Term Meta in
/-- Extract `(premises, conclusion)` directly from a standalone `@[expose]`
`Bool`-valued guard predicate (used when each constructor of an ordered policy
inductive has its own dedicated guard helper with constructor-specific inputs). -/
private meta def extractPredicateRule (predName : Name) : MetaM (Array String × String) := do
  let env ← getEnv
  let ConstantInfo.defnInfo dVal ← getConstInfo predName
    | throwError "extractPredicateRule: {predName} is not an @[expose] definition"
  lambdaTelescope dVal.value fun fvars body => do
    let mut ctx : FmtCtx := { usedNames := collectCalledFnShortNames env body }
    let mut conclArgs : Array String := #[]
    for fv in fvars do
      let d ← fv.fvarId!.getDecl
      let ty ← whnf d.type
      if ty.isSort && d.userName.eraseMacroScopes == `ι then
        ctx := { ctx with tyParam? := some fv.fvarId! }
      else if ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph then
        ctx := { ctx with graphVar? := some fv.fvarId! }
      else if ← isStoreType d.type then
        ctx := { ctx with storeVar? := some fv.fvarId! }
      else if ← isSubRelType d.type then
        ctx := { ctx with relVar? := some fv.fvarId! }
      else if d.binderInfo.isExplicit then
        let raw :=
          if d.userName.isAnonymous || d.userName.hasMacroScopes then "x"
          else d.userName.eraseMacroScopes.toString
        let (ctxNext, nm) := ctx.bindVar fv.fvarId! raw
        ctx := ctxNext
        conclArgs := conclArgs.push nm
    let prems : Array String ←
      if ← isBoolLit body true then
        pure #[]
      else
        let conjuncts ← splitConjuncts body
        pure (← conjuncts.mapM (fmtExpr ctx 0)).toArray
    let graphSub := if ctx.graphVar?.isSome then "_G" else ""
    let concl := s!"{predName.getString!}{graphSub}({", ".intercalate conclArgs.toList})"
    return (prems, concl)

open Elab Term Meta in
/-- Extract an ordered executable policy inductive (`indName`) in the exact
execution order stated by `orderDefName`. Enforces at compile time that:
1. `orderDefName` is a ground list forming a bijection with `indName`'s
   constructors (no missing, unknown, or duplicate constructors),
2. every constructor carries a non-empty `/-- ... -/` docstring,
3. every constructor is mapped in `implLinks` to one or more real Lean
   declarations present in the kernel environment (`env.contains`), and
4. when `dispatcher? = some dispName` (or `predicates` maps a constructor to
   its `@[expose]` guard predicate), extracts each constructor's exact formal
   premises and conclusion from the kernel `Expr` body. -/
private meta def extractOrderedPolicyJson
    (groupId groupTitle trustNote : String)
    (indName orderDefName : Name)
    (implLinks : List (Name × List Name))
    (dispatcher? : Option Name := none)
    (predicates : List (Name × Name) := []) : MetaM (Array Json) := do
  let env ← getEnv
  let ConstantInfo.inductInfo indVal ← getConstInfo indName
    | throwError "{indName} is not an inductive declaration"
  let ConstantInfo.defnInfo orderVal ← getConstInfo orderDefName
    | throwError "{orderDefName} is not a definition"
  let some rawElems := collectListElems orderVal.value
    | throwError "{orderDefName} must be a ground List literal of {indName} constructors (did you mark it @[expose]?)"
  let ctorSet : Std.HashSet Name := indVal.ctors.foldl (fun s n => s.insert n) {}
  let mut orderedCtors : Array Name := #[]
  let mut seenOrder : Std.HashSet Name := {}
  for elem in rawElems do
    let some cName := elem.consumeMData.constName?
      | throwError "{orderDefName}: list element is not a constructor constant of {indName}"
    if !ctorSet.contains cName then
      throwError "{orderDefName}: {cName} is not a constructor of {indName}"
    if seenOrder.contains cName then
      throwError "{orderDefName}: duplicate constructor {cName}"
    seenOrder := seenOrder.insert cName
    orderedCtors := orderedCtors.push cName
  for ctor in indVal.ctors do
    if !seenOrder.contains ctor then
      throwError "{orderDefName}: missing constructor {ctor} of {indName}"

  let mut implMap : Std.HashMap Name (List Name) := {}
  for (ctor, helpers) in implLinks do
    if !ctorSet.contains ctor then
      throwError "extractOrderedPolicyJson ({indName}): unknown constructor {ctor}"
    if implMap.contains ctor then
      throwError "extractOrderedPolicyJson ({indName}): duplicate implementation link for {ctor}"
    if helpers.isEmpty then
      throwError "extractOrderedPolicyJson ({indName}): {ctor} must name at least one implementation declaration"
    for h in helpers do
      if !env.contains h then
        throwError "extractOrderedPolicyJson ({indName}): unknown implementation declaration {h} for {ctor}"
    implMap := implMap.insert ctor helpers
  for ctor in indVal.ctors do
    if !implMap.contains ctor then
      throwError "extractOrderedPolicyJson ({indName}): missing implementation link for {ctor}"

  let mut formalArms ← match dispatcher? with
    | some dispName => extractDispatcherArms indName dispName
    | none => pure {}
  let mut predNameMap : Std.HashMap Name Name := {}
  for (ctor, predName) in predicates do
    if !ctorSet.contains ctor then
      throwError "extractOrderedPolicyJson ({indName}): unknown predicate constructor {ctor}"
    let rule ← extractPredicateRule predName
    formalArms := formalArms.insert ctor rule
    predNameMap := predNameMap.insert ctor predName

  let fileDocs ← readInductiveDocs env indName
  let mut entries : Array Json := #[]
  for h : idx in [:orderedCtors.size] do
    let ctorName := orderedCtors[idx]
    let shortName := ctorName.getString!
    let doc := match ← findDocString? env ctorName with
      | some d => d.trimAscii.toString
      | none => fileDocs.getD shortName ""
    if doc.isEmpty then
      throwError "extractOrderedPolicyJson ({indName}): constructor {ctorName} is missing a /-- ... -/ docstring"
    let helpers := implMap.getD ctorName []
    let (premises, conclusion) := formalArms.getD ctorName (#[], "")
    let dispStr :=
      match predNameMap.get? ctorName <|> dispatcher? with
      | some n => n.toString
      | none => ""
    entries := entries.push (Json.mkObj [
      ("family", toJson "overload"),
      ("group", toJson groupId),
      ("groupTitle", toJson groupTitle),
      ("inductive", toJson indName.toString),
      ("orderDef", toJson orderDefName.toString),
      ("dispatcher", toJson dispStr),
      ("rank", toJson (idx + 1)),
      ("name", toJson shortName),
      ("declaration", toJson ctorName.toString),
      ("trust", toJson trustNote),
      ("implementations", Json.arr (helpers.map fun n => toJson n.toString).toArray),
      ("premises", Json.arr (premises.map toJson)),
      ("conclusion", toJson conclusion),
      ("doc", toJson doc)
    ])
  return entries

open Elab Term Meta in
/-- Format a structurally recursive (`brecOn`) function from its kernel
equational lemmas (`getEqnsFor?`), collapsing shared default equations into a
wildcard arm `| _ => dflt`. -/
private meta def fmtBrecOnFromEqns (baseCtx : FmtCtx) (fnName : Name) (scrutName : String) : MetaM (Option String) := do
  let env ← getEnv
  let some eqns ← getEqnsFor? fnName | return none
  let mut arms : Array (String × String × Bool) := #[]
  for eqName in eqns do
    let info ← getConstInfo eqName
    let arm? ← forallTelescope info.type fun fvars eqBody => do
      let eqBody := eqBody.consumeMData
      if eqBody.getAppFn.constName? != some ``Eq then return none
      let eqExp ← explicitArgsOf eqBody.getAppFn eqBody.getAppArgs
      if eqExp.size != 2 then return none
      let lhs := eqExp[0]!.consumeMData
      let rhs := eqExp[1]!.consumeMData
      let lhsExp ← explicitArgsOf lhs.getAppFn lhs.getAppArgs
      if lhsExp.isEmpty then return none
      let patExpr := lhsExp.back!
      -- Replace pattern variables not referenced in `rhs` with `_`, and ignore proof hyps.
      let mut ctx : FmtCtx := {
        usedNames := (collectCalledFnShortNames env rhs).fold (fun s nm => s.insert nm) baseCtx.usedNames
      }
      let mut usesVar := false
      for fv in fvars do
        let d ← fv.fvarId!.getDecl
        if ← isProp d.type then continue
        let ty ← whnf d.type
        if ty.isSort && d.userName.eraseMacroScopes == `ι then
          ctx := { ctx with tyParam? := some fv.fvarId! }
        else if ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph then
          ctx := { ctx with graphVar? := some fv.fvarId! }
        else if ← isStoreType d.type then
          ctx := { ctx with storeVar? := some fv.fvarId! }
        else if ← isSubRelType d.type then
          ctx := { ctx with relVar? := some fv.fvarId! }
        else if rhs.containsFVar fv.fvarId! then
          usesVar := true
          let (cNext, _) := ctx.bindVar fv.fvarId! d.userName.eraseMacroScopes.toString
          ctx := cNext
        else
          ctx := { ctx with rename := ctx.rename.insert fv.fvarId! "_" }
      let patStr ←
        if patExpr.isFVar && !usesVar then pure "_"
        else fmtExpr ctx 0 patExpr
      let rhsStr ← fmtExpr { ctx with inMatchArm := true } 0 rhs
      return some (patStr, rhsStr, usesVar)
    if let some arm := arm? then
      arms := arms.push arm
  if arms.isEmpty then return none
  let mut freq : Std.HashMap String Nat := {}
  for (_, rhs, used) in arms do
    if !used then
      freq := freq.insert rhs ((freq.getD rhs 0) + 1)
  let mut dfltRhs? : Option String := none
  let mut bestCnt : Nat := 1
  for (rhs, cnt) in freq.toList do
    if cnt > bestCnt then
      bestCnt := cnt
      dfltRhs? := some rhs
  if let some dflt := dfltRhs? then
    let nonDefault := arms.filter fun (pat, rhs, used) => pat != "_" && (used || rhs != dflt)
    let armStrs := nonDefault.map (fun (pat, rhs, _) => s!"| {pat} => {rhs}") |>.push s!"| _ => {dflt}"
    return some s!"match {scrutName} with {" ".intercalate armStrs.toList}"
  let armStrs := arms.map fun (pat, rhs, _) => s!"| {pat} => {rhs}"
  return some s!"match {scrutName} with {" ".intercalate armStrs.toList}"

open Elab Term Meta in
/-- Extract a defining equation `lhs ≜ rhs` (or constant `name = value`)
directly from an `@[expose]` Lean definition's kernel `Expr` body. Fails at
compile time if the declaration is missing, not `@[expose]`, or lacks a
docstring. -/
private meta def extractHelperEqJson (groupId : String) (fnName : Name) : MetaM Json := do
  let env ← getEnv
  let ConstantInfo.defnInfo dVal ← getConstInfo fnName
    | throwError "extractHelperEqJson: {fnName} is not an @[expose] definition"
  let doc ← match ← findDocString? env fnName with
    | some d => pure d.trimAscii.toString
    | none => readDefDoc env fnName
  if doc.isEmpty then
    throwError "extractHelperEqJson: {fnName} is missing a /-- ... -/ docstring"
  let (lhs, rhs, isConst) ← lambdaTelescope dVal.value fun fvars body => do
    let mut ctx : FmtCtx := { usedNames := collectCalledFnShortNames env body }
    let mut paramNames : Array String := #[]
    for fv in fvars do
      let d ← fv.fvarId!.getDecl
      let ty ← whnf d.type
      if ty.isSort && d.userName.eraseMacroScopes == `ι then
        ctx := { ctx with tyParam? := some fv.fvarId! }
      else if ty.getAppFn.constName? == some ``Verification.PositiveGraphs.NormalGraph then
        ctx := { ctx with graphVar? := some fv.fvarId! }
      else if ← isStoreType d.type then
        ctx := { ctx with storeVar? := some fv.fvarId! }
      else if ← isSubRelType d.type then
        ctx := { ctx with relVar? := some fv.fvarId! }
      else if d.binderInfo.isExplicit then
        let raw :=
          if d.userName.isAnonymous || d.userName.hasMacroScopes then "x"
          else d.userName.eraseMacroScopes.toString
        let (ctxNext, pName) := ctx.bindVar fv.fvarId! raw
        ctx := ctxNext
        paramNames := paramNames.push pName
    let short := fnName.getString!
    let graphSub := if ctx.graphVar?.isSome then "_G" else ""
    let rhsStr ←
      if body.consumeMData.getAppFn.constName?.any (·.getString! == "brecOn") then
        match ← fmtBrecOnFromEqns ctx fnName (paramNames.back?.getD "x") with
        | some s => pure s
        | none => fmtExpr ctx 0 body
      else
        fmtExpr ctx 0 body
    if paramNames.isEmpty then
      pure (s!"{short}{graphSub}", rhsStr, true)
    else
      pure (s!"{short}{graphSub}({", ".intercalate paramNames.toList})", rhsStr, false)
  return Json.mkObj [
    ("group", toJson groupId),
    ("name", toJson fnName.getString!),
    ("declaration", toJson fnName.toString),
    ("lhs", toJson lhs),
    ("rhs", toJson rhs),
    ("isConst", toJson isConst),
    ("doc", toJson doc)
  ]

/-- Compile-time check and pre-serialization of all five inductive rule
families, the non-1:1 `Rule ↔ HasTyWith` certificate-link table, and all
ordered overload-selection and binder-matching policy inductives together with
their kernel-extracted formal rules and helper equations into a single JSON
string fragment. -/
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

    let synthTrust := "untrusted proposal (checked by SinglePass)"
    let lowerTrust := "lowering selection (checked by SinglePass)"
    let generalArrayTriggers ← extractOrderedPolicyJson
      "general-array-triggers" "General-array context triggers" synthTrust
      ``Verification.SourceElaboration.Synthesis.GeneralArrayTrigger
      ``Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.order [
        (``Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.expectedMutableArray,
          [``Verification.SourceElaboration.Synthesis.matchesGeneralArrayTrigger,
           ``Verification.SourceElaboration.Synthesis.isGeneralArrayCall,
           ``Verification.SourceElaboration.Synthesis.expectsMutableGeneralArray,
           ``Verification.SourceElaboration.Synthesis.hasRequiredTupleArm]),
        (``Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.coalesceOrConditional,
          [``Verification.SourceElaboration.Synthesis.matchesGeneralArrayTrigger,
           ``Verification.SourceElaboration.Synthesis.isGeneralArrayCall,
           ``Verification.SourceElaboration.Synthesis.generalTargetSpans,
           ``Verification.SourceElaboration.Synthesis.exprAt]),
        (``Verification.SourceElaboration.Synthesis.GeneralArrayTrigger.nonReadOnlyBinding,
          [``Verification.SourceElaboration.Synthesis.matchesGeneralArrayTrigger,
           ``Verification.SourceElaboration.Synthesis.isGeneralArrayCall,
           ``Verification.SourceElaboration.Synthesis.readsOnlyStmts,
           ``Verification.SourceElaboration.Synthesis.arrayReadingMembers,
           ``Verification.SourceElaboration.Synthesis.stmt])
      ] (dispatcher? := some ``Verification.SourceElaboration.Synthesis.matchesGeneralArrayTrigger)
    let candidateStages ← extractOrderedPolicyJson
      "candidate-stages" "Overload candidate preparation stages" synthTrust
      ``Verification.SourceElaboration.Synthesis.OverloadCandidateStage
      ``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.order [
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.generalArrayFilter,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.generalArrayCallee,
           ``Verification.SourceElaboration.Synthesis.generalArrayOverloads,
           ``Verification.SourceElaboration.Synthesis.hasRequiredResult]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.callableUnionMerge,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.armsCall,
           ``Verification.SourceElaboration.Synthesis.armsCallee]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.arityAndVariadic,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.fitsArity,
           ``Verification.SourceElaboration.Synthesis.expandVariadicCandidate,
           ``Verification.SourceElaboration.Synthesis.omissible]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.singleCandidateContextualFit,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.isLiteralLabel,
           ``Verification.SourceElaboration.Synthesis.tupleActual,
           ``Verification.SourceElaboration.Synthesis.holedActuals,
           ``Verification.SourceElaboration.Synthesis.holedActualsDepth,
           ``Verification.SourceElaboration.Synthesis.fit]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.receiverFilter,
          [``Verification.SourceElaboration.Synthesis.applyCall]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.guardPromiseOrder,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.promisesOfActuals]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.multiOverloadCallbackProbe,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.callableSigsOf,
           ``Verification.SourceElaboration.Synthesis.widestOf,
           ``Verification.SourceElaboration.Synthesis.methodBinders,
           ``Verification.SourceElaboration.Synthesis.walkLambda]),
        (``Verification.SourceElaboration.Synthesis.OverloadCandidateStage.multiOverloadLiteralFit,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.isLiteralDisambiguationArg,
           ``Verification.SourceElaboration.Synthesis.fit])
      ]
    let overloadTiers ← extractOrderedPolicyJson
      "overload-tiers" "Overload ranking tiers" synthTrust
      ``Verification.SourceElaboration.Synthesis.OverloadTier
      ``Verification.SourceElaboration.Synthesis.OverloadTier.order [
        (``Verification.SourceElaboration.Synthesis.OverloadTier.fullMatch,
          [``Verification.SourceElaboration.Synthesis.matchesOverloadTier,
           ``Verification.SourceElaboration.Synthesis.hiddenBinders,
           ``Verification.SourceElaboration.Synthesis.mentionsBinder,
           ``Verification.SourceElaboration.Synthesis.upperOnlyBinders,
           ``Verification.SourceElaboration.Synthesis.boundsAndActualsSatisfied,
           ``Verification.SourceElaboration.Synthesis.allMentionedBindersBound,
           ``Verification.SourceElaboration.Synthesis.callbacksAdmitted]),
        (``Verification.SourceElaboration.Synthesis.OverloadTier.actualsAndPromises,
          [``Verification.SourceElaboration.Synthesis.matchesOverloadTier,
           ``Verification.SourceElaboration.Synthesis.boundsAndActualsSatisfied,
           ``Verification.SourceElaboration.Synthesis.callbacksPromiseMatch]),
        (``Verification.SourceElaboration.Synthesis.OverloadTier.actualsOnly,
          [``Verification.SourceElaboration.Synthesis.matchesOverloadTier,
           ``Verification.SourceElaboration.Synthesis.boundsAndActualsSatisfied]),
        (``Verification.SourceElaboration.Synthesis.OverloadTier.firstArity,
          [``Verification.SourceElaboration.Synthesis.matchesOverloadTier,
           ``Verification.SourceElaboration.Synthesis.applyCall])
      ] (dispatcher? := some ``Verification.SourceElaboration.Synthesis.matchesOverloadTier)
    let binderRules ← extractOrderedPolicyJson
      "binder-matching" "Structural binder matching rules" synthTrust
      ``Verification.SourceElaboration.Synthesis.BinderMatchRule
      ``Verification.SourceElaboration.Synthesis.BinderMatchRule.order [
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.bareBinder,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.matchBinderFuel,
           ``Verification.SourceElaboration.Synthesis.isBinder]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.unionElimination,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.orderUnionArms]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.headApplication,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.sameHeadArgPairs]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.arraySpine,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.spineTargetPositions,
           ``Verification.SourceElaboration.Synthesis.elementAt]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.constructorTarget,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.ctorMatchPairs]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.dictionaryIndex,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.dictValueTarget,
           ``Verification.SourceElaboration.Synthesis.elementAt]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.recordAndMethod,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.pickMethodOverload,
           ``Verification.SourceElaboration.Synthesis.readField,
           ``Verification.SourceElaboration.Synthesis.memberFor]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.callableTarget,
          [``Verification.SourceElaboration.Synthesis.matchBinder,
           ``Verification.SourceElaboration.Synthesis.pickCallableTargetSig,
           ``Verification.SourceElaboration.Synthesis.pickCallableActualSig]),
        (``Verification.SourceElaboration.Synthesis.BinderMatchRule.perLabelFallback,
          [``Verification.SourceElaboration.Synthesis.matchBinder])
      ]
    let binderSolving ← extractOrderedPolicyJson
      "binder-solving" "Post-selection binder-solving phases" synthTrust
      ``Verification.SourceElaboration.Synthesis.BinderSolvePhase
      ``Verification.SourceElaboration.Synthesis.BinderSolvePhase.order [
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.receiverAndActuals,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.skipsBindFrom]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.contextualHint,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.narrowHintToHead]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.callbacksAndActuals,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.methodBinders,
           ``Verification.SourceElaboration.Synthesis.upperOnlyBinders,
           ``Verification.SourceElaboration.Synthesis.walkLambda]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.missingDictIndex,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.hasMissingDictIndex]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.primitiveWidening,
          [``Verification.SourceElaboration.Synthesis.widenActualBinders,
           ``Verification.SourceElaboration.Synthesis.canWidenBinder]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.resolutionCertificates,
          [``Verification.SourceElaboration.Synthesis.applyCall]),
        (``Verification.SourceElaboration.Synthesis.BinderSolvePhase.unmentionedAndFallback,
          [``Verification.SourceElaboration.Synthesis.applyCall,
           ``Verification.SourceElaboration.Synthesis.mentionsBinder,
           ``Verification.SourceElaboration.Synthesis.matchesBinderFallback])
      ]
    let binderFallbacks ← extractOrderedPolicyJson
      "binder-fallbacks" "Unbound binder fallback rules" synthTrust
      ``Verification.SourceElaboration.Synthesis.BinderFallback
      ``Verification.SourceElaboration.Synthesis.BinderFallback.order [
        (``Verification.SourceElaboration.Synthesis.BinderFallback.fromHint,
          [``Verification.SourceElaboration.Synthesis.matchesBinderFallback,
           ``Verification.SourceElaboration.Synthesis.applyCall]),
        (``Verification.SourceElaboration.Synthesis.BinderFallback.fromDefault,
          [``Verification.SourceElaboration.Synthesis.matchesBinderFallback,
           ``Verification.SourceElaboration.Synthesis.isClosedUnder]),
        (``Verification.SourceElaboration.Synthesis.BinderFallback.fromBound,
          [``Verification.SourceElaboration.Synthesis.matchesBinderFallback,
           ``Verification.SourceElaboration.Synthesis.isClosedUnder]),
        (``Verification.SourceElaboration.Synthesis.BinderFallback.defaultUnknown,
          [``Verification.SourceElaboration.Synthesis.matchesBinderFallback,
           ``Verification.SourceElaboration.Synthesis.applyCall])
      ] (dispatcher? := some ``Verification.SourceElaboration.Synthesis.matchesBinderFallback)
    let resultRefinements ← extractOrderedPolicyJson
      "result-refinements" "Post-selection call result refinements" synthTrust
      ``Verification.SourceElaboration.Synthesis.CallResultRefinement
      ``Verification.SourceElaboration.Synthesis.CallResultRefinement.order [
        (``Verification.SourceElaboration.Synthesis.CallResultRefinement.freshArrayContext,
          [``Verification.SourceElaboration.Synthesis.canRefineFreshArray,
           ``Verification.SourceElaboration.Synthesis.freshAt,
           ``Verification.SourceElaboration.Synthesis.applyCall]),
        (``Verification.SourceElaboration.Synthesis.CallResultRefinement.definedOverloadResult,
          [``Verification.SourceElaboration.Synthesis.canRefineDefinedResult,
           ``Verification.SourceElaboration.Synthesis.applyCall])
      ] (predicates := [
        (``Verification.SourceElaboration.Synthesis.CallResultRefinement.freshArrayContext,
          ``Verification.SourceElaboration.Synthesis.canRefineFreshArray),
        (``Verification.SourceElaboration.Synthesis.CallResultRefinement.definedOverloadResult,
          ``Verification.SourceElaboration.Synthesis.canRefineDefinedResult)
      ])
    let retryStages ← extractOrderedPolicyJson
      "retry-stages" "Misfit and alternate-overload retry stages" synthTrust
      ``Verification.SourceElaboration.Synthesis.OverloadRetryStage
      ``Verification.SourceElaboration.Synthesis.OverloadRetryStage.order [
        (``Verification.SourceElaboration.Synthesis.OverloadRetryStage.primaryMisfit,
          [``Verification.SourceElaboration.Synthesis.primaryMisfitAdmitted,
           ``Verification.SourceElaboration.Synthesis.exprCall]),
        (``Verification.SourceElaboration.Synthesis.OverloadRetryStage.alternateOverload,
          [``Verification.SourceElaboration.Synthesis.alternateOverloadAdmitted,
           ``Verification.SourceElaboration.Synthesis.alternateMisfitLists,
           ``Verification.SourceElaboration.Synthesis.exprCall])
      ] (predicates := [
        (``Verification.SourceElaboration.Synthesis.OverloadRetryStage.primaryMisfit,
          ``Verification.SourceElaboration.Synthesis.primaryMisfitAdmitted),
        (``Verification.SourceElaboration.Synthesis.OverloadRetryStage.alternateOverload,
          ``Verification.SourceElaboration.Synthesis.alternateOverloadAdmitted)
      ])
    let loweringArity ← extractOrderedPolicyJson
      "lowering-arity" "Lowering signature arity buckets" lowerTrust
      ``Verification.SourceElaboration.ArityBucket
      ``Verification.SourceElaboration.ArityBucket.order [
        (``Verification.SourceElaboration.ArityBucket.exactArity,
          [``Verification.SourceElaboration.inArityBucket,
           ``Verification.SourceElaboration.selectSignature]),
        (``Verification.SourceElaboration.ArityBucket.omittedTrailing,
          [``Verification.SourceElaboration.inArityBucket,
           ``Verification.SourceElaboration.admitsUndefined,
           ``Verification.SourceElaboration.selectSignature])
      ] (dispatcher? := some ``Verification.SourceElaboration.inArityBucket)
    let loweringPref ← extractOrderedPolicyJson
      "lowering-preference" "Lowering signature preference tiers" lowerTrust
      ``Verification.SourceElaboration.SignaturePreference
      ``Verification.SourceElaboration.SignaturePreference.order [
        (``Verification.SourceElaboration.SignaturePreference.coversAndReceives,
          [``Verification.SourceElaboration.matchesSignaturePreference,
           ``Verification.SourceElaboration.actualsCovered,
           ``Verification.SourceElaboration.receiverCovered,
           ``Verification.SourceElaboration.selectSignature]),
        (``Verification.SourceElaboration.SignaturePreference.coversActuals,
          [``Verification.SourceElaboration.matchesSignaturePreference,
           ``Verification.SourceElaboration.actualsCovered,
           ``Verification.SourceElaboration.selectSignature]),
        (``Verification.SourceElaboration.SignaturePreference.matchesReceiver,
          [``Verification.SourceElaboration.matchesSignaturePreference,
           ``Verification.SourceElaboration.receiverCovered,
           ``Verification.SourceElaboration.selectSignature]),
        (``Verification.SourceElaboration.SignaturePreference.firstCompatible,
          [``Verification.SourceElaboration.matchesSignaturePreference,
           ``Verification.SourceElaboration.selectSignature])
      ] (dispatcher? := some ``Verification.SourceElaboration.matchesSignaturePreference)
    let overload : Array Json :=
      generalArrayTriggers ++ candidateStages ++ overloadTiers ++ binderRules ++
      binderSolving ++ binderFallbacks ++ resultRefinements ++ retryStages ++
      loweringArity ++ loweringPref

    let helperSpec : List (String × Name) := [
      -- general-array-triggers
      ("general-array-triggers", ``Verification.SourceElaboration.Synthesis.hasRequiredTupleArm),
      ("general-array-triggers", ``Verification.SourceElaboration.Synthesis.expectsMutableGeneralArray),
      ("general-array-triggers", ``Verification.SourceElaboration.Synthesis.generalTargetSpans),
      ("general-array-triggers", ``Verification.SourceElaboration.Synthesis.arrayReadingMembers),
      -- candidate-stages
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.hasRequiredResult),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.generalArrayOverloads),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.omissible),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.fitsArity),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.expandVariadicCandidate),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.isLiteralLabel),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.holedActualsDepth),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.promisesOfActuals),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.callableSigsOf),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.widestOf),
      ("candidate-stages", ``Verification.SourceElaboration.Synthesis.isLiteralDisambiguationArg),
      -- overload-tiers
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.hiddenBinders),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.mentionsBinder),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.upperOnlyBinders),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.boundsAndActualsSatisfied),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.callbacksPromiseMatch),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.allMentionedBindersBound),
      ("overload-tiers", ``Verification.SourceElaboration.Synthesis.callbacksAdmitted),
      -- binder-matching
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.matchBinderFuel),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.isBinder),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.orderUnionArms),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.sameHeadArgPairs),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.spineTargetPositions),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.ctorMatchPairs),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.dictValueTarget),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.pickMethodOverload),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.pickCallableTargetSig),
      ("binder-matching", ``Verification.SourceElaboration.Synthesis.pickCallableActualSig),
      -- binder-solving
      ("binder-solving", ``Verification.SourceElaboration.Synthesis.skipsBindFrom),
      ("binder-solving", ``Verification.SourceElaboration.Synthesis.narrowHintToHead),
      ("binder-solving", ``Verification.SourceElaboration.Synthesis.hasMissingDictIndex),
      ("binder-solving", ``Verification.SourceElaboration.Synthesis.canWidenBinder),
      -- binder-fallbacks
      ("binder-fallbacks", ``Verification.SourceElaboration.Synthesis.isClosedUnder),
      -- retry-stages
      ("retry-stages", ``Verification.SourceElaboration.Synthesis.alternateMisfitLists),
      -- lowering-arity
      ("lowering-arity", ``Verification.SourceElaboration.admitsUndefined),
      -- lowering-preference
      ("lowering-preference", ``Verification.SourceElaboration.actualsCovered),
      ("lowering-preference", ``Verification.SourceElaboration.receiverCovered)
    ]
    -- Compile-time consistency check: every helper in `helperSpec` must belong to a
    -- declared overload group and appear in at least one rule's `implementations`.
    let mut groupImpls : Std.HashMap String (Std.HashSet String) := {}
    for entry in overload do
      if let .ok grp := entry.getObjValAs? String "group" then
        let mut s := groupImpls.getD grp {}
        if let .ok (.arr arr) := entry.getObjVal? "implementations" then
          for item in arr do
            if let .str decl := item then
              s := s.insert decl
        groupImpls := groupImpls.insert grp s
    for (grp, fn) in helperSpec do
      let some impls := groupImpls.get? grp
        | throwError "helperSpec: unknown overload group '{grp}' for {fn}"
      if !impls.contains fn.toString then
        throwError "helperSpec: {fn} is listed under group '{grp}' but not referenced by any rule's implLinks in '{grp}'"
    let overloadHelpers := (← helperSpec.mapM fun (g, fn) => extractHelperEqJson g fn).toArray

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
      ("certLinks", Json.arr certLinksJson),
      ("overload", Json.arr overload),
      ("overloadHelpers", Json.arr overloadHelpers)
    ]
    let s := payload.compress
    let inner := ((s.drop 1).dropEnd 1).toString
    let innerStx : TSyntax `term := quote inner
    elabTerm innerStx (some (mkConst ``String))

end Verification.RuleExportMeta
