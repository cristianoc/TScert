module

public import Verification.Source.Fragment
public import Verification.Source.FragmentTypes
public import Verification.Source.Lowering.State

public section

/-! # Effect resolution from the elaborated `TypeGraph`

Resolves raw syntactic effect specifications (`Fragment.RawEffectSpec`) and
call-site effect arguments (`Fragment.EffectArg`) once in Lean against the
elaborated `TypeGraph` (`SourceTypes.graph T`):

1. **Declared reach `Acc(T)`** (`accOfType`): purely type-directed traversal of
   `SourceTypes.graph T` producing the finite, prefix-closed `List AccPath` for
   `"x.**"` / `"x.f.**"`, refusing recursive, open/opaque, index-signature,
   symbol-keyed, or unresolved types with located diagnostics.
2. **View vs plain-array classification** (`classifySpineType`): walks a field
   path through `SourceTypes.graph T` and classifies non-nullish clauses as
   `TypedArray` views (`.view`), plain arrays (`.refs` with `spineField`), or
   mixed/unknown (`.both`) so `"x[*]"` / `"x[#]"` resolve to `viewBuffer` vs
   `path "[]"` / `pathCells` without front-end syntactic heuristics.
3. **Parameter/default binding & `Join` normalization** (`resolveFnEffects`,
   `resolveEffectArg`): binds source root names (including parameters with
   default values destructured in the function prologue) and normalizes
   arbitrary `Join` trees at call sites. -/

namespace Verification.SourceElaboration.EffectResolve
open Verification CallEffects Footprints ProgramTyping PositiveGraphs PositiveRules EquationGraphs
open Fragment

/-- Classification of a spine/cells root type along its field path. -/
inductive SpineKind where
  | view
  | array
  | both
  | nonCollection
  deriving DecidableEq, Repr

private def isOpenObjectHead (T : EquationStore.State) : Tree → Bool
  | .app h _ =>
    match T.heads[h]? with
    | some d => d.name == "object" || d.name == "non-host object"
    | none => false
  | _ => false

/-- Step one named data field across a `Ty Tree` in `SourceTypes.graph T`,
ignoring `null` and `undefined` arms. -/
private def stepReachField (T : EquationStore.State) (ty : Ty Tree) (field : String) :
    Except String (Ty Tree) := do
  let G := SourceTypes.graph T
  let mut parts : List Tree := []
  for t in ty do
    if isOpenObjectHead T t then
      throw s!"declared reach path segment '{field}' cannot traverse open or opaque type"
    if (G.parameterKinds t).isSome || (G.meets t).isSome || (G.schemes t).isSome then
      throw s!"declared reach path segment '{field}' cannot traverse an unresolved type"
    for c in G.rows t do
      match c with
      | .nul | .undef => pure ()
      | .refs first rest views optional _ _ _ =>
        let all := (first :: rest).flatMap Stored.views ++ views ++
          optional.map fun o => (o.key, o.type)
        let matches_ := all.filterMap fun (k, fty) =>
          if k == .str field then some fty else none
        if matches_.isEmpty then
          throw s!"declared reach path segment '{field}' is not a named field of the parameter's type"
        for m in matches_ do
          for u in m do
            if !parts.contains u then parts := parts ++ [u]
      | _ =>
        throw s!"declared reach path segment '{field}' cannot traverse a non-object type"
  return parts

private structure AccEntry where
  path : List String
  keys : List String
  array : Bool
  deriving Repr, Inhabited

private abbrev AccMap := Array AccEntry

private def findAccIdx (m : AccMap) (p : List String) : Option Nat :=
  m.findIdx? (·.path == p)

private def ensureAccEntry (p : List String) : StateT AccMap (Except String) Nat := do
  let m ← get
  match findAccIdx m p with
  | some i => return i
  | none =>
    let i := m.size
    set (m.push ⟨p, [], false⟩)
    return i

private def addAccKeyAt (p : List String) (k : String) : StateT AccMap (Except String) Unit := do
  let i ← ensureAccEntry p
  modify fun m =>
    let e := m[i]!
    if e.keys.contains k then m else m.set! i { e with keys := e.keys ++ [k] }

private def markAccArrayAt (p : List String) : StateT AccMap (Except String) Unit := do
  let i ← ensureAccEntry p
  modify fun m =>
    let e := m[i]!
    if e.array then m else m.set! i { e with array := true }

/-- Ensure `p` and every strict prefix of `p` are present in the access map,
recording each edge (`"[*]"` as `array := true`, field names in `keys`). -/
private def touchAccPath (p : List String) : StateT AccMap (Except String) Unit := do
  let mut pre : List String := []
  for seg in p do
    if seg == "[*]" then
      markAccArrayAt pre
    else
      addAccKeyAt pre seg
    pre := pre ++ [seg]
  let _ ← ensureAccEntry p

private partial def walkAcc (T : EquationStore.State) (ty : Ty Tree)
    (path : List String) (seen : List Tree) : StateT AccMap (Except String) Unit := do
  let G := SourceTypes.graph T
  for t in ty do
    if seen.contains t then
      throw "declared reach cannot cross recursive type"
    if isOpenObjectHead T t then
      throw "declared reach cannot cross open or opaque type"
    if (G.parameterKinds t).isSome || (G.meets t).isSome then
      throw "declared reach cannot cross unresolved type parameter"
    if (G.schemes t).isSome then
      pure ()
    else
      let nextSeen := t :: seen
      for c in G.rows t do
        match c with
        | .top | .source =>
          throw "declared reach cannot cross open or opaque type"
        | .pack .. =>
          throw "declared reach cannot cross unresolved pack type"
        | .dict .. =>
          throw "declared reach cannot cross an index signature"
        | .nul | .bool | .boolLit _ | .num | .numLit _ | .numIn _ | .int
        | .undef | .str | .strLit _ | .strIn _ | .bigint | .bigintLit _
        | .symbol | .symbolLit _ | .arrs .. | .callable .. | .ctors .. =>
          pure ()
        | .view _ _ =>
          touchAccPath path
          markAccArrayAt path
        | .list first rest =>
          touchAccPath path
          markAccArrayAt path
          for tup in first :: rest do
            for elemTy in tup.required ++ tup.optional ++ tup.rest.toList do
              walkAcc T elemTy (path ++ ["[*]"]) nextSeen
        | .refs first rest views optional methods bounds _ =>
          let all := (first :: rest).flatMap Stored.views ++ views
          let spines := all.filterMap fun (k, fty) =>
            if k == SourceTypes.spineField then some fty else none
          if !spines.isEmpty then
            touchAccPath path
            markAccArrayAt path
            for S in spines do
              walkAcc T S path nextSeen
          else
            let optFields := optional.map fun o => (o.key, o.type)
            let named := (all ++ optFields).filter fun (k, _) => k != SourceTypes.protoField
            if named.isEmpty && (!methods.isEmpty || bounds.any (!·.closed)) then
              throw "declared reach cannot cross open or opaque type"
            touchAccPath path
            for (k, fty) in named do
              match k with
              | .str name =>
                if name == "[*]" || name == "[]" then
                  throw s!"declared reach cannot traverse reserved key '{name}'"
                addAccKeyAt path name
                walkAcc T fty (path ++ [name]) nextSeen
              | .sym _ =>
                if k == hostKey then
                  throw "declared reach cannot cross host or opaque type"
                else
                  throw "declared reach does not support symbol-keyed fields"

/-- Purely type-directed computation of `Acc(T)` from the elaborated `TypeGraph`
for a root type `ty` and initial field path `initialPath`. -/
def accOfType (T : EquationStore.State) (ty : Ty Tree) (initialPath : List String := []) :
    Except String (List CallEffects.AccPath) := do
  let mut targets := ty
  for seg in initialPath do
    targets ← stepReachField T targets seg
    if targets.isEmpty then
      throw s!"declared reach path segment '{seg}' resolves to no object type"
  let ((), map) ← (do
    if !initialPath.isEmpty then touchAccPath initialPath
    walkAcc T targets initialPath []).run #[]
  return map.toList.map fun e =>
    { path := e.path, keys := (e.keys.eraseDups).mergeSort (· ≤ ·), array := e.array }

/-- Step one field path along `SourceTypes.graph T`, returning `none` if any
non-nullish clause is not a record containing that field. -/
private def stepSpinePath (T : EquationStore.State) (ty : Ty Tree) (fields : List String) :
    Option (Ty Tree) := Id.run do
  let G := SourceTypes.graph T
  let mut cur := ty
  for seg in fields do
    let cs := PositiveRules.expand G cur
    if cs.isEmpty then return none
    let mut next : List Tree := []
    for c in cs do
      match c with
      | .nul | .undef => pure ()
      | .refs first rest views optional _ _ _ =>
        let all := (first :: rest).flatMap Stored.views ++ views ++
          optional.map fun o => (o.key, o.type)
        let ms := all.filterMap fun (k, fty) => if k == .str seg then some fty else none
        if ms.isEmpty then return none
        for m in ms do
          for u in m do
            if !next.contains u then next := next ++ [u]
      | _ => return none
    cur := next
  return some cur

/-- Classify a root type along `fields` in `SourceTypes.graph T` as typed-array
view only (`.view`), plain array only (`.array`), mixed/unresolved (`.both`),
or definitely non-collection (`.nonCollection`), ignoring `null`/`undefined`. -/
def classifySpineType (T : EquationStore.State) (ty : Ty Tree) (fields : List String) : SpineKind :=
  match stepSpinePath T ty fields with
  | none => .nonCollection
  | some leafTy =>
    let G := SourceTypes.graph T
    let unresolved := leafTy.any fun t =>
      (G.parameterKinds t).isSome || (G.meets t).isSome || (G.schemes t).isSome
    if unresolved then .both
    else
      let cs := (PositiveRules.expand G leafTy).filter fun
        | .nul | .undef => false
        | _ => true
      if cs.isEmpty then .nonCollection
      else
        Id.run do
          let mut sawView := false
          let mut sawArray := false
          for c in cs do
            match c with
            | .view _ _ => sawView := true
            | .refs first rest views .. =>
              let all := (first :: rest).flatMap Stored.views ++ views
              if all.any (·.1 == SourceTypes.spineField) then sawArray := true
              else return .nonCollection
            | _ => return .nonCollection
          if sawView && !sawArray then .view
          else if sawArray && !sawView then .array
          else .both

/-- Resolve a raw syntactic `RawEffectSpec` into a closed `CallEffects.EffectSpec`
using `T` (`TypeGraph`) and a root-binding lookup `lookupRoot`. -/
def resolveRawEffectSpec (T : EquationStore.State)
    (lookupRoot : String → Span → Except String (Nat × Ty Tree))
    (raw : RawEffectSpec) (requireCollection : Bool := false) : Except String CallEffects.EffectSpec := do
  let hasExplicitViews := raw.entries.any (·.region == .views)
  let mut classEntries : List (CallEffects.EffectRegion × Footprints.Change) := []
  let mut locEntries : List (CallEffects.EffectRegion × Footprints.Change) := []
  for e in raw.entries do
    match e.region with
    | .values =>
      classEntries := classEntries ++ [(.base (.cls ⟨true, false, false⟩), e.change.onValue)]
    | .fields =>
      classEntries := classEntries ++ [(.fields, e.change.onValue)]
    | .spines =>
      if hasExplicitViews then
        classEntries := classEntries ++ [(.base (.cls ⟨false, true, false⟩), e.change.onSpine)]
      else
        classEntries := classEntries ++ [
          (.base (.cls ⟨false, true, false⟩), e.change.onSpine),
          (.base (.cls ⟨false, false, true⟩), e.change.onSpine)]
    | .views =>
      classEntries := classEntries ++ [(.base (.cls ⟨false, false, true⟩), e.change.onSpine)]
    | .modState =>
      locEntries := locEntries ++ [(.modState, e.change)]
    | .field root path field =>
      let (slot, _) ← lookupRoot root e.pos
      locEntries := locEntries ++ [(.base (.path slot path (.str field)), e.change)]
    | .pathFields root path =>
      let (slot, _) ← lookupRoot root e.pos
      locEntries := locEntries ++ [(.base (.pathFields slot path), e.change)]
    | .spine root path =>
      let (slot, rootTy) ← lookupRoot root e.pos
      match classifySpineType T rootTy path with
      | .view =>
        locEntries := locEntries ++ [(.base (.viewBuffer slot path), e.change)]
      | .array =>
        locEntries := locEntries ++ [(.base (.path slot path CallArguments.arraySpineField), e.change)]
      | .both =>
        locEntries := locEntries ++ [
          (.base (.path slot path CallArguments.arraySpineField), e.change),
          (.base (.viewBuffer slot path), e.change)]
      | .nonCollection =>
        if requireCollection then
          throw (locatedRefusal T e.pos .bindingAnnotation
            "states a spine region at a path whose declared type is no collection type")
        else
          locEntries := locEntries ++ [
            (.base (.path slot path CallArguments.arraySpineField), e.change),
            (.base (.viewBuffer slot path), e.change)]
    | .cells root path =>
      let (slot, rootTy) ← lookupRoot root e.pos
      match classifySpineType T rootTy path with
      | .view => pure ()
      | .nonCollection =>
        if requireCollection then
          throw (locatedRefusal T e.pos .bindingAnnotation
            "states a spine region at a path whose declared type is no collection type")
        else
          locEntries := locEntries ++ [(.base (.pathCells slot path), e.change)]
      | .array | .both =>
        locEntries := locEntries ++ [(.base (.pathCells slot path), e.change)]
    | .reach root path =>
      let (slot, rootTy) ← lookupRoot root e.pos
      let acc ← (accOfType T rootTy path).mapError fun m =>
        locatedRefusal T e.pos .bindingAnnotation m
      locEntries := locEntries ++ [(.reach slot acc, e.change)]
  let spec : CallEffects.EffectSpec := { entries := classEntries ++ locEntries, dflt := raw.else.getD .keep }
  if !spec.wf then
    throw "resolved effect specification has a non-prefix-closed reach tree"
  return spec

/-- Recover source parameter names for parameters lowered through hidden names
(parameters with default values destructured in the leading prologue of `f.body`).
Returns `(sourceName, paramIndex, hasDefault, isRest)`. -/
private def fnParameterBindings (f : Fragment.Fn) : List (String × Nat × Bool × Bool) := Id.run do
  let mut out : List (String × Nat × Bool × Bool) :=
    f.params.zipIdx.map fun (p, i) => (p.name, i, false, p.rest)
  let hiddenIdx (nm : String) : Option Nat :=
    (f.params.zipIdx.find? fun (p, _) => p.name == nm).map Prod.snd
  let rec scan : List Fragment.Stmt → List (String × Nat × Bool × Bool) → List (String × Nat × Bool × Bool)
    | .destructure _ (.name rootName _) (some _) (.var _ hidden) ::
      .mutables _ [⟨actualName, _, _, .var _ tmpName, _⟩] :: rest, acc =>
      match hiddenIdx hidden with
      | some idx =>
        if tmpName == rootName then
          scan rest (acc ++ [(actualName, idx, true, false)])
        else
          scan rest (acc ++ [(rootName, idx, true, false)])
      | none => acc
    | .destructure _ target dflt (.var _ hidden) :: rest, acc =>
      match hiddenIdx hidden with
      | some idx =>
        match target, dflt with
        | .name rootName _, some _ =>
          scan rest (acc ++ [(rootName, idx, true, false)])
        | _, _ =>
          scan rest acc
      | none => acc
    | _, acc => acc
  out := scan f.body out
  return out

/-- Lower a function's parameter types against `T` and resolve its
`rawStatedSpec` and `rawEffectParams` against `SourceTypes.graph T`.
Functions with no raw specs are returned unchanged. -/
def resolveFnEffects (T : EquationStore.State) (f : Fragment.Fn) : Except String Fragment.Fn := do
  if f.rawStatedSpec.isNone && f.rawEffectParams.isEmpty then
    return f
  let (paramTys, T') ← (f.params.mapM fun p => Fragment.translate p.ty).run T
  let bindings := fnParameterBindings f
  let receiver := f.params.head?.any (·.name == "this")
  let lookupParam (root : String) (pos : Span) : Except String (Nat × Ty Tree) := do
    match bindings.find? (·.1 == root) with
    | none =>
      throw (locatedRefusal T' pos .bindingAnnotation
        s!"an effect region's root `{root}` is not a parameter of `{f.name}`")
    | some (_, idx, _, isRest) =>
      if isRest then
        throw (locatedRefusal T' pos .bindingAnnotation
          s!"an effect region's root `{root}` must be a plain parameter without a rest parameter")
      let some ty := paramTys[idx]?
        | throw (locatedRefusal T' pos .bindingAnnotation s!"missing parameter type for `{root}`")
      let callPos := if receiver then idx else idx + 1
      return (callPos, ty)
  let stated' ← match f.rawStatedSpec with
    | none => pure f.stated
    | some raw =>
      let sp ← resolveRawEffectSpec T' lookupParam raw (requireCollection := true)
      match f.stated with
      | some s => pure (some { s with spec := some sp })
      | none => throw (locatedRefusal T' f.namePos .bindingAnnotation
          "a stated effect specification requires stated exits")
  let effectParams' ← f.rawEffectParams.mapM fun ep => do
    let bound ← resolveRawEffectSpec T' lookupParam ep.bound
    return ({ name := ep.name, bound } : Fragment.EffectParam)
  return { f with
    stated := stated',
    effectParams := if effectParams'.isEmpty then f.effectParams else effectParams',
    rawStatedSpec := none,
    rawEffectParams := [] }

/-- Merge two closed `EffectSpec`s when normalizing a `Join` tree. -/
def mergeEffectSpecs (a b : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  { entries := a.entries ++ b.entries, dflt := a.dflt.max b.dflt }

/-- Normalize a call-site `Fragment.EffectArg` (including arbitrary `Join` trees)
into a `PolyCallArg`, resolving root names against `lookupRoot` and effect
variable names against `lookupVar`. -/
partial def resolveEffectArg (T : EquationStore.State) (callSpan : Span)
    (lookupRoot : String → Span → Except String (Nat × Ty Tree))
    (lookupVar : String → Except String Nat) :
    Fragment.EffectArg → Except String PolyCallArg
  | .closed raw =>
    PolyCallArg.closed <$> resolveRawEffectSpec T lookupRoot raw
  | .var name =>
    PolyCallArg.var <$> lookupVar name
  | .join left right => do
    let l ← resolveEffectArg T callSpan lookupRoot lookupVar left
    let r ← resolveEffectArg T callSpan lookupRoot lookupVar right
    match l, r with
    | .var idx, .closed sp | .closed sp, .var idx =>
      pure (.join idx sp)
    | .closed sp1, .closed sp2 =>
      pure (.closed (mergeEffectSpecs sp1 sp2))
    | .join idx sp1, .closed sp2 | .closed sp2, .join idx sp1 =>
      pure (.join idx (mergeEffectSpecs sp1 sp2))
    | .var idx1, .var idx2 =>
      if idx1 == idx2 then pure (.var idx1)
      else throw (locatedRefusal T callSpan .bindingAnnotation
        "`Join` cannot combine two distinct effect variables")
    | .join idx1 sp, .var idx2 | .var idx2, .join idx1 sp =>
      if idx1 == idx2 then pure (.join idx1 sp)
      else throw (locatedRefusal T callSpan .bindingAnnotation
        "`Join` cannot combine two distinct effect variables")
    | .join idx1 sp1, .join idx2 sp2 =>
      if idx1 == idx2 then pure (.join idx1 (mergeEffectSpecs sp1 sp2))
      else throw (locatedRefusal T callSpan .bindingAnnotation
        "`Join` cannot combine two distinct effect variables")

end Verification.SourceElaboration.EffectResolve
