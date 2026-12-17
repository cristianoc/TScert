module

public import Verification.Programs.ControlFlow
public import Verification.Semantics.Facts.HeapKnowledge
public import Verification.Semantics.Facts.HeapFacts
public import Verification.Semantics.Facts.HeapLinks
public import Verification.Semantics.Facts.HeapSeparation

@[expose] public section

/-!
# Debug text

One-line text of a node's term and of the facts a state holds, read by the
pass's dump (`TSCERT_DUMP`, docs/REQUEST-PROTOCOL.md). A slot `#i` is the
`i`-th slot of the node's context; a CFG node is `nL`; a value name `vK` is
the SSA-like name a state gives a value, which facts are stated over. The text
is for reading only: nothing parses it and no check reads it.
-/

namespace Verification.DebugText

open ControlFlow

/-- A single-line rendering of a value's derived `Repr`. -/
def oneLine {α : Type} [Repr α] (a : α) : String := (repr a).pretty 10000

/-- Render an IEEE-754 number bit pattern as a readable decimal/integer literal. -/
def numBits (bits : UInt64) : String :=
  if bits == 0x8000000000000000 then "-0"
  else
    let f := Float.ofBits bits
    if f.isNaN then "NaN"
    else if f.isInf then if f < 0.0 then "-Infinity" else "Infinity"
    else if f == Float.floor f && -9007199254740991.0 ≤ f && f ≤ 9007199254740991.0 then
      if f < 0.0 then s!"-{(-f).toUInt64}" else s!"{f.toUInt64}"
    else toString f

def key (k : PropKey) : String :=
  match k with
  | .str s => s
  | .sym id => s!"[sym#{id}]"

def tag : Tag → String
  | .isNul => "===null"
  | .isUndef => "===undefined"
  | .isNullish => "==null"
  | .isBool => "typeof===boolean"
  | .isNum => "typeof===number"
  | .isStr => "typeof===string"
  | .isBigint => "typeof===bigint"
  | .isSymbol => "typeof===symbol"
  | .isFun => "typeof===function"
  | .typeofObject => "typeof===object"
  | .isRef => "isObject"
  | .isArray => "Array.isArray"
  | .truthy => "truthy"
  | .numEq bits => s!"==={numBits bits}"
  | .strEq v => s!"==={v.quote}"
  | .boolEq b => s!"==={b}"
  | .bigintEq i => s!"==={i}n"
  | .hasKey k => s!"hasKey({key k})"

def arith (op : Arith) : String :=
  match op with
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .pow => "**" | .xor => "^" | .rem => "%"
  | .bitAnd => "&" | .bitOr => "|" | .shl => "<<" | .shr => ">>" | .ushr => ">>>"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "===" | .looseEq => "=="

/-- A term, at most `depth` constructors deep (`…` below), formatting free
slot variables via `varFmt` and nested `letE` binders as `$letK`. -/
partial def termWith (varFmt : Nat → String) (depth : Nat := 6) (env : List String := []) : Tm → String
  | t =>
    if depth = 0 then "…" else
    let go := termWith varFmt (depth - 1) env
    let args := fun (ts : List Tm) => String.intercalate ", " (ts.map go)
    match t with
    | .var i =>
      match env[i]? with
      | some nm => nm
      | none => varFmt (i - env.length)
    | .nul => "null" | .undef => "undefined" | .tru => "true" | .fls => "false"
    | .num bits => numBits bits
    | .str v => v.quote
    | .bigint v => s!"{v}n"
    | .sym id => s!"sym({id})"
    | .invoke f r as => s!"{go f}.call({go r}{if as.isEmpty then "" else ", " ++ args as})"
    | .construct f as => s!"new {go f}({args as})"
    | .letE a b =>
      let nm := s!"$let{env.length}"
      s!"let {nm} = {go a} in {termWith varFmt (depth - 1) (nm :: env) b}"
    | .objAt _ _ id => s!"obj@{id}"
    | .makeAt _ names inits => s!"\{{String.intercalate ", " ((names.zip inits).map fun (k, v) => s!"{key k}: {go v}")}}"
    | .readAt k a => s!"{go a}.{key k}"
    | .indexAt a k => s!"{go a}[{go k}]"
    | .writeAt k a b => s!"{go a}.{key k} := {go b}"
    | .test k a => s!"test({tag k}, {go a})"
    | .ite c a b => s!"({go c} ? {go a} : {go b})"
    | .arith op a b => s!"({go a} {arith op} {go b})"
    | .arrLit as => s!"[{args as}]"
    | .elemAt a i => s!"{go a}[{go i}]"
    | .setElem a i v => s!"{go a}[{go i}] := {go v}"
    | .lenOf a => s!"len({go a})"
    | .spread a => s!"...{go a}"
    | .throw a => s!"throw {go a}"
    | .merge _ a b => s!"merge({go a}, {go b})"
    | .makeKey k v => s!"key({go k}, {go v})"
    | .arr _ => "arr" | .viewSpine _ _ _ => "view"
    | .goto es .. => s!"goto[{es.length} nodes]"
    | .frame es .. => s!"frame[{es.length} nodes]"

/-- A term, at most `depth` constructors deep (`…` below), with raw `#i` slots. -/
def term (depth : Nat := 6) (t : Tm) : String :=
  termWith (fun i => s!"#{i}") depth [] t

def target (t : Target) : String :=
  match t.mapping with
  | none => s!"n{t.label}"
  | some m => s!"n{t.label}(" ++ String.intercalate ", " (m.map fun i => s!"#{i}") ++ ")"

def continuation : Continuation → String
  | .ret => "return"
  | .bind t => s!"push result as #0; → {target t}"
  | .effect t => s!"→ {target t}"
  | .branch y n => s!"if result: yes → {target y}, no → {target n}"
  | .branchBind y n => s!"push result as #0; if result: yes → {target y}, no → {target n}"
  | .tagBind k y n => s!"push result as #0; test {tag k}: yes → {target y}, no → {target n}"

/-- A node: its term and where it continues. -/
def node (n : ControlFlow.Node) : String :=
  s!"{term 8 n.expression}   [{continuation n.continuation}]" ++
    (match n.handler with | some h => s!" handler (push err as #0) → {target h}" | none => "")

def termKind (base : String) : HeapKnowledge.Term.Kind → String
  | .value => base
  | .length => s!"len({base})"
  | .view => s!"view({base})"
  | .strLength => s!"slen({base})"
  | .bitMask m => s!"mask{m}({base})"

def heapTerm (t : HeapKnowledge.Term) : String :=
  let base := s!"v{t.slot}" ++ String.join (t.path.map ("." ++ ·)) ++ (if t.atEntry then "@entry" else "")
  termKind base t.kind

def formOf {V : Type} (fmt : V → String) (F : Linear.Form V) : String :=
  if F.isEmpty then "0" else
  String.intercalate " + " (F.map fun (x, c) =>
    if c == 1 then fmt x else if c == -1 then s!"-{fmt x}" else s!"{c}·{fmt x}")

def form (F : Linear.Form HeapKnowledge.Term) : String :=
  formOf heapTerm F

def linearFactOf {V : Type} (fmt : V → String) : Linear.Fact V → String
  | .le F d => s!"{formOf fmt F} ≤ {d}"
  | .ne F d => s!"{formOf fmt F} ≠ {d}"

def guardTag : HeapKnowledge.GuardTag → String
  | .null => "=== null"
  | .undef => "=== undefined"
  | .tru => "=== true"
  | .fls => "=== false"
  | .notNull => "!== null"
  | .notUndef => "!== undefined"
  | .notTru => "!== true"
  | .notFls => "!== false"

def pathStr (slot : Nat) (path : List String) : String :=
  s!"v{slot}" ++ String.join (path.map ("." ++ ·))

def indexShift (sh : HeapKnowledge.IndexShift) : String :=
  if sh.terms.isEmpty then toString sh.offset
  else if sh.offset == 0 then form sh.terms
  else if sh.offset > 0 then s!"{form sh.terms} + {sh.offset}"
  else s!"{form sh.terms} - {-sh.offset}"

def indexBound (b : HeapKnowledge.IndexBound) : String :=
  match b.base with
  | none => toString b.offset
  | some t =>
    if b.offset == 0 then heapTerm t
    else if b.offset > 0 then s!"{heapTerm t} + {b.offset}"
    else s!"{heapTerm t} - {-b.offset}"

def boundVar : HeapKnowledge.Bound → String
  | .index => "k"
  | .elem => "elem"
  | .offset d => s!"k+{d}"
  | .project k path =>
    let base := "elem" ++ String.join (path.map ("." ++ ·))
    termKind base k
  | .parallel slot path sh k elemPath =>
    let base := s!"{pathStr slot path}[{indexShift sh}]" ++ String.join (elemPath.map ("." ++ ·))
    termKind base k
  | .free t => heapTerm t

def linearClause (fmt : V → String) : HeapKnowledge.LinearClause V → String
  | .atom F => linearFactOf fmt F
  | .either a b => s!"({linearClause fmt a}) ∨ ({linearClause fmt b})"

def elemTarget : HeapKnowledge.ElemTarget → String
  | .self path => "elem" ++ String.join (path.map ("." ++ ·))
  | .parallel slot path sh elemPath =>
    s!"{pathStr slot path}[{indexShift sh}]" ++ String.join (elemPath.map ("." ++ ·))

def bodyClause : HeapKnowledge.BodyClause → String
  | .clause c => linearClause boundVar c
  | .guarded t g b => s!"({elemTarget t} {guardTag g}) ∨ ({bodyClause b})"
  | .either a b => s!"({bodyClause a}) ∨ ({bodyClause b})"

def indexFact : HeapKnowledge.IndexFact → String
  | .linear F => linearFactOf heapTerm F
  | .int n => s!"int(v{n})"
  | .index n => s!"index(v{n})"
  | .pastSafe n => s!"pastSafe(v{n})"
  | .length a l => s!"length(v{a}) = v{l}"
  | .bound a i strict => s!"v{i} {if strict then "<" else "≤"} len(v{a})"
  | .either a b => s!"({indexFact a}) ∨ ({indexFact b})"
  | .guarded x p g b => s!"({pathStr x p} {guardTag g}) ∨ ({indexFact b})"
  | .element v a sh => s!"v{v} = v{a}[{indexShift sh}]"
  | .fieldRead v o f => s!"v{v} = v{o}.{f}"
  | .every s p lo hi body =>
    let cs := String.intercalate " ∧ " (body.map bodyClause)
    s!"∀k ∈ [{indexBound lo}, {indexBound hi}) of {pathStr s p}: {cs}"
  | .atIndex s p sh g body =>
    let elem := s!"{pathStr s p}[{indexShift sh}]"
    let rhs := linearClause boundVar body
    match g with
    | none => s!"at {elem}: {rhs}"
    | some gt => s!"at {elem}: ({elem} {guardTag gt}) ∨ ({rhs})"
  | .apart a p b q => s!"apart({pathStr a p}, {pathStr b q})"
  | .spineApart a p b q => s!"spineApart({pathStr a p}, {pathStr b q})"
  | .elemSpineApart a p b q => s!"elemSpineApart({pathStr a p}, {pathStr b q})"
  | .bufferApart a p b q => s!"bufferApart({pathStr a p}, {pathStr b q})"
  | .same a b => s!"same(v{a}, v{b})"

/-- An index atom with its condition: `[if vC]` holds where the Boolean `vC`
is true, `[unless vC]` where it is false. -/
def indexAtom (a : HeapKnowledge.IndexAtom) : String :=
  (match a.cond with
   | none => ""
   | some c => if a.negated then s!"[unless v{c}] " else s!"[if v{c}] ") ++ indexFact a.fact

def litSet {α : Type} (kind : String) (fmt : α → String) : ValueSets.Lit α → Option String
  | .these [] => none
  | .these xs => some (String.intercalate " | " (xs.take 6 |>.map fmt) ++ if xs.length > 6 then " | …" else "")
  | .allBut [] => some kind
  | .allBut xs => some s!"{kind} \\ \{{String.intercalate ", " (xs.take 4 |>.map fmt)}{if xs.length > 4 then ", …" else ""}}"

/-- Human-readable summary of a `ValueSets.ValueSet`. -/
def valueSet (s : ValueSets.ValueSet) : String :=
  let allRest := s.tru && s.fls && s.sym && s.arr &&
    s.num == .all && s.str == .all && s.big == .all && s.obj == some []
  if allRest && s.nul && s.undef then "any"
  else if allRest && !s.nul && !s.undef then "non-nullish"
  else if allRest && !s.nul && s.undef then "non-null"
  else if allRest && s.nul && !s.undef then "defined-or-null"
  else
    let parts : List String :=
      (if s.nul then ["null"] else []) ++
      (if s.undef then ["undefined"] else []) ++
      (if s.tru && s.fls then ["boolean"]
       else (if s.tru then ["true"] else []) ++ (if s.fls then ["false"] else [])) ++
      (if s.sym then ["symbol"] else []) ++
      (if s.arr then ["array"] else []) ++
      (match litSet "number" numBits s.num with | some x => [x] | none => []) ++
      (match litSet "string" String.quote s.str with | some x => [x] | none => []) ++
      (match litSet "bigint" (fun i => s!"{i}n") s.big with | some x => [x] | none => []) ++
      (match s.obj with
       | none => []
       | some [] => ["object"]
       | some ks => [s!"object ({ks.length} constraints)"])
    if parts.isEmpty then "never" else String.intercalate " | " parts

/-- Human-readable summary of a `CallEffects.ElemPred`. -/
def elemPred (p : CallEffects.ElemPred) : String :=
  let allNonNullish := p.bool && p.num && p.str && p.big && p.sym && p.obj
  if allNonNullish && p.nul && p.undef then "any"
  else if allNonNullish && !p.nul && !p.undef then "non-nullish"
  else if allNonNullish && !p.nul && p.undef then "non-null"
  else if allNonNullish && p.nul && !p.undef then "defined-or-null"
  else
    let parts : List String :=
      (if p.nul then ["null"] else []) ++
      (if p.undef then ["undefined"] else []) ++
      (if p.bool then ["boolean"] else []) ++
      (if p.num then ["number"] else []) ++
      (if p.str then ["string"] else []) ++
      (if p.big then ["bigint"] else []) ++
      (if p.sym then ["symbol"] else []) ++
      (if p.obj then ["object"] else [])
    if parts.isEmpty then "never" else String.intercalate " | " parts

/-- Human-readable summary of a `HeapLinks.Link`. -/
def link (g : HeapLinks.Link) : String :=
  if g.alias then s!"v{g.cell} = v{g.value}"
  else s!"v{g.cell}.{key g.field}{if g.optional then "?" else ""} = v{g.value}"

/-- Human-readable summary of a `HeapSeparation.Fact`. -/
def sep (f : HeapSeparation.Fact) : String :=
  let fieldsStr (ks : Option (List PropKey)) : String := match ks with
    | none => ".*"
    | some [k] => s!".{key k}"
    | some ls =>
      if ls.length ≤ 5 then ".{" ++ String.intercalate "," (ls.map key) ++ "}"
      else ".{" ++ String.intercalate "," (ls.take 4 |>.map key) ++ s!",… (+{ls.length - 4})}"
  let ps := f.partners.map fun (p, ks) => s!"v{p}{fieldsStr (some ks)}"
  s!"apart(v{f.slot}{fieldsStr f.fields}, {String.intercalate ", " ps})"

end Verification.DebugText

