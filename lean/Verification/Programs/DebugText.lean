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
`i`-th slot of the node's context; a name `nK` is the name a state gives a
value, which facts are stated over. The text is for reading only: nothing
parses it and no check reads it.
-/

namespace Verification.DebugText

open ControlFlow

/-- A single-line rendering of a value's derived `Repr`. -/
def oneLine {α : Type} [Repr α] (a : α) : String := (repr a).pretty 100000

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

def tag : Tag → String
  | .numEq bits => s!"=={numBits bits}"
  | .strEq v => s!"=={v.quote}"
  | t => oneLine t |>.replace "Verification.Tag." ""

def arith (op : Arith) : String :=
  match op with
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .pow => "**" | .xor => "^" | .rem => "%"
  | .bitAnd => "&" | .bitOr => "|" | .shl => "<<" | .shr => ">>" | .ushr => ">>>"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==="
  | o => oneLine o |>.replace "Verification.Arith." ""

def key (k : PropKey) : String :=
  match k with
  | .str s => s
  | .sym id => s!"[sym#{id}]"

/-- A term, at most `depth` constructors deep (`…` below). -/
partial def term (depth : Nat := 6) : Tm → String
  | t =>
    if depth = 0 then "…" else
    let go := term (depth - 1)
    let args := fun (ts : List Tm) => String.intercalate ", " (ts.map go)
    match t with
    | .var i => s!"#{i}"
    | .nul => "null" | .undef => "undefined" | .tru => "true" | .fls => "false"
    | .num bits => numBits bits
    | .str v => v.quote
    | .bigint v => s!"{v}n"
    | .sym id => s!"sym({id})"
    | .invoke f r as => s!"{go f}.call({go r}{if as.isEmpty then "" else ", " ++ args as})"
    | .construct f as => s!"new {go f}({args as})"
    | .letE a b => s!"let {go a} in {go b}"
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

def target (t : Target) : String :=
  match t.mapping with
  | none => s!"n{t.label}"
  | some m => s!"n{t.label}{m}"

def continuation : Continuation → String
  | .ret => "return"
  | .bind t => s!"bind → {target t}"
  | .effect t => s!"→ {target t}"
  | .branch y n => s!"yes → {target y}, no → {target n}"
  | .branchBind y n => s!"bind; yes → {target y}, no → {target n}"
  | .tagBind k y n => s!"bind; test {tag k}: yes → {target y}, no → {target n}"

/-- A node: its term and where it continues. -/
def node (n : ControlFlow.Node) : String :=
  s!"{term 8 n.expression}   [{continuation n.continuation}]" ++
    (match n.handler with | some h => s!" handler → {target h}" | none => "")

def heapTerm (t : HeapKnowledge.Term) : String :=
  let base := s!"n{t.slot}" ++ String.join (t.path.map ("." ++ ·)) ++ (if t.atEntry then "@entry" else "")
  match t.kind with
  | .value => base | .length => s!"len({base})" | .view => s!"view({base})" | .strLength => s!"slen({base})"
  | .bitMask m => s!"mask{m}({base})"

def form (F : Linear.Form HeapKnowledge.Term) : String :=
  if F.isEmpty then "0" else
  String.intercalate " + " (F.map fun (x, c) =>
    if c == 1 then heapTerm x else if c == -1 then s!"-{heapTerm x}" else s!"{c}·{heapTerm x}")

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
  s!"n{slot}" ++ String.join (path.map ("." ++ ·))

def indexShift (sh : HeapKnowledge.IndexShift) : String :=
  if sh.terms.isEmpty then toString sh.offset
  else if sh.offset == 0 then form sh.terms
  else if sh.offset > 0 then s!"{form sh.terms} + {sh.offset}"
  else s!"{form sh.terms} - {-sh.offset}"

partial def indexFact : HeapKnowledge.IndexFact → String
  | .linear (.le F d) => s!"{form F} ≤ {d}"
  | .linear (.ne F d) => s!"{form F} ≠ {d}"
  | .int n => s!"int(n{n})"
  | .index n => s!"index(n{n})"
  | .pastSafe n => s!"pastSafe(n{n})"
  | .length a l => s!"length(n{a}) = n{l}"
  | .bound a i strict => s!"n{i} {if strict then "<" else "≤"} len(n{a})"
  | .either a b => s!"({indexFact a}) ∨ ({indexFact b})"
  | .guarded x p g b => s!"({pathStr x p} {guardTag g}) ∨ ({indexFact b})"
  | .element v a sh => s!"n{v} = n{a}[{indexShift sh}]"
  | .fieldRead v o f => s!"n{v} = n{o}.{f}"
  | .apart a p b q => s!"apart({pathStr a p}, {pathStr b q})"
  | .spineApart a p b q => s!"spineApart({pathStr a p}, {pathStr b q})"
  | .elemSpineApart a p b q => s!"elemSpineApart({pathStr a p}, {pathStr b q})"
  | .bufferApart a p b q => s!"bufferApart({pathStr a p}, {pathStr b q})"
  | .same a b => s!"same(n{a}, n{b})"
  | f => oneLine f |>.replace "Verification.HeapKnowledge.IndexFact." ""

/-- An index atom with its condition: `[if nC]` holds where the Boolean `nC`
is true, `[unless nC]` where it is false. -/
def indexAtom (a : HeapKnowledge.IndexAtom) : String :=
  (match a.cond with
   | none => ""
   | some c => if a.negated then s!"[unless n{c}] " else s!"[if n{c}] ") ++ indexFact a.fact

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

/-- Human-readable summary of a `HeapLinks.Link`. -/
def link (g : HeapLinks.Link) : String :=
  if g.alias then s!"n{g.cell} = n{g.value}"
  else s!"n{g.cell}.{key g.field}{if g.optional then "?" else ""} = n{g.value}"

/-- Human-readable summary of a `HeapSeparation.Fact`. -/
def sep (f : HeapSeparation.Fact) : String :=
  let fieldsStr (ks : Option (List PropKey)) : String := match ks with
    | none => ".*"
    | some [k] => s!".{key k}"
    | some ls => ".{" ++ String.intercalate "," (ls.map key) ++ "}"
  let ps := f.partners.map fun (p, ks) => s!"n{p}{fieldsStr (some ks)}"
  s!"apart(n{f.slot}{fieldsStr f.fields}, {String.intercalate ", " ps})"

end Verification.DebugText
