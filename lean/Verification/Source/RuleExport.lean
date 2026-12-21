module

public meta import Lean.Elab.Term
public meta import Lean.DocString
public import Lean.Data.Json
public import Verification.Semantics.Footprints.ArithmeticRules
meta import Verification.Semantics.Footprints.ArithmeticRules
public import Verification.Semantics.Footprints.StringPostconditions
meta import Verification.Semantics.Footprints.StringPostconditions
public meta import Verification.Programs.ProgramTyping
public meta import Verification.Programs.ProgramCertificates
public meta import Verification.Types.PositiveRules
public meta import Verification.Types.PositiveCertificates
public meta import Verification.Programs.HeapExpressionRules.Defs

@[expose] public section

/-! # Rule export (step rules and inductive rule catalogs)

`verifier --export rules arithmetic` writes the rules of
`ArithmeticRules.rules` to standard output as a Markdown document, each
rule with every semantic field (its operation, its variables' roles and
sorts, its premises, conclusion, atoms and effect, its display), and the
declaration that states it with its evidence: the proof of a proved rule,
the native contracts an assumed rule rests on (`ruleEntries`). The document reads
on its own; the generated sections (docs/GENERATED-SECTIONS.md) are
rendered from it by `dev/generated-sections.mts`, which reads exactly the
form `rulesMarkdown` writes.

`verifier --export rules catalog` writes a JSON catalog covering every
rule-bearing inductive in the verifier (`HasTyWith`, `Rule`, `CallArrow`,
`ArrowCert`, `StepEvidence`) extracted directly from the Lean kernel
environment at compile time (`inductiveRules%`), alongside `ruleEntries`.
Both `dev/generated-sections.mts` (`docs/RULES.md`, `docs/REQUEST-PROTOCOL.md`)
and the CLI (`--rule`, `--rules`) read from this single export. -/
namespace Verification.RuleExport
open Lean Verification.ArithmeticRules

/-- How a rule's entry establishes it: a proved rule by the declaration of
its proof, whose term proves the rule's soundness; an assumed rule by the
native contracts its trust names. -/
inductive Evidence (r : ArithRule) where
  | proved (proof : Name) (trust : r.trust = .proved) (sound : r.Sound)
  | assumed (contracts : List String) (trust : r.trust = .assumed contracts)

/-- A rule with the declaration that states it, its evidence, and the
lemmas of the Lean model that prove an assumed contract's arithmetic. -/
structure RuleEntry where
  rule : ArithRule
  declaration : Name
  evidence : Evidence rule
  lemmas : List Name := []

/-- `ruleEntry% r [m, …]`: the entry of the rule `r`, its name resolved from `r`:
a proved rule's proof the declaration `r_sound`, so that a name cannot
stand beside another rule's declaration, and an assumed rule's contracts
those of its trust. Either is checked against the rule's trust. The
lemmas `m` of the Lean model, where given, resolve to declarations. -/
syntax "ruleEntry% " ident (" [" ident,* "]")? : term

open Elab Term in
elab_rules : term
  | `(ruleEntry% $x $[[$ms,*]]?) => do
    let n ← realizeGlobalConstNoOverloadWithInfo x
    let p := n.appendAfter "_sound"
    let evidence ← if (← getEnv).contains p then `(Evidence.proved $(quote p) rfl $(mkIdent p))
      else `(Evidence.assumed _ rfl)
    -- Each lemma the entry names resolves to a declaration.
    let lemmas ← (ms.map (·.getElems.toList)).getD [] |>.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
    elabTerm (← `(RuleEntry.mk $(mkIdent n) $(quote n) $evidence $(quote lemmas))) (some (mkConst ``RuleEntry))

/-- The rules' entries, in the order of `rules`. -/
def ruleEntries : List RuleEntry :=
  [ruleEntry% add, ruleEntry% sub, ruleEntry% scale, ruleEntry% shr, ruleEntry% maskRange, ruleEntry% maskBound,
    ruleEntry% shl, ruleEntry% bitOr, ruleEntry% strLength, ruleEntry% strRead, ruleEntry% concat,
    ruleEntry% charCodeAt [StringPostconditions.unit_bound, StringPostconditions.code_unit_safe],
    ruleEntry% codePointAt, ruleEntry% codePointPair,
    ruleEntry% indexOf [StringPostconditions.search_bounds],
    ruleEntry% indexOfNonempty [StringPostconditions.search_bounds],
    ruleEntry% slice [StringPostconditions.slice_length], ruleEntry% arrayIndexOf, ruleEntry% newView,
    ruleEntry% viewLength, ruleEntry% viewRead, ruleEntry% viewWrite, ruleEntry% viewWriteAny]

#guard ruleEntries.map (·.rule) == rules

/-- A monomial of a coefficient: `n`, `n·k` or `n·2^k`, a factor `1` or `-1`
written as its sign. -/
def monomial (n : Int) (unit : String) : String :=
  if unit = "" then toString n
  else if n = 1 then unit else if n = -1 then "-" ++ unit else s!"{n}·{unit}"

/-- A coefficient `lit + byConstant·k + byPower·2^k`, its nonzero parts in
the order `2^k`, `k`, the literal, joined by `+` and `-`; `0` when none. -/
def coefText (c : Coef) : String :=
  let parts := [(c.byPower, "2^k"), (c.byConstant, "k"), (c.lit, "")].filter (·.1 ≠ 0)
  match parts.map fun (n, u) => monomial n u with
  | [] => "0"
  | m :: ms => ms.foldl (fun acc t => if t.startsWith "-" then acc ++ " - " ++ (t.drop 1).toString else acc ++ " + " ++ t) m

def baseText : Base → String
  | .left => "left"
  | .right => "right"
  | .third => "third"
  | .result => "result"

/-- A variable, or its length `|x|`. -/
def varText : RuleVar → String
  | .left => "left"
  | .right => "right"
  | .third => "third"
  | .result => "result"
  | .len x => s!"|{baseText x}|"

/-- A fact `Σ aᵢ·vᵢ ≤ b`, each coefficient in parentheses. -/
def factBody (F : RuleFact) : String :=
  let terms := F.terms.map fun (x, a) => s!"({coefText a})·{varText x}"
  s!"{" + ".intercalate terms} ≤ {coefText F.bound}"

def factText (F : RuleFact) : String := s!"`{factBody F}`"

/-- The operator's name in the calculus (`Arith`). -/
def arithText : Arith → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .pow => "pow" | .xor => "xor"
  | .rem => "rem" | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .shl => "shl" | .shr => "shr" | .ushr => "ushr"
  | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .eq => "eq" | .looseEq => "looseEq"

/-- The operation's name: a binary operator's in the calculus, another
step's as the datum names it. -/
def opText : Operation → String
  | .binary o => arithText o
  | .strLength => "strLength"
  | .strRead => "strRead"
  | .viewLength => "viewLength"
  | .viewRead => "viewRead"
  | .viewWrite => "viewWrite"
  | .call ms indexed => s!"call {",".intercalate ms}" ++ (if indexed then " (indexed)" else "")
  | .construct => "construct"

def displayText : Display → String
  | .arithmetic => "arithmetic"
  | .strings => "strings"
  | .views => "views"
  | .library => "library"

def sortText : VarSort → String
  | .num => "Num"
  | .safeInt => "SafeInt"
  | .string => "String"
  | .array => "Array"
  | .typedArray => "TypedArray"
  | .value => "Value"

/-- A variable's role; a constant's with the way the rule reads it. -/
def roleText (r : ArithRule) : ArithmeticRules.Role → String
  | .operand => "operand"
  | .index => "index"
  | .written => "written"
  | .argument => "argument"
  | .result => "result"
  | .constant => match r.right with
    | .constant { normalisation := .shiftCount, .. } => "constant, a shift count"
    | _ => "constant, read as itself"

/-- The constant's side condition and normalisation, as a sentence. -/
def constantText (c : Constant) : String :=
  let lower := match c.lower with | some l => s!"at least {l}" | none => "no lower bound"
  let upper := match c.upper with | some u => s!"at most {u}" | none => "no upper bound"
  let read := match c.normalisation with
    | .identity => "read as itself"
    | .shiftCount => "read as a shift count, modulo 32"
  s!"The constant: {lower}; {upper}; {read}."

def listText {α : Type} (title : String) (item : α → String) (xs : List α) : List String :=
  if xs.isEmpty then [s!"{title}: none."] else [s!"{title}:", ""] ++ xs.map fun x => s!"- {item x}"

/-- An atom: `x[i] ≐ y`, the value converted to the format `conv(v)`, or
every other index kept, `kept x ≠ i`. -/
def atomText : RuleAtom → String
  | .elem c i v false => s!"`{varText c}[{varText i}] ≐ {varText v}`"
  | .elem c i v true => s!"`{varText c}[{varText i}] ≐ conv({varText v})`"
  | .othersKept c i => s!"`kept {varText c} ≠ {varText i}`"
  | .implies F G => s!"`{factBody F} ⇒ {factBody G}`"

def regionText : Region → String
  | .st => "st" | .vw => "vw" | .val => "val"
  | .spine x => s!"{varText x}.spine" | .cells x => s!"{varText x}.cells"
  | .field x f => s!"{varText x}.{f}" | .fields x => s!"{varText x}.fields"

def changeText : Change → String
  | .keep => "keep" | .init => "init" | .scalar => "scalar" | .extend => "extend" | .grow => "grow" | .any => "any"

/-- The evidence's sentence. -/
def evidenceText {r : ArithRule} : Evidence r → String
  | .proved p _ _ => s!"proved by `{p}`"
  | .assumed cs _ => "assumed of " ++ ", ".intercalate (cs.map fun c => s!"`{c}`")

/-- The model's lemmas' sentence, where the entry names any. -/
def modelText (ms : List Name) : List String :=
  if ms.isEmpty then [] else ["", "The Lean model proves " ++ ", ".intercalate (ms.map fun m => s!"`{m}`") ++ "."]

/-- A rule's section. -/
def ruleMarkdown (r : ArithRule) (decl : Name) (e : Evidence r) (ms : List Name) : List String :=
  [s!"## {r.name}", "",
    s!"Operation `{opText r.op}`, in the display `{displayText r.display}`. Stated by `{decl}`, {evidenceText e}."] ++
  modelText ms ++ ["",
    "| Variable | Role | Sort |", "| --- | --- | --- |"] ++
  r.variables.map (fun (x, role, sort) => s!"| `{varText x}` | {roleText r role} | `{sortText sort}` |") ++
  [""] ++
  (match r.right with | .constant c => [constantText c, ""] | _ => []) ++
  listText "Premises" factText r.premises ++ [""] ++ listText "Conclusion" factText r.conclusion ++ [""] ++
  listText "Atoms" atomText r.atoms ++ [""] ++
  listText "Effect" (fun (g, d) => s!"`{regionText g}: {changeText d}`") r.effect ++
  (if r.allocates then ["", "The result is allocated."] else [])

/-- **The rules' document**: the soundness statement, its proof over every
rule, and each rule in the paper's order. -/
def rulesMarkdown : String :=
  let header := ["# Step rules", "",
    s!"The rules of `{``rules}`, in the paper's order. A proved rule is sound by `{``ArithRule.Sound}`, " ++
      s!"which `{``rules_sound}` proves of every proved rule; an assumed rule names the native contracts it rests on.", "",
    "A fact is `Σ (coefficient)·term ≤ bound`, a term a variable or its length `|variable|`; " ++
      "`k` is the rule's constant as the rule reads it."]
  "\n".intercalate (header ++ (ruleEntries.flatMap fun e => [""] ++ ruleMarkdown e.rule e.declaration e.evidence e.lemmas)) ++ "\n"

#guard coefText { lit := -1, byPower := 1 } == "2^k - 1"
#guard coefText { byPower := -1 } == "-2^k"
#guard coefText {} == "0"

/-! ### Compile-time extraction of inductive rule declarations -/

/-- A named parameter or data field extracted from an inductive constructor. -/
structure InductiveRuleField where
  name : String
  type : String
  deriving Repr, BEq

/-- One constructor extracted directly from a Lean `inductive` declaration at
compile time: its exact kernel name, docstring, quantified parameters, data
fields, `Prop` premises, conclusion judgment, and soundness theorem. -/
structure InductiveRuleEntry where
  family : String
  inductiveDecl : String
  name : String
  declaration : String
  soundness : String
  doc : String
  params : List InductiveRuleField
  fields : List InductiveRuleField
  premises : List String
  conclusion : String
  deriving Repr, BEq

/-- `inductiveRules% "family" InductiveDecl SoundnessThm`: extract every
constructor of `InductiveDecl` from the Lean environment at compile time,
resolving both `InductiveDecl` and `SoundnessThm` against the environment so
renames or deletions fail to compile. -/
syntax "inductiveRules% " str ident ident : term

open Elab Term Meta in
private meta def ppExprOneLine (e : Expr) : MetaM String :=
  withOptions (fun o =>
    o |>.setBool `pp.explicit false
      |>.setBool `pp.universes false
      |>.setBool `pp.fullNames false
      |>.setBool `pp.notation true
      |>.setBool `pp.fieldNotation true) do
    let fmt ← PrettyPrinter.ppExpr e
    let raw := fmt.pretty 10000
    -- Collapse any residual line breaks / repeated spaces to one clean line.
    let collapsed := String.intercalate " " ((raw.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty))
    pure collapsed

open Elab Term Meta in
private meta def moduleLeanPath (modName : Name) : System.FilePath :=
  let comps := modName.components.map (·.toString)
  System.FilePath.mk ("/".intercalate comps ++ ".lean")

open Elab Term Meta in
private meta def cleanDocBlock (raw : String) : String :=
  let s := raw.trimAscii.toString
  let s := if s.startsWith "/--" then (s.drop 3).toString else s
  let s := if s.endsWith "-/" then (s.dropEnd 2).toString else s
  let lines := (s.splitOn "\n").map (fun l => l.trimAscii.toString)
  -- Join wrapped lines inside a paragraph with spaces while keeping blank-line breaks.
  let (paras, cur) := lines.foldl (fun (acc : List String × List String) l =>
    if l.isEmpty then
      if acc.2.isEmpty then acc else (acc.1 ++ [" ".intercalate acc.2], [])
    else (acc.1, acc.2 ++ [l])) ([], [])
  let paras := if cur.isEmpty then paras else paras ++ [" ".intercalate cur]
  "\n\n".intercalate paras

open Elab Term Meta in
private meta def extractCtorIdent (line : String) : Option String :=
  let t := line.trimAscii.toString
  if !t.startsWith "|" then none
  else
    let rest := (t.drop 1).toString.trimAscii.toString
    let idChars := rest.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '\''
    if idChars.isEmpty then none else some (String.ofList idChars)

open Elab Term Meta in
private meta def readInductiveDocs (env : Environment) (indName : Name) : IO (Std.HashMap String String) := do
  let some modIdx := env.getModuleIdxFor? indName | return {}
  let some modName := env.header.moduleNames[modIdx.toNat]? | return {}
  let path := moduleLeanPath modName
  if !(← path.pathExists) then return {}
  let text ← IO.FS.readFile path
  let shortInd := indName.getString!
  let headerPrefix := s!"inductive {shortInd}"
  let lines := text.splitOn "\n"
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

open Elab Term Meta in
elab_rules : term
  | `(inductiveRules% $fam $indId $thmId) => do
    let famStr := fam.getString
    let indName ← realizeGlobalConstNoOverloadWithInfo indId
    let thmName ← realizeGlobalConstNoOverloadWithInfo thmId
    let env ← getEnv
    let ConstantInfo.inductInfo indVal ← getConstInfo indName
      | throwError "{indName} is not an inductive declaration"
    let fileDocs ← readInductiveDocs env indName
    let mut entryTerms : Array (TSyntax `term) := #[]
    for ctorName in indVal.ctors do
      let shortName := ctorName.getString!
      let doc := match ← findDocString? env ctorName with
        | some d => d.trimAscii.toString
        | none => fileDocs.getD shortName ""
      let ConstantInfo.ctorInfo ctorVal ← getConstInfo ctorName
        | throwError "{ctorName} is not a constructor"
      let (params, fields, premises, conclusion) ←
        forallTelescope ctorVal.type fun fvars body => do
          let bodyIsProp ← isProp body
          let mut ps : Array (String × String) := #[]
          let mut fs : Array (String × String) := #[]
          let mut hs : Array String := #[]
          for fvar in fvars.toList.drop indVal.numParams do
            let ldecl ← fvar.fvarId!.getDecl
            let tyStr ← ppExprOneLine ldecl.type
            if bodyIsProp then
              if ← isProp ldecl.type then
                hs := hs.push tyStr
              else
                ps := ps.push (ldecl.userName.toString, tyStr)
            else
              if ldecl.binderInfo.isExplicit then
                fs := fs.push (ldecl.userName.toString, tyStr)
              else
                ps := ps.push (ldecl.userName.toString, tyStr)
          let concl ← if bodyIsProp then ppExprOneLine body else pure ""
          pure (ps, fs, hs, concl)
      let paramTerms ← params.mapM fun (n, t) =>
        `(InductiveRuleField.mk $(quote n) $(quote t))
      let fieldTerms ← fields.mapM fun (n, t) =>
        `(InductiveRuleField.mk $(quote n) $(quote t))
      let premTerms : Array (TSyntax `term) := premises.map fun h => (quote h : TSyntax `term)
      let entryTerm ← `(InductiveRuleEntry.mk
        $(quote famStr)
        $(quote indName.toString)
        $(quote shortName)
        $(quote ctorName.toString)
        $(quote thmName.toString)
        $(quote doc)
        [$paramTerms,*]
        [$fieldTerms,*]
        [$premTerms,*]
        $(quote conclusion))
      entryTerms := entryTerms.push entryTerm
    let listTerm ← `([$entryTerms,*])
    elabTerm listTerm (some (mkApp (mkConst ``List [0]) (mkConst ``InductiveRuleEntry)))

/-- All expression-typing rules of `HasTyWith`, extracted at compile time. -/
def typingRules : List InductiveRuleEntry :=
  inductiveRules% "typing" Verification.ProgramTyping.HasTyWith Verification.ProgramTyping.HasTyUsing.sound

/-- All derivation-certificate constructors of `Rule`, extracted at compile time. -/
def evidenceRules : List InductiveRuleEntry :=
  inductiveRules% "evidence" Verification.ProgramCertificates.Rule Verification.ProgramCertificates.checkTreeUsing_sound

/-- All arrow-subtyping rules of `CallArrow`, extracted at compile time. -/
def arrowRules : List InductiveRuleEntry :=
  inductiveRules% "arrow" Verification.PositiveRules.CallArrow Verification.PositiveCertificates.checkArrowWith_sound

/-- All arrow-subtyping certificate constructors of `ArrowCert`, extracted at compile time. -/
def arrowCertRules : List InductiveRuleEntry :=
  inductiveRules% "arrowCert" Verification.PositiveCertificates.ArrowCert Verification.PositiveCertificates.checkArrowWith_sound

/-- All heap-expression step evidence constructors of `StepEvidence`, extracted at compile time. -/
def stepEvidenceRules : List InductiveRuleEntry :=
  inductiveRules% "step" Verification.HeapExpressionRules.StepEvidence Verification.HeapExpressionRules.Checker.sound

def encodeField (f : InductiveRuleField) : Json :=
  Json.mkObj [("name", toJson f.name), ("type", toJson f.type)]

def encodeInductiveRule (e : InductiveRuleEntry) : Json :=
  Json.mkObj [
    ("family", toJson e.family),
    ("inductive", toJson e.inductiveDecl),
    ("name", toJson e.name),
    ("declaration", toJson e.declaration),
    ("soundness", toJson e.soundness),
    ("doc", toJson e.doc),
    ("params", Json.arr (e.params.map encodeField).toArray),
    ("fields", Json.arr (e.fields.map encodeField).toArray),
    ("premises", Json.arr (e.premises.map toJson).toArray),
    ("conclusion", toJson e.conclusion)
  ]

def encodeArithRule (e : RuleEntry) : Json :=
  let r := e.rule
  let evKind := match e.evidence with
    | .proved p _ _ => Json.mkObj [("kind", toJson "proved"), ("proof", toJson p.toString)]
    | .assumed cs _ => Json.mkObj [("kind", toJson "assumed"), ("contracts", Json.arr (cs.map toJson).toArray)]
  Json.mkObj [
    ("family", toJson "arithmetic"),
    ("name", toJson r.name),
    ("declaration", toJson e.declaration.toString),
    ("display", toJson (displayText r.display)),
    ("operation", toJson (opText r.op)),
    ("evidence", evKind),
    ("lemmas", Json.arr (e.lemmas.map fun n => toJson n.toString).toArray),
    ("variables", Json.arr (r.variables.map fun (x, role, sort) =>
      Json.mkObj [("var", toJson (varText x)), ("role", toJson (roleText r role)), ("sort", toJson (sortText sort))]).toArray),
    ("constant", match r.right with | .constant c => toJson (constantText c) | _ => Json.null),
    ("premises", Json.arr (r.premises.map fun f => toJson (factBody f)).toArray),
    ("conclusion", Json.arr (r.conclusion.map fun f => toJson (factBody f)).toArray),
    ("atoms", Json.arr (r.atoms.map fun a => toJson (atomText a)).toArray),
    ("effect", Json.arr (r.effect.map fun (g, d) => toJson s!"{regionText g}: {changeText d}").toArray),
    ("allocates", toJson r.allocates)
  ]

/-- **Complete rule catalog JSON**: every rule-bearing inductive in the verifier
plus every arithmetic/string/view/library step rule, exported from a single
compile-time source of truth. -/
def catalogJson : String :=
  let obj := Json.mkObj [
    ("typing", Json.arr (typingRules.map encodeInductiveRule).toArray),
    ("evidence", Json.arr (evidenceRules.map encodeInductiveRule).toArray),
    ("arrow", Json.arr (arrowRules.map encodeInductiveRule).toArray),
    ("arrowCert", Json.arr (arrowCertRules.map encodeInductiveRule).toArray),
    ("step", Json.arr (stepEvidenceRules.map encodeInductiveRule).toArray),
    ("arithmetic", Json.arr (ruleEntries.map encodeArithRule).toArray)
  ]
  obj.compress ++ "\n"

end Verification.RuleExport
