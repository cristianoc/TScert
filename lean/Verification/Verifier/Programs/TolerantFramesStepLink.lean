module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public import Verification.Verifier.Programs.TolerantFramesFootprint
public import Verification.Verifier.Programs.TolerantFramesStore

@[expose] public section

/-! # Tolerant frames: `checkedStep` read as its conditions

`SinglePass.checkedStep` is an `Id.run do` block with early returns. Its
accepting runs are characterized here by the conditions they pass
(`checkedStep_ok`): a copy of a slot at the claim's type, or a step whose
selected output, tree check, result name and store after the step are those
the development's definitions state (`StepAccepted`, over `passTreeCheck`,
`passWholeCheck`, `Checker.normal`, `handedSet`, `passBack`).

The proof walks the block outermost first: three tactics generalize the
outermost `match` discriminant (`gen_discr`), the outermost `if` condition
(`gen_ite`) or the smallest `match` mentioning a local (`gen_match_on`) in
every hypothesis, so each case split reads one decision of the code and its
equation stays a hypothesis. -/

namespace Verification.TolerantFrames
open Verification SinglePass
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates

open Lean Elab Tactic Meta in
/-- Generalize, in every hypothesis, the first discriminant of the outermost
`match` of hypothesis `h`. -/
elab "gen_discr " h:ident " as " x:ident " with " hx:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let env ← getEnv
  let some e := ty.find? (fun e => match e.getAppFn with
      | .const n _ => Meta.isMatcherCore env n
      | _ => false) | throwError "gen_discr: no match"
  let some app ← Lean.Meta.matchMatcherApp? e | throwError "gen_discr: not a matcher application"
  let discr := app.discrs[0]!
  let hyps := (← getLCtx).getFVarIds
  let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := discr, xName? := x.getId, hName? := hx.getId }] hyps
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Generalize, in every hypothesis, the Boolean tested by the outermost `if`
of hypothesis `h`. -/
elab "gen_ite " h:ident " as " x:ident " with " hx:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let some e := ty.find? (fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars) | throwError "gen_ite: no if"
  let cond := e.getArg! 1
  let b := match cond.eq? with
    | some (_, b, _) => b
    | none => cond
  let hyps := (← getLCtx).getFVarIds
  let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := b, xName? := x.getId, hName? := hx.getId }] hyps
  replaceMainGoal [g]

open Lean in
/-- The matcher applications of `e` mentioning `fv`, with no loose bound
variable. -/
private meta partial def matchersOn (env : Environment) (fv : FVarId) (e : Expr) (acc : Array Expr) : Array Expr :=
  let isM := match e.getAppFn with
    | .const n _ => Meta.isMatcherCore env n
    | _ => false
  let acc := if isM && e.containsFVar fv && !e.hasLooseBVars then acc.push e else acc
  match e with
  | .app f a => matchersOn env fv a (matchersOn env fv f acc)
  | .lam _ t b _ | .forallE _ t b _ => matchersOn env fv b (matchersOn env fv t acc)
  | .letE _ t v b _ => matchersOn env fv b (matchersOn env fv v (matchersOn env fv t acc))
  | .mdata _ b | .proj _ _ b => matchersOn env fv b acc
  | _ => acc

open Lean Elab Tactic Meta in
/-- Generalize, in every hypothesis, the smallest `match` of hypothesis `h`
mentioning the local `v`. -/
elab "gen_match_on " h:ident v:ident " as " x:ident " with " hx:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let fv ← Lean.Elab.Tactic.getFVarId v
  let cands ← (matchersOn (← getEnv) fv ty #[]).filterM fun c => do
    return !(← whnf (← inferType c)).isForall
  let some e := cands.foldl (fun (best : Option Expr) c => match best with
      | some b => if c.approxDepth < b.approxDepth then some c else some b
      | none => some c) none | throwError "gen_match_on: no match"
  let hyps := (← getLCtx).getFVarIds
  let (_, _, g) ← (← getMainGoal).generalizeHyp #[{ expr := e, xName? := x.getId, hName? := hx.getId }] hyps
  replaceMainGoal [g]

section StepLink
variable {ι : Type} [DecidableEq ι]

/-! ## `checkedStep` read as its conditions -/


/-- Whether the step reads every fact (`SinglePass.wholeStepOf`). -/
def wholeOf (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Store) : Tm → Bool := SinglePass.wholeStepOf G Γ s

/-- The step's knowledge (`kE`, line 1226) over the facts `materialize`
selects with `whole`. -/
def kOf (G : NormalGraph ι) (c : PointClaim ι) (entry : SinglePass.State) (ms : List Nat) (whole : Bool) :
    HeapKnowledge.Knowledge :=
  IndexWrites.typedKnowledge G c.context
    (KnowledgeExpand.expandLinks (KnowledgeExpand.ctxOf G c.context) (materialize entry c.context.length ms whole).1) ms

/-- The step's context: the claim's refined by the step's facts' safe
integers (`PromiseCalls.intRefine`). -/
def ctxOfStep (G : NormalGraph ι) (c : PointClaim ι) (entry : SinglePass.State) (ms : List Nat) (t : Tm) :
    List (Ty ι) :=
  PromiseCalls.intRefine G c.context (kOf G c entry ms (wholeOf G c.context entry.store t)).indices

/-- The node's sequent, at the step's context. -/
def jOf (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (entry : SinglePass.State) (ms : List Nat) : Sequent ι :=
  ⟨ctxOfStep G c entry ms node.expression, node.expression, c.type⟩

/-- The copy test (lines 1202–1205). -/
def copiedOf (G : NormalGraph ι) (c : PointClaim ι) (entry : SinglePass.State) : Tm → Option Nat
  | .var i => if ((c.context[i]?).any (· == c.type) && (IndexWrites.typeInt G c.context i).isNone) = true then
      entry.names[i]? else none
  | _ => none

/-- The result's name and the next fresh name (`SinglePass.resultName`): a
slot's read keeps the slot's name, a field's read the name its read link
gives. -/
abbrev resultOf (t : Tm) (names : List Nat) (s : Store) (fresh : Nat) : Nat × Nat :=
  SinglePass.resultName t names s fresh

/-- **A step `checkedStep` accepts, read as its conditions**, at the
evidence `effect` the search or the direct call returned, with the read
summaries `sums` the selection, the tree check and the step's checked normal
effect (`Checker.normal`) read: the selected output `out` at the
step's facts `kE`, the tree check (`passTreeCheck`) with the tree only
`requiresTree` accepted `pre`, the result's name, and the store after the
step: where the normal effect is empty, the delta over the handed facts; a writing step's tree checked over every fact
(`passWholeCheck`), its output `out'` selected over every fact, and its delta
after the heap facts it is not handed are dropped. -/
def StepAccepted (G : NormalGraph ι) (images : InstanceImageCheck G) (pc : PassChecker G images)
    (codes : CodeEntry ι → Bool) (c : PointClaim ι) (node : Node) (entry : SinglePass.State) (ms : List Nat)
    (fresh : Nat) (effect : HeapExpressionRules.StepEvidence ι) (sums : List (ReadSummary ι))
    (st : Stepped ι) (allowPoly : Bool := false) (ownedArr : List Nat := []) : Prop :=
  (∃ out pre, (pc.checker.select (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) effect codes sums).value =
      some out ∧
    passTreeCheck pc (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) codes sums effect = some pre ∧
    st.result = (resultOf node.expression entry.names entry.store fresh).1 ∧ st.fresh = (resultOf node.expression entry.names entry.store fresh).2 ∧
    st.copied = false ∧ st.stepEffect = some effect ∧
    ((pc.checker.normal (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) effect codes sums ==
        Footprints.Closed.empty) = true →
      st.store = applyDelta entry.store (materialize entry c.context.length ms (wholeOf G c.context entry.store node.expression)).2.1 out true
        (passBack (materialize entry c.context.length ms (wholeOf G c.context entry.store node.expression)).2.2 entry.names st.result) ∧
      st.stepK = kOf G c entry ms (wholeOf G c.context entry.store node.expression) ∧ st.stepOut = out) ∧
    ((pc.checker.normal (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) effect codes sums ==
        Footprints.Closed.empty) = false →
      ∃ out', passWholeCheck G images (kOf G c entry ms true) codes sums pre = true ∧
        (pc.checker.select (jOf G c node entry ms) (kOf G c entry ms true) effect codes sums).value = some out' ∧
        st.store = applyDelta (entry.store.dropHeap (handedSet (materialize entry c.context.length ms true).2.1).contains)
          (materialize entry c.context.length ms true).2.1 out' true
          (passBack (materialize entry c.context.length ms true).2.2 entry.names st.result) ∧
        st.stepK = (if ctxOfStep G c entry ms node.expression == c.context then kOf G c entry ms true
          else PromiseCalls.withInts (kOf G c entry ms true) (kOf G c entry ms (wholeOf G c.context entry.store node.expression))) ∧
        st.stepOut = out')) ∨
  (allowPoly = true ∧
    ((∃ p, pc.selectChecks = false ∧
        ProgramCertificates.claim p = jOf G c node entry ms ∧
        PolyCalls.polyTree G images (kOf G c entry ms true) codes sums p = true ∧
        st.result = (resultOf node.expression entry.names entry.store fresh).1 ∧
        st.fresh = (resultOf node.expression entry.names entry.store fresh).2 ∧
        st.copied = false ∧ st.stepEffect = some effect ∧ st.stepDeriv = some p ∧
        st.store = applyDelta (entry.store.dropHeap (handedSet (materialize entry c.context.length ms true).2.1).contains)
          (materialize entry c.context.length ms true).2.1 (PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) true
          (passBack (materialize entry c.context.length ms true).2.2 entry.names st.result) ∧
        st.stepK = (if ctxOfStep G c entry ms node.expression == c.context then kOf G c entry ms true
          else PromiseCalls.withInts (kOf G c entry ms true) (kOf G c entry ms (wholeOf G c.context entry.store node.expression))) ∧
        st.stepOut = PolyCalls.polyStepOutput node.expression (kOf G c entry ms true) p) ∨
     (PolyCalls.isScopedMake G c node = true ∧
        st.result = (resultOf node.expression entry.names entry.store fresh).1 ∧
        st.fresh = (resultOf node.expression entry.names entry.store fresh).2 ∧
        st.copied = false ∧ st.store = entry.store ∧
        st.stepK = kOf G c entry ms (wholeOf G c.context entry.store node.expression) ∧
        st.stepOut = {} ∧ st.stepDeriv = none ∧ st.stepEffect = none))) ∨
  ((!ownedArr.isEmpty) = true ∧
    ∃ p, pc.selectChecks = false ∧
      passTree effect = some p ∧
      ProgramCertificates.claim p = jOf G c node entry ms ∧
      PromiseCalls.requiresTree G images (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) codes sums p ownedArr = true ∧
      st.result = (resultOf node.expression entry.names entry.store fresh).1 ∧
      st.fresh = (resultOf node.expression entry.names entry.store fresh).2 ∧
      st.copied = false ∧ st.stepEffect = some effect ∧ st.stepDeriv = some p ∧
      (((ExpressionEffects.selectedEffect p).any PromiseCalls.keepsHeap) = true →
        st.store = applyDelta entry.store (materialize entry c.context.length ms (wholeOf G c.context entry.store node.expression)).2.1
          (PromiseCalls.cleanRequiresOutput G (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) p) true
          (passBack (materialize entry c.context.length ms (wholeOf G c.context entry.store node.expression)).2.2 entry.names st.result) ∧
        st.stepK = kOf G c entry ms (wholeOf G c.context entry.store node.expression) ∧
        st.stepOut = PromiseCalls.cleanRequiresOutput G (jOf G c node entry ms) (kOf G c entry ms (wholeOf G c.context entry.store node.expression)) p) ∧
      (((ExpressionEffects.selectedEffect p).any PromiseCalls.keepsHeap) = false →
        PromiseCalls.requiresTree G images (kOf G c entry ms true) codes sums p ownedArr = true ∧
        st.store = applyDelta (entry.store.dropHeap (handedSet (materialize entry c.context.length ms true).2.1).contains)
          (materialize entry c.context.length ms true).2.1
          (PromiseCalls.cleanRequiresOutput G (jOf G c node entry ms) (kOf G c entry ms true) p) true
          (passBack (materialize entry c.context.length ms true).2.2 entry.names st.result) ∧
        st.stepK = (if ctxOfStep G c entry ms node.expression == c.context then kOf G c entry ms true
          else PromiseCalls.withInts (kOf G c entry ms true) (kOf G c entry ms (wholeOf G c.context entry.store node.expression))) ∧
        st.stepOut = PromiseCalls.cleanRequiresOutput G (jOf G c node entry ms) (kOf G c entry ms true) p))

/-- The tree the pass checks, as `checkedStep` computes it (line 1273–1275). -/
def passTreeCode (effect : HeapExpressionRules.StepEvidence ι) : Option (ProgramCertificates.Evidence ι) :=
  match effect with
  | .slicedRead _ _ _ e _ => some e
  | _ => effect.proof?

omit [DecidableEq ι] in
theorem passTreeCode_eq (e : HeapExpressionRules.StepEvidence ι) : passTreeCode e = passTree e := by
  cases e <;> rfl

theorem passTreeCheck_none {G : NormalGraph ι} {images : InstanceImageCheck G} {pc : PassChecker G images}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {e : HeapExpressionRules.StepEvidence ι}
    (h : (if pc.selectChecks = true then none else passTreeCode e) = none) :
    passTreeCheck pc k codes sums e = some none := by
  unfold passTreeCheck; rw [← passTreeCode_eq, h]

theorem passTreeCheck_tree {G : NormalGraph ι} {images : InstanceImageCheck G} {pc : PassChecker G images}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {e : HeapExpressionRules.StepEvidence ι} {p : ProgramCertificates.Evidence ι}
    (h : (if pc.selectChecks = true then none else passTreeCode e) = some p)
    (ht : (!checkTreeUsing G images p codes sums) = false) :
    passTreeCheck pc k codes sums e = some none := by
  unfold passTreeCheck; rw [← passTreeCode_eq, h]; simp only [Bool.not_eq_false'] at ht; simp [ht]

theorem passTreeCheck_pre {G : NormalGraph ι} {images : InstanceImageCheck G} {pc : PassChecker G images}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {e : HeapExpressionRules.StepEvidence ι} {p : ProgramCertificates.Evidence ι}
    (h : (if pc.selectChecks = true then none else passTreeCode e) = some p)
    (ht : (!checkTreeUsing G images p codes sums) = true)
    (hr : PromiseCalls.requiresTree G images k codes sums p = true) :
    passTreeCheck pc k codes sums e = some (some p) := by
  unfold passTreeCheck; rw [← passTreeCode_eq, h]; simp only [Bool.not_eq_true'] at ht; simp [ht, hr]

theorem wholeCheck_none {G : NormalGraph ι} {images : InstanceImageCheck G} {k : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} : passWholeCheck G images k codes sums none = true := rfl

theorem wholeCheck_some {G : NormalGraph ι} {images : InstanceImageCheck G} {k : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {p : ProgramCertificates.Evidence ι}
    (h : (!PromiseCalls.requiresTree G images k codes sums p) = false) :
    passWholeCheck G images k codes sums (some p) = true := by
  simpa [passWholeCheck] using h

set_option hygiene false in
/-- A leaf of `checkedStep`'s walk: an error leaf closes, a success leaf
names the step's record. -/
macro "close_errors" : tactic => `(tactic| all_goals (try (simp only [pure, Prod.mk.injEq, Except.ok.injEq,
  reduceCtorEq, false_and, and_false] at h)))

set_option hygiene false in
/-- The step's tail after its tree check (`SinglePass.lean` 1311–1347): the
result's name, the preserving delta or the writing step's checks. `TREE` the
proof of `passTreeCheck`, `WHOLE` that of `passWholeCheck`. -/
macro "step_tail_plain " tree:term : tactic => `(tactic| (
  try simp only [Option.isNone_none, Bool.true_and] at h
  gen_ite h as P with hP
  rcases P with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · close_errors
    gen_discr h as WV with hWV
    rcases WV with _ | out' <;> try dsimp only at h
    close_errors
    obtain ⟨rfl, -, rfl⟩ := h
    subst hM hW
    exact ⟨.inl ⟨out, _, hOV, $tree, rfl, rfl, rfl, rfl,
      fun ht => absurd (hP.symm.trans ht) (by decide),
      fun _ => ⟨out', wholeCheck_none, hWV, rfl, rfl, rfl⟩⟩, rfl⟩
  · close_errors
    obtain ⟨rfl, -, rfl⟩ := h
    subst hM hW
    exact ⟨.inl ⟨out, _, hOV, $tree, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, fun hf => absurd (hP.symm.trans hf) (by decide)⟩, rfl⟩))

set_option hygiene false in
macro "step_tail_pre " tree:term : tactic => `(tactic| (
  try simp only [Option.isNone_none, Bool.true_and] at h
  gen_ite h as P with hP
  rcases P with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · gen_ite h as Q with hQ
    rcases Q with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    close_errors
    gen_discr h as WV with hWV
    rcases WV with _ | out' <;> try dsimp only at h
    close_errors
    obtain ⟨rfl, -, rfl⟩ := h
    subst hM hW
    exact ⟨.inl ⟨out, _, hOV, $tree, rfl, rfl, rfl, rfl,
      fun ht => absurd (hP.symm.trans ht) (by decide),
      fun _ => ⟨out', wholeCheck_some hQ, hWV, rfl, rfl, rfl⟩⟩, rfl⟩
  · close_errors
    obtain ⟨rfl, -, rfl⟩ := h
    subst hM hW
    exact ⟨.inl ⟨out, _, hOV, $tree, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, fun hf => absurd (hP.symm.trans hf) (by decide)⟩, rfl⟩))

set_option hygiene false in
macro "step_tail_clean " p:term "," hSC:term "," hPT:term : tactic => `(tactic| (
  try dsimp only at h
  cases hPK : (ExpressionEffects.selectedEffect $p).any PromiseCalls.keepsHeap <;>
    simp only [hPK, Bool.false_eq_true, ite_false, ite_true, Option.orElse_some] at h
  · gen_ite h as CW with hCW
    rcases CW with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · simp only [pure_bind, pure, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      subst hM hW
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCL
      simp only [Bool.not_eq_false'] at hCW
      exact ⟨.inr (.inr ⟨hCL.1.1, $p, $hSC, $hPT, hCL.1.2, hCL.2, rfl, rfl, rfl, rfl, rfl,
        fun ht => absurd (hPK.symm.trans ht) (by decide),
        fun _ => ⟨hCW, rfl, rfl, rfl⟩⟩), rfl⟩
    · close_errors
  · close_errors
    obtain ⟨rfl, -, rfl⟩ := h
    subst hM hW
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCL
    exact ⟨.inr (.inr ⟨hCL.1.1, $p, $hSC, $hPT, hCL.1.2, hCL.2, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl⟩,
      fun hf => absurd (hPK.symm.trans hf) (by decide)⟩), rfl⟩))

set_option hygiene false in
/-- The step from its selected output on (`SinglePass.lean` 1273–1347): the
tree check's outcomes, each followed by the tail. -/
macro "step_rest" : tactic => `(tactic| (
  gen_discr h as TV with hTV
  rcases TV with _ | p <;> try dsimp only at h
  · step_tail_plain (passTreeCheck_none (by rw [PassChecker.withAnswered_selectChecks]; exact hTV))
  · gen_ite h as B with hB
    rcases B with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · step_tail_plain (passTreeCheck_tree (by rw [PassChecker.withAnswered_selectChecks]; exact hTV) hB)
    · gen_ite h as C with hC
      rcases C with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · gen_ite h as CL with hCL
        rcases CL with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · gen_ite h as AP with hAP
          rcases AP with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
          · gen_ite h as SM with hSM
            rcases SM with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
            · close_errors
            · obtain ⟨rfl, -, rfl⟩ := h
              subst hM
              simp only [Bool.and_eq_true] at hSM
              exact ⟨.inr (.inl ⟨hSM.1, .inr ⟨hSM.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), rfl⟩
          · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at h
            try dsimp only at h
            gen_ite h as PW with hPW
            rcases PW with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
            · simp only [pure_bind, pure, Prod.mk.injEq, Except.ok.injEq, Option.orElse_none, Option.orElse_some] at h
              obtain ⟨rfl, -, rfl⟩ := h
              subst hM hW
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hAP
              simp only [Bool.not_eq_false'] at hPW
              refine ⟨.inr (.inl ⟨hAP.1.1, .inl ⟨p, ?_, hAP.1.2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), rfl⟩
              · first
                  | (simp [PassChecker.selectChecks] at hTV; done)
                  | (rw [PassChecker.withAnswered_selectChecks]
                     cases hs : passChecker.selectChecks with
                     | false => rfl
                     | true => simp [hs] at hTV)
              · first
                  | (simp [PassChecker.selectChecks] at hTV; done)
                  | (cases hpc : passChecker with
                     | ordinary _ => simpa [PassChecker.withAnswered, kOf] using hPW
                     | qualified _ _ => simp [hpc, PassChecker.selectChecks] at hTV)
            · close_errors
        · step_tail_clean p,
            (by
              first
                | (simp [PassChecker.selectChecks] at hTV; done)
                | (rw [PassChecker.withAnswered_selectChecks]
                   cases hs : passChecker.selectChecks with
                   | false => rfl
                   | true => simp [hs] at hTV)),
            (by
              rw [← passTreeCode_eq]
              first
                | (simp [PassChecker.selectChecks] at hTV; done)
                | (cases hs : passChecker.selectChecks with
                   | false => simp only [hs, Bool.false_eq_true, ite_false] at hTV; exact hTV
                   | true => simp [hs] at hTV))
      · step_tail_pre (passTreeCheck_pre (by rw [PassChecker.withAnswered_selectChecks]; exact hTV) hB hC)))

variable [Hashable ι] in
/-- A table kept over itself is itself. -/
theorem keepSummaries_self {G : NormalGraph ι} (a : Answered G) : keepSummaries a a = a := by
  cases a
  simp [keepSummaries]

private theorem thunk_eq_pure {α : Type} (t : Thunk α) : t = Thunk.pure t.get := by
  cases t with
  | mk fn => exact congrArg Thunk.mk (funext fun u => by cases u; rfl)

private theorem get_thunk_pure {α : Type} (x : α) : (Thunk.pure x).get = x := rfl

omit [DecidableEq ι] in
private theorem checkResult_map_some_ex {α β : Type} {r : ProgramCertificates.CheckResult ι α} {f : α → β} {b : β}
    (h : (r.map f).value = some b) : (r.map f).exhaustion = none := by
  cases r with
  | mk v ex =>
    simp only [CheckResult.map] at h ⊢
    cases v <;> simp at h ⊢

private theorem ordinaryStepFusedLazy_ex_none {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : HeapKnowledge.Knowledge} {kPre : Thunk HeapKnowledge.Knowledge}
    {p : ProgramCertificates.Evidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {t : Thunk HeapKnowledge.Knowledge} {cbPosts : List (CodeEntry ι)}
    (hv : (PromiseCalls.ordinaryStepFusedLazy G images j k kPre p codes sums cbPosts).1.value = some t) :
    (PromiseCalls.ordinaryStepFusedLazy G images j k kPre p codes sums cbPosts).1.exhaustion = none := by
  unfold PromiseCalls.ordinaryStepFusedLazy at hv ⊢
  exact checkResult_map_some_ex hv

private theorem ordinaryStepFusedLazy_eq_pure {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : HeapKnowledge.Knowledge} {kPre : Thunk HeapKnowledge.Knowledge}
    {p : ProgramCertificates.Evidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {cbPosts : List (CodeEntry ι)} :
    PromiseCalls.ordinaryStepFusedLazy G images j k kPre p codes sums cbPosts =
      let r := PromiseCalls.ordinaryStepFused G images j k kPre p codes sums cbPosts
      (r.1.map Thunk.pure, r.2) := by
  have h := PromiseCalls.ordinaryStepFusedLazy_eq (G := G) (images := images) (j := j) (k := k)
    (kPre := kPre) (p := p) (codes := codes) (sums := sums) (cbPosts := cbPosts)
  cases hL : PromiseCalls.ordinaryStepFusedLazy G images j k kPre p codes sums cbPosts with
  | mk res rest =>
    rw [hL] at h
    rw [← h]
    congr 1
    cases res with
    | mk v ex =>
      cases v with
      | none => rfl
      | some t =>
        have hex : ex = none := by
          have := ordinaryStepFusedLazy_ex_none (by rw [hL])
          rw [hL] at this; exact this
        subst hex
        simp only [CheckResult.map]
        exact congrArg (fun x => CheckResult.mk (some x) none) (thunk_eq_pure t)

set_option maxHeartbeats 600000 in
variable [Hashable ι] [Instantiates ι] in
/-- **`checkedStep` accepting, read as its conditions** (an unfolding of the
pass's code): a copy of a slot at the claim's type, the store unchanged; or a
step with the evidence `effect` the call layers read with the summaries of
`a0` (the answers after the direct call, if any) and the selection with
those of `a1` (after the search, if any), the final answers. -/
theorem checkedStep_ok {G : NormalGraph ι} {images : InstanceImageCheck G} {pool : List (Ty ι)} {fuel : Nat}
    {suggestions : List (Sequent ι)} {index : KnownIndex ι} {codes : CodeEntry ι → Bool}
    {aliases : List (ι × ι)} {passChecker : PassChecker G images} {undefTy : Option (Ty ι)}
    {l : Nat} {node : Node} {c : PointClaim ι} {entry : SinglePass.State} {ms : List Nat} {fresh : Nat}
    {answers : Answered G} {allowPoly : Bool} {ownedArr : List Nat} {searchPreClean : Bool} {st : Stepped ι} {stats : StepStats} {ans : Answered G}
    (h : checkedStep G images pool fuel suggestions index codes aliases passChecker undefTy l node c entry ms fresh
      answers allowPoly ownedArr searchPreClean = (Except.ok st, stats, ans)) :
    (∃ x, copiedOf G c entry node.expression = some x ∧ st.result = x ∧ st.store = entry.store ∧
      st.fresh = fresh ∧ st.copied = true ∧ st.stepK = {} ∧ st.stepOut = {} ∧ ans = answers) ∨
    (copiedOf G c entry node.expression = none ∧
      ∃ (effect : HeapExpressionRules.StepEvidence ι) (a0 a1 : Answered G),
        (a0 = answers ∨
          ∃ adm, a0 = keepSummaries answers (directCall G images (ctxOfStep G c entry ms node.expression)
            node.expression c.type adm undefTy answers).2) ∧
        (a1 = a0 ∨ ∃ k own adm, a1 = keepSummaries a0 (expressionEffectUsing G images pool fuel
          (jOf G c node entry ms) k suggestions index codes aliases passChecker.checker own adm a0).2) ∧
        StepAccepted G (passChecker.withAnswered a1).1 (passChecker.withAnswered a1).2 codes c node entry ms fresh effect a1.summaries.toList st allowPoly ownedArr ∧
        ans = a1) := by
  unfold checkedStep at h
  simp only [Id.run, timedKind, withInspectChoice, PassChecker.stepWhole_eq] at h
  generalize hD : directCall G images (PromiseCalls.intRefine G c.context _) node.expression c.type _ undefTy answers = D at h
  generalize hS : expressionEffectUsing G images pool fuel _ _ suggestions index codes aliases _ _ _ = S at h
  generalize hM : materialize entry c.context.length ms _ = M at h
  generalize hW : materialize entry c.context.length ms true = MW at h
  gen_match_on h D as DO with hDO
  gen_discr h as CP with hCP
  rcases CP with _ | x <;> try dsimp only at h
  rotate_left
  · left
    simp only [pure, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨x, hCP, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  right
  refine ⟨hCP, ?_⟩
  obtain ⟨Df, a0⟩ := DO
  have ha0 : keepSummaries answers a0 = answers ∨
      ∃ adm, keepSummaries answers a0 =
        keepSummaries answers (directCall G images (ctxOfStep G c entry ms node.expression) node.expression c.type adm
          undefTy answers).2 := by
    split at hDO
    · exact .inr ⟨_, by erw [hD, hDO]⟩
    · cases hDO; exact .inl (keepSummaries_self _)
  rcases Df with _ | ⟨e, b⟩ <;> try dsimp only at h
  · generalize hR : S (keepSummaries answers a0) = R at h
    gen_discr h as RV with hRV
    rcases RV with _ | ⟨deriv, effect, searched⟩ <;> try dsimp only at h
    · simp only [Option.isNone_none, Bool.true_and] at h
      gen_ite h as SM with hSM
      rcases SM with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · close_errors
      · obtain ⟨rfl, -, rfl⟩ := h
        subst hM hR
        simp only [Bool.and_eq_true] at hSM
        exact ⟨.ordinary (.node (jOf G c node entry ms) .var []),
          keepSummaries answers a0,
          keepSummaries (keepSummaries answers a0) (S (keepSummaries answers a0)).2,
          ha0,
          .inr ⟨_, _, _, congrArg (fun f => keepSummaries (keepSummaries answers a0) (f (keepSummaries answers a0)).2) hS.symm⟩,
          .inr (.inl ⟨hSM.1, .inr ⟨hSM.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), rfl⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
    gen_discr h as OV with hOV
    rcases OV with _ | out <;> try dsimp only at h
    · close_errors
    subst hR
    refine ⟨effect, keepSummaries answers a0, keepSummaries (keepSummaries answers a0) (S (keepSummaries answers a0)).2,
      ha0, .inr ⟨_, _, _, congrArg (fun f => keepSummaries (keepSummaries answers a0) (f (keepSummaries answers a0)).2)
        hS.symm⟩, ?_⟩
    step_rest
  · cases passChecker with
    | ordinary cbPosts =>
      dsimp only at h
      rw [ordinaryStepFusedLazy_eq_pure, PromiseCalls.ordinaryStepFused_eq rfl] at h
      dsimp only at h
      gen_discr h as RV with hRV
      rcases RV with _ | ⟨deriv, effect, searched⟩ <;> try dsimp only at h
      · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at h
        close_errors
      simp only [CheckResult.map, Option.map_map, Option.map_eq_some_iff, Function.comp_apply,
        get_thunk_pure, Prod.mk.injEq] at hRV
      obtain ⟨out, hOV, -, rfl, rfl⟩ := hRV
      simp only [Option.isSome_some, ite_true] at h
      refine ⟨.ordinary e, keepSummaries answers a0, keepSummaries answers a0, ha0, .inl rfl, ?_⟩
      cases hT : checkTreeUsing G ((keepSummaries answers a0).images images) e codes (keepSummaries answers a0).summaries.toList with
      | true =>
        simp only [hT, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
        split at h
        · rename_i hP
          close_errors
          obtain ⟨rfl, -, rfl⟩ := h
          subst hM hW
          exact ⟨.inl ⟨out, _, hOV, passTreeCheck_tree (p := e) rfl (by simp [PassChecker.withAnswered, hT]), rfl, rfl, rfl, rfl,
            fun _ => ⟨rfl, rfl, rfl⟩, fun hf => absurd (hP.symm.trans hf) (by decide)⟩, rfl⟩
        · rename_i hP
          close_errors
          gen_discr h as WV with hWV
          rcases WV with _ | out' <;> try dsimp only at h
          close_errors
          obtain ⟨rfl, -, rfl⟩ := h
          subst hM hW
          exact ⟨.inl ⟨out, _, hOV, passTreeCheck_tree (p := e) rfl (by simp [PassChecker.withAnswered, hT]), rfl, rfl, rfl, rfl,
            fun ht => absurd ht hP, fun _ => ⟨out', wholeCheck_none, hWV, rfl, rfl, rfl⟩⟩, rfl⟩
      | false =>
        simp only [hT, Bool.false_eq_true, ite_false] at h
        gen_ite h as C with hC
        rcases C with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
        · have hR : PromiseCalls.requiresTree G ((keepSummaries answers a0).images images)
              (IndexWrites.typedKnowledge G c.context
                (KnowledgeExpand.expandLinks (KnowledgeExpand.ctxOf G c.context) M.fst) ms)
              codes (keepSummaries answers a0).summaries.toList e = true := by
            simpa using hC
          simp only [hR, ite_true] at h
          split at h
          · rename_i hP
            close_errors
            obtain ⟨rfl, -, rfl⟩ := h
            subst hM hW
            exact ⟨.inl ⟨out, _, hOV, passTreeCheck_pre (p := e) rfl (by simp [PassChecker.withAnswered, hT]) hR, rfl, rfl, rfl, rfl,
              fun _ => ⟨rfl, rfl, rfl⟩, fun hf => absurd (hP.symm.trans hf) (by decide)⟩, rfl⟩
          · rename_i hP
            gen_ite h as Q with hQ
            rcases Q with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
            close_errors
            gen_discr h as WV with hWV
            rcases WV with _ | out' <;> try dsimp only at h
            close_errors
            obtain ⟨rfl, -, rfl⟩ := h
            subst hM hW
            exact ⟨.inl ⟨out, _, hOV, passTreeCheck_pre (p := e) rfl (by simp [PassChecker.withAnswered, hT]) hR, rfl, rfl, rfl, rfl,
              fun ht => absurd ht hP, fun _ => ⟨out', wholeCheck_some hQ, hWV, rfl, rfl, rfl⟩⟩, rfl⟩
        · try dsimp only at h
          gen_ite h as CL with hCL
          rcases CL with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
          · gen_ite h as AP with hAP
            rcases AP with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
            · close_errors
            · try dsimp only at h
              gen_ite h as PW with hPW
              rcases PW with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
              · simp only [pure, Option.orElse_none, Option.orElse_some] at h
                obtain ⟨rfl, -, rfl⟩ := h
                subst hM hW
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hAP
                simp only [Bool.not_eq_false'] at hPW
                exact ⟨.inr (.inl ⟨hAP.1.1, .inl ⟨e, rfl, hAP.1.2, hPW, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩), rfl⟩
              · close_errors
          · step_tail_clean e, rfl, rfl
    | qualified s o =>
      dsimp only at h
      gen_discr h as RV with hRV
      rcases RV with _ | ⟨deriv, effect, searched⟩ <;> try dsimp only at h
      · simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at h
        close_errors
      simp only [CheckResult.map, Option.map_eq_some_iff, Prod.mk.injEq] at hRV
      obtain ⟨out, hOV, -, rfl, rfl⟩ := hRV
      simp only [Option.isSome_some, ite_true] at h
      refine ⟨.ordinary e, keepSummaries answers a0, keepSummaries answers a0, ha0, .inl rfl, ?_⟩
      step_rest

end StepLink
end Verification.TolerantFrames
