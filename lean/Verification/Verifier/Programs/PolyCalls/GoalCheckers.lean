module

public import Verification.Verifier.Programs.PolyCalls.EntryCheckers

@[expose] public section

namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 9b: `extractCbArrowUnique`, `polyApp`/`polyTree`, and Goal node checkers -/

/-- Extract the unique `(receiver, arguments, result)` contract of a callback
parameter type `S` in `G` (returning `some (rc, args, res)` iff `S` is plain,
every clause of `S` is `undefined`, `null`, or a single-row callable with
receiver `rc`, arguments `args`, and result `res`, and at least one callable
clause exists). -/
def extractCbArrowUnique {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) :
    Option (Ty ι × List (Ty ι) × Ty ι) :=
  if !(S.all fun i => G.plain i) then none
  else
    let cls := S.flatMap G.clauses
    let arrowOf : PositiveNormalization.Clause (Ty ι) → Option (CallEffects.Arrow (Ty ι))
      | .arrs [a] [] => some a
      | .callable _ _ [a] [] _ => some a
      | _ => none
    let okClauses := cls.all fun c =>
      match c with
      | .undef | .nul => true
      | _ => (arrowOf c).isSome
    if !okClauses then none
    else
      match cls.findSome? arrowOf with
      | none => none
      | some a0 =>
        if cls.all fun c =>
            match arrowOf c with
            | none => true
            | some a => a.receiver == a0.receiver && a.arguments == a0.arguments && a.result == a0.result
        then some (a0.receiver, a0.arguments, a0.result)
        else none

theorem extractCbArrowUnique_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (S : Ty ι) :
    extractCbArrowUnique (reassign G η) S = extractCbArrowUnique G S := by
  rfl

theorem extractCbArrowUnique_exists {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {S rc res : Ty ι} {args : List (Ty ι)} {X : Ty ι → Fam}
    (h : extractCbArrowUnique G S = some (rc, args, res)) :
    cbSigOf G X S (interT undefT (X rc)) (ArgsShort (args.map X)) (X res) := by
  unfold extractCbArrowUnique at h
  split at h
  · cases h
  · rename_i hplain
    have hplain' : (S.all fun i => G.plain i) = true := by
      cases hp : (S.all fun i => G.plain i) with
      | true => rfl
      | false => rw [hp] at hplain; exact absurd rfl hplain
    dsimp only at h
    split at h
    · cases h
    · rename_i hok
      have hok' := List.all_eq_true.mp (by
        cases ho : ((S.flatMap G.clauses).all _) with
        | true => rfl
        | false => rw [ho] at hok; exact absurd rfl hok)
      split at h
      · cases h
      · rename_i a0 ha0
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨hplain', fun c hc => ?_, ?_⟩
          · have h1 := hok' c hc
            cases c with
            | undef => exact .inl rfl
            | nul => exact .inr (.inl rfl)
            | arrs L rest =>
              cases L with
              | nil => simp at h1
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => exact .inr (.inr ⟨a, .inl rfl⟩)
                  | cons _ _ => simp at h1
                | cons _ _ => simp at h1
            | callable p r L rest m =>
              cases L with
              | nil => simp at h1
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => exact .inr (.inr ⟨a, .inr ⟨p, r, m, rfl⟩⟩)
                  | cons _ _ => simp at h1
                | cons _ _ => simp at h1
            | _ => simp at h1
          · obtain ⟨c, hc, hfc⟩ := List.exists_of_findSome?_eq_some ha0
            refine ⟨c, hc, a0, ?_, rfl, rfl, rfl⟩
            cases c with
            | arrs L rest =>
              cases L with
              | nil => simp at hfc
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => simp at hfc; subst hfc; exact .inl rfl
                  | cons _ _ => simp at hfc
                | cons _ _ => simp at hfc
            | callable p r L rest m =>
              cases L with
              | nil => simp at hfc
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => simp at hfc; subst hfc; exact .inr ⟨p, r, m, rfl⟩
                  | cons _ _ => simp at hfc
                | cons _ _ => simp at hfc
            | _ => simp at hfc
        · cases h

theorem extractCbArrowUnique_unique {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {S rc res : Ty ι} {args : List (Ty ι)} {X : Ty ι → Fam} {rc' res' : Fam} {acc' : ArgFam}
    (h : extractCbArrowUnique G S = some (rc, args, res))
    (hsig : cbSigOf G X S rc' acc' res') :
    rc' = interT undefT (X rc) ∧ acc' = ArgsShort (args.map X) ∧ res' = X res := by
  obtain ⟨_, _, c, hc, a, hca, rfl, rfl, rfl⟩ := hsig
  unfold extractCbArrowUnique at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i a0 _
        split at h
        · rename_i hall
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := List.all_eq_true.mp hall c hc
          rcases hca with rfl | ⟨p, r, m, rfl⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rw [h1.1.1, h1.1.2, h1.2]; exact ⟨rfl, rfl, rfl⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rw [h1.1.1, h1.1.2, h1.2]; exact ⟨rfl, rfl, rfl⟩
        · cases h

/-- Polymorphic `.app` derivation check (`allowPoly := true`, `allowRequires := true`),
mirroring `PromiseCalls.requiresApp`. -/
@[nospecialize] def polyApp {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ProgramCertificates.Evidence ι → Bool
  | .node j (.app eff) ps =>
    eff.poly.isSome &&
    (ps.all fun p => ExpressionEffects.valueTerm (ProgramCertificates.claim p).term &&
      checkScope (ProgramCertificates.claim p).context.length (ProgramCertificates.claim p).term) &&
    decide (ProgramCertificates.LocalUsing G images j (.app eff)
      (ps.map ProgramCertificates.claim) codes (sums := sums)
      (allowRequires := true) (allowPoly := true)) &&
    ps.attach.all (fun p => ProgramCertificates.checkTreeUsing G images p.val codes sums) &&
    ((eff.requires.isNone && eff.pre.isEmpty && eff.preClean.isEmpty) ||
      PromiseCalls.preconditionHolds (HeapKnowledge.unguardedByTypes G j.context k) eff j.term)
  | _ => false

/-- Polymorphic `.app` derivation, optionally wrapped in `.sub`. -/
@[nospecialize] def polyTree {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ProgramCertificates.Evidence ι → Bool
  | .node j (.sub c) [p] =>
    decide (ProgramCertificates.LocalUsing G images j (.sub c) [ProgramCertificates.claim p] codes (sums := sums)) &&
      polyApp G images k codes sums p
  | p => polyApp G images k codes sums p

theorem polyApp_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) :
    polyApp (reassign G η) (images.reassign η) k codes sums p =
      polyApp G images k codes sums p := by
  cases p with
  | node j r ps =>
    cases r with
    | app eff =>
      unfold polyApp
      have hl := Parametricity.LocalRequires_reassign (G := G) (η := η) (images := images)
        j (.app eff) (ps.map ProgramCertificates.claim) codes sums true true
      have hp : ps.attach.all (fun x => ProgramCertificates.checkTreeUsing (reassign G η) (images.reassign η) x.val codes sums) =
          ps.attach.all (fun x => ProgramCertificates.checkTreeUsing G images x.val codes sums) := by
        congr 1; funext x; exact Parametricity.checkTree_reassign (G := G) (η := η) (images := images) x.val codes sums
      have hu := Parametricity.unguardedByTypes_reassign (G := G) (η := η) j.context k
      simp only [hl, hp, hu]
    | _ => rfl

theorem polyTree_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) :
    polyTree (reassign G η) (images.reassign η) k codes sums p =
      polyTree G images k codes sums p := by
  cases p with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons q rest =>
        cases rest with
        | nil =>
          simp only [polyTree, polyApp_reassign]
          have hl := Parametricity.Local_reassign (G := G) (η := η) (images := images)
            j (.sub c) [ProgramCertificates.claim q] codes sums
          simp only [hl]
        | cons _ _ => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _
      | nil => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _
    | _ => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _

/-- Output knowledge of a polymorphic call step checked via `polyTree`:
`ordinaryOutput k` extended with the selected signature's declared `@ensures`
facts (`PromiseCalls.ensuresAtoms`), guaranteed on normal exit by `PolyPromiseWith`. -/
def polyStepOutput {ι : Type} (t : Tm) (k : HeapKnowledge.Knowledge)
    (p : ProgramCertificates.Evidence ι) : HeapKnowledge.Knowledge :=
  let base := HeapExpressionRules.ordinaryOutput k
  match ExpressionEffects.selectedEffect p with
  | some eff =>
    if eff.schema.normal.facts.isEmpty then base
    else HeapKnowledge.dischargeGuards { base with indices := base.indices ++ PromiseCalls.ensuresAtoms eff t }
  | none => base

/-- Extract the `(receiver, arguments, result)` types from an `.app` derivation
(peeling optional `.sub` wrappers). -/
def cbDerivSig {ι : Type} : ProgramCertificates.Evidence ι → Option (Ty ι × List (Ty ι) × Ty ι)
  | .node _ (.sub _) [p] => cbDerivSig p
  | .node j (.app _) (_ :: jr :: jas) =>
      some ((ProgramCertificates.claim jr).type, jas.map (fun p => (ProgramCertificates.claim p).type), j.type)
  | _ => none

/-- Whether an inline closure's row `(receiver, arguments, result)` matches a
callback signature `(rc, args, res)` in `G`: exact receiver, arguments a prefix
of `args` (JS callbacks may omit trailing parameters), and result semantically
contained in `res` (equal, label-subset, or plain clause subsumption including
`.top` and `sourceClause → .source`, e.g. `undefined ≤ void`). -/
@[nospecialize] def cbRowMatches {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (e : CodeEntry ι)
    (sig : Ty ι × List (Ty ι) × Ty ι) : Bool :=
  e.row.receiver == sig.1 &&
  e.row.arguments.length ≤ sig.2.1.length &&
  e.row.arguments == sig.2.1.take e.row.arguments.length &&
  (e.row.result == sig.2.2 ||
   e.row.result.all (fun l => sig.2.2.contains l) ||
   (e.row.result.all (fun l => G.plain l) && sig.2.2.all (fun l => G.plain l) &&
     (e.row.result.flatMap G.clauses).all fun cl =>
       (sig.2.2.flatMap G.clauses).contains cl ||
       (sig.2.2.flatMap G.clauses).contains .top ||
       (PositiveNormalization.sourceClause cl && (sig.2.2.flatMap G.clauses).contains .source)))

theorem cbRowMatches_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (e : CodeEntry ι) (sig : Ty ι × List (Ty ι) × Ty ι) :
    cbRowMatches (reassign G η) e sig = cbRowMatches G e sig := rfl

private theorem argsT_take {As : List Fam} {k : Nat} {W : WorldT k} {args : List Tm}
    (h : ArgsT As k W args) : ∀ m, ArgsT (As.take m) k W (args.take m) := by
  induction As generalizing args with
  | nil =>
    cases args with
    | nil => intro _; simp [ArgsT]
    | cons _ _ => exact h.elim
  | cons A rest ih =>
    cases args with
    | nil => exact h.elim
    | cons a tl =>
      intro m
      cases m with
      | zero => trivial
      | succ m' => exact ⟨h.1, ih h.2 m'⟩

private theorem argsShort_take {Ps : List Fam} {k : Nat} {W : WorldT k} {args : List Tm} {m : Nat}
    (hm : m ≤ Ps.length) (h : ArgsShort Ps k W args) :
    ArgsShort (Ps.take m) k W (args.take m) := by
  obtain ⟨hlen, hT, hdrop⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · have h1 := argsT_take hT m
    have htake : (Ps.take m).take (args.take m).length = (Ps.take args.length).take m := by
      simp [List.take_take, Nat.min_comm]
    rw [htake]
    exact h1
  · intro A hA
    have hmem : A ∈ Ps.drop args.length := by
      by_cases hle : args.length ≤ m
      · have hmin : (args.take m).length = args.length := by simp; omega
        rw [hmin] at hA
        have : (Ps.take m).drop args.length = (Ps.drop args.length).take (m - args.length) := List.drop_take
        rw [this] at hA
        exact List.mem_of_mem_take hA
      · have hmin : (args.take m).length = m := by simp; omega
        rw [hmin, List.drop_eq_nil_of_le (by simp; omega)] at hA
        cases hA
    exact hdrop A hmem

theorem cbRowMatches_result {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {e : CodeEntry ι}
    {rc res : Ty ι} {args : List (Ty ι)}
    (h : cbRowMatches G e (rc, args, res) = true) :
    e.row.receiver = rc ∧
    (∀ n W xs, ArgsShort (args.map (meaning G)) n W xs →
      ArgsShort (e.row.arguments.map (meaning G)) n W (xs.take e.row.arguments.length)) ∧
    ∀ n W u, meaning G e.row.result n W u → meaning G res n W u := by
  simp only [cbRowMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hrc, hlen⟩, hpref⟩, hres⟩ := h
  refine ⟨hrc, fun n W xs hxs => ?_, fun n W u hu => ?_⟩
  · have hmap : e.row.arguments.map (meaning G) = (args.map (meaning G)).take e.row.arguments.length := by
      simpa [List.map_take] using congrArg (List.map (meaning G)) hpref
    rw [hmap]
    exact argsShort_take (by simpa using hlen) hxs
  · rcases hres with (heq | hsub) | ⟨⟨hplA, _⟩, hcl⟩
    · rwa [heq] at hu
    · obtain ⟨l, hl, hlu⟩ := hu
      exact ⟨l, hsub l hl, hlu⟩
    · rcases PositiveRules.mixed_cases (η := G.env) hu with ⟨c, hc, hcu⟩ | ⟨i, hi, hnp, _⟩
      · have hc_mem : c ∈ e.row.result.flatMap G.clauses := hc
        rcases hcl c hc_mem with (hin | htop) | ⟨hsc, hsrc⟩
        · exact PositiveRules.expand_sem_mpr ⟨c, hin, hcu⟩
        · exact PositiveRules.expand_sem_mpr
            ⟨.top, htop, ⟨(meaning_value hu), PositiveGraphs.builtinInvariant_of_withoutInvariant rfl _ _ _⟩⟩
        · have hval := PositiveNormalization.clauseIn_sound (q := .source)
            (by simpa [PositiveNormalization.clauseIn] using hsc) hcu.1
          have hinv : PositiveGraphs.builtinInvariant G (builtinValues G) .source n W u := by
            cases hci : c.carriesInvariant with
            | true =>
              have hbi := hcu.2
              unfold PositiveGraphs.builtinInvariant at hbi ⊢
              rw [hci] at hbi
              cases hgb : G.builtins <;>
                (simp only [hgb, PositiveNormalization.Clause.carriesInvariant, ↓reduceIte] at hbi ⊢; exact hbi)
            | false =>
              have hnt : c ≠ .top := by rintro rfl; simp [PositiveNormalization.sourceClause] at hsc
              exact PositiveGraphs.builtinInvariant_of_not_plain
                (PositiveNormalization.semWithArgs_not_plain hnt hci hcu.1)
          exact PositiveRules.expand_sem_mpr ⟨.source, hsrc, ⟨hval, hinv⟩⟩
      · exact absurd (hplA i hi) (by simp [hnp])

/-- Extract the callee's parameter types `(jas.map Sequent.type)` from a `polyTree`
derivation (peeling one `.sub` if present). -/
def polyDerivParamTys {ι : Type} : ProgramCertificates.Evidence ι → Option (List (Ty ι))
  | .node _ (.sub _) [p] => polyDerivParamTys p
  | .node _ (.app _) (_ :: _ :: jas) => some (jas.map fun p => (ProgramCertificates.claim p).type)
  | _ => none

/-- Extract the argument slot mapping `calleeRowPos ↦ callerSlot` for an `.invoke`
expression: position `0` is the receiver slot (if `.var`), position `i + 1` is
`args[i]` (if `.var`). -/
def callArgSlotOf (expr : Tm) (pos : Nat) : Option Nat :=
  match expr with
  | .invoke _ recv args =>
    match pos with
    | 0 => match recv with | .var s => some s | _ => none
    | i + 1 => match args[i]? with | some (.var s) => some s | _ => none
  | _ => none

/-- Whether a call argument term at position `pos` is guaranteed to evaluate to
`null` or `undefined` (omitted, literal `.nul`/`.undef`, or a variable whose
plain type contains only `null`/`undefined`). -/
def callArgIsEmpty {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (expr : Tm) (pos : Nat) : Bool :=
  let checkTm : Tm → Bool
    | .nul | .undef => true
    | .var s =>
      let T := ctx.getD s []
      s < ctx.length && (T.all fun i => G.plain i) && isUndefOrNulTy G T
    | _ => false
  match expr with
  | .invoke _ recv args =>
    match pos with
    | 0 => checkTm recv
    | i + 1 => match args[i]? with | none => true | some t => checkTm t
  | _ => false

theorem callArgIsEmpty_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (expr : Tm) (pos : Nat) :
    callArgIsEmpty (reassign G η) ctx expr pos = callArgIsEmpty G ctx expr pos := by
  have hplain : ∀ i, (reassign G η).plain i = G.plain i := fun _ => rfl
  unfold callArgIsEmpty
  cases expr with
  | invoke _ recv args =>
    cases pos with
    | zero => cases recv <;> simp [isUndefOrNulTy_reassign, hplain]
    | succ i =>
      cases args[i]? with
      | none => rfl
      | some t => cases t <;> simp [isUndefOrNulTy_reassign, hplain]
  | _ => rfl

/-- Remap every entry of `sp` through `f`, dropping any entry rooted at a
position `pos` with `isEmpty pos = true` (e.g., an omitted or `null`/`undefined`
call argument whose fields, spine, cells, and reach are empty). -/
def mapEffectSpecWithEmpty (f : Nat → Option Nat) (isEmpty : Nat → Bool)
    (sp : EffectSpec) : Option EffectSpec := do
  let entries ← sp.entries.foldrM (fun (r, c) acc =>
    match effectRegionRoot r with
    | some pos =>
      if isEmpty pos then some acc
      else (mapEffectRegion f r).map fun r' => (r', c) :: acc
    | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) []
  pure { entries := entries, dflt := sp.dflt }

theorem mapEffectSpecWithEmpty_bnd {f : Nat → Option Nat} {isEmpty : Nat → Bool}
    {sp sp' : EffectSpec}
    (hm : mapEffectSpecWithEmpty f isEmpty sp = some sp') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat)
    (hempty : ∀ x, isEmpty x = true → ∀ r, effectRegionRoot r = some x → r.mem modLoc ρ₁ h l = false) :
    sp'.bnd modLoc ρ₂ h l = sp.bnd modLoc ρ₁ h l := by
  unfold mapEffectSpecWithEmpty at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  have hcov : ({ entries := entries', dflt := sp.dflt } : EffectSpec).cov modLoc ρ₂ h l =
      sp.cov modLoc ρ₁ h l := by
    simp only [EffectSpec.cov]
    have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
        es.foldrM (fun (r, c) acc =>
          match effectRegionRoot r with
          | some pos =>
            if isEmpty pos then some acc
            else (mapEffectRegion f r).map fun r' => (r', c) :: acc
          | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) [] = some es' →
        (es'.filter (fun p => p.1.mem modLoc ρ₂ h l)).map Prod.snd =
        (es.filter (fun p => p.1.mem modLoc ρ₁ h l)).map Prod.snd := by
      intro es
      induction es with
      | nil => intro es' h1; cases h1; rfl
      | cons e rest ih =>
        intro es' h1
        obtain ⟨r, c⟩ := e
        simp only [List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
        obtain ⟨acc, hacc, hstep⟩ := h1
        cases hrt : effectRegionRoot r with
        | some pos =>
          rw [hrt] at hstep; dsimp only at hstep
          cases he : isEmpty pos with
          | true =>
            rw [he] at hstep
            simp only [↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hfalse := hempty pos he r hrt
            simp only [List.filter_cons, hfalse]
            exact ih acc hacc
          | false =>
            rw [he] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
            obtain ⟨r', hr', rfl⟩ := hstep
            have hr_mem := mapEffectRegion_mem hr' hρ modLoc h l
            simp only [List.filter_cons, hr_mem]
            split <;> simp [ih acc hacc]
        | none =>
          rw [hrt] at hstep; dsimp only at hstep
          simp only [Option.map_eq_some_iff] at hstep
          obtain ⟨r', hr', rfl⟩ := hstep
          have hr_mem := mapEffectRegion_mem hr' hρ modLoc h l
          simp only [List.filter_cons, hr_mem]
          split <;> simp [ih acc hacc]
    exact go sp.entries entries' hent
  simp [EffectSpec.bnd, hcov]

theorem mapEffectSpecWithEmpty_dflt_hasModState_iff {f : Nat → Option Nat} {isEmpty : Nat → Bool}
    {sp sp' : EffectSpec} (hm : mapEffectSpecWithEmpty f isEmpty sp = some sp') :
    sp'.dflt = sp.dflt ∧ sp'.hasModState = sp.hasModState := by
  unfold mapEffectSpecWithEmpty at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  refine ⟨rfl, ?_⟩
  simp only [EffectSpec.hasModState]
  have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
      es.foldrM (fun (r, c) acc =>
        match effectRegionRoot r with
        | some pos =>
          if isEmpty pos then some acc
          else (mapEffectRegion f r).map fun r' => (r', c) :: acc
        | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) [] = some es' →
      es'.any (fun (R, c) => R == .modState && c != .keep) =
      es.any (fun (R, c) => R == .modState && c != .keep) := by
    intro es
    induction es with
    | nil => intro es' h1; cases h1; rfl
    | cons e rest ih =>
      intro es' h1
      obtain ⟨r, c⟩ := e
      simp only [List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨acc, hacc, hstep⟩ := h1
      cases hrt : effectRegionRoot r with
      | some pos =>
        rw [hrt] at hstep; dsimp only at hstep
        have hnotMod : (r == .modState) = false := by
          cases r <;> simp [effectRegionRoot] at hrt ⊢
        cases he : isEmpty pos with
        | true =>
          rw [he] at hstep
          simp only [↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          simp only [List.any_cons, hnotMod, Bool.false_and, Bool.false_or]
          exact ih acc hacc
        | false =>
          rw [he] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
          obtain ⟨r', hr', rfl⟩ := hstep
          have hnotMod' : (r' == .modState) = false := by
            cases r with
            | modState | fields => simp [effectRegionRoot] at hrt
            | base b =>
              simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | reach _ _ =>
              simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
          simp only [List.any_cons, hnotMod, hnotMod', Bool.false_and, Bool.false_or]
          exact ih acc hacc
      | none =>
        rw [hrt] at hstep; dsimp only at hstep
        simp only [Option.map_eq_some_iff] at hstep
        obtain ⟨r', hr', rfl⟩ := hstep
        have hmodEq : (r' == .modState) = (r == .modState) := by
          cases r with
          | modState => cases hr'; rfl
          | fields => cases hr'; rfl
          | base b =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | reach _ _ => simp [effectRegionRoot] at hrt
        simp only [List.any_cons, hmodEq, ih acc hacc]
  exact go sp.entries entries' hent

/-- Map a callee's `EffectSpec` to caller slots at an `.invoke` node, dropping
any entry rooted at an omitted or `null`/`undefined` actual argument. -/
def mapCallEffectSpec {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (expr : Tm) (sp : EffectSpec) : Option EffectSpec :=
  mapEffectSpecWithEmpty (callArgSlotOf expr) (callArgIsEmpty G ctx expr) sp

theorem mapCallEffectSpec_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (expr : Tm) (sp : EffectSpec) :
    mapCallEffectSpec (reassign G η) ctx expr sp = mapCallEffectSpec G ctx expr sp := by
  unfold mapCallEffectSpec
  have h : callArgIsEmpty (reassign G η) ctx expr = callArgIsEmpty G ctx expr := by
    funext pos; exact callArgIsEmpty_reassign G η ctx expr pos
  rw [h]

theorem rootedRegion_mem_false_of_nullish {ρ : Env} {pos : Nat} {r : EffectRegion}
    (hrt : effectRegionRoot r = some pos) (hnull : ρ pos = .undef ∨ ρ pos = .nul)
    (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r.mem modLoc ρ h l = false := by
  have hread_cons : ∀ hd tl, HeapKnowledge.readPath h (ρ pos) (hd :: tl) = none := by
    intro hd tl; rcases hnull with h0 | h0 <;> simp [HeapKnowledge.readPath, h0]
  have hsc_nil : Footprints.spineCells h (ρ pos) = [] := by
    rcases hnull with h0 | h0 <;>
      simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, HeapKnowledge.descriptorSpine, h0]
  cases r with
  | modState | fields => simp [effectRegionRoot] at hrt
  | reach x acc =>
    simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
    simp only [EffectRegion.mem, CallEffects.reachMem, List.any_eq_false]
    intro e _
    have hrv : ∀ p u, u ∈ CallEffects.reachVals h (ρ x) p → u = .undef ∨ u = .nul := by
      intro p
      cases p with
      | nil => intro u hu; simp [CallEffects.reachVals] at hu; subst hu; exact hnull
      | cons step rest =>
        intro u hu
        simp only [CallEffects.reachVals, List.foldl_cons] at hu
        have hstep_nil : CallEffects.stepVal h step (ρ x) = [] := by
          unfold CallEffects.stepVal
          split
          · simp [hsc_nil]
          · rcases hnull with h0 | h0 <;> simp [Footprints.fieldsOf, h0]
        have hfold_nil : ∀ (ps : List String), ps.foldl (fun vs s => vs.flatMap (CallEffects.stepVal h s)) [] = [] := by
          intro ps; induction ps with | nil => rfl | cons _ _ ih' => simpa using ih'
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hstep_nil, hfold_nil] at hu
        cases hu
    intro h1
    obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp h1
    have hlocs_nil : CallEffects.accEntryLocs h e u = [] := by
      rcases hrv e.path u hu with rfl | rfl <;>
        simp [CallEffects.accEntryLocs, Footprints.fieldsOf, Footprints.spineCells,
          Footprints.entriesAt, HeapKnowledge.descriptorSpine]
    simp [hlocs_nil] at hcu
  | base b =>
    cases b with
    | field x k =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, Footprints.fieldsOf, h0]
    | fields x =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, Footprints.fieldLocs, Footprints.fieldsOf, h0]
    | cells x =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp [EffectRegion.mem, Region.mem, hsc_nil]
    | path x p k =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, Footprints.fieldsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | pathFields x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;>
          simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, Footprints.fieldLocs, Footprints.fieldsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | pathCells x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hsc_nil]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | spine x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;>
          simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, HeapKnowledge.elementsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | elemSpines x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hsc_nil]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | viewBuffer _ _ | cls _ | allFields | all => simp [effectRegionRoot, Confinement.regionRootOf] at hrt

theorem callArgIsEmpty_mem_false {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {ctx : List (Ty ι)} {fn recv : Tm} {argTms : List Tm} {n : Nat} {W : WorldT n}
    {ρ : Env} (he : ProgramTyping.EnvOk G ctx ρ n W)
    {pos : Nat} (hempty : callArgIsEmpty G ctx (.invoke fn recv argTms) pos = true)
    {r : EffectRegion} (hrt : effectRegionRoot r = some pos)
    (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r.mem modLoc (CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ))) h l = false := by
  have hcheck : ∀ t, (match t with
      | .nul | .undef => true
      | .var s =>
        let T := ctx.getD s []
        s < ctx.length && (T.all fun i => G.plain i) && isUndefOrNulTy G T
      | _ => false) = true →
      instantiate 0 ρ t = .undef ∨ instantiate 0 ρ t = .nul := by
    intro t ht
    cases t with
    | nul => exact .inr rfl
    | undef => exact .inl rfl
    | var s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hs, hpl⟩, hnu⟩ := ht
      have hty := he.2 s _ (List.getElem?_eq_getElem hs)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hpl hnu
      exact isUndefOrNulTy_sound hpl hnu hty
    | _ => simp at ht
  have hnull : CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos = .undef ∨
      CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos = .nul := by
    cases pos with
    | zero =>
      simp only [callArgIsEmpty] at hempty
      simpa [CallEffects.callEnv] using hcheck recv hempty
    | succ i =>
      simp only [callArgIsEmpty] at hempty
      cases hget : argTms[i]? with
      | none =>
        simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget]
      | some t =>
        rw [hget] at hempty
        have hgetm : (argTms.map (instantiate 0 ρ))[i]? = some (instantiate 0 ρ t) := by
          simp [hget]
        simpa [CallEffects.callEnv, List.getD_eq_getElem?_getD, hgetm] using hcheck t hempty
  exact rootedRegion_mem_false_of_nullish hrt hnull modLoc h l

/-- Map `sp.pe.own` to current CFG slots at node `l`, dropping any entry whose
root is not in `sp.links` (a sound under-approximation of `sp.pe.own` that
preserves `dflt` and `hasModState`). -/
def mapSelfOwnSub (sp : SelfPoly) (l : Nat) : EffectSpec :=
  { entries := sp.pe.own.entries.filterMap fun (R, c) =>
      (mapEffectRegion (selfNodeSlot sp l) R).map fun R' => (R', c)
    dflt := sp.pe.own.dflt }

theorem mapSelfOwnSub_dflt_hasModState (sp : SelfPoly) (l : Nat) :
    (mapSelfOwnSub sp l).dflt = sp.pe.own.dflt ∧
    (mapSelfOwnSub sp l).hasModState = sp.pe.own.hasModState := by
  refine ⟨rfl, ?_⟩
  simp only [mapSelfOwnSub, EffectSpec.hasModState]
  have go : ∀ (es : List (EffectRegion × Change)),
      (es.filterMap fun (R, c) => (mapEffectRegion (selfNodeSlot sp l) R).map fun R' => (R', c)).any
        (fun (R, c) => R == .modState && c != .keep) =
      es.any (fun (R, c) => R == .modState && c != .keep) := by
    intro es
    induction es with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨R, c⟩ := e
      cases R with
      | modState =>
        simp only [List.filterMap_cons, List.any_cons]
        exact congrArg (fun b => (EffectRegion.modState == .modState && c != .keep) || b) ih
      | fields =>
        simp only [List.filterMap_cons, List.any_cons, mapEffectRegion]
        exact congrArg (fun b => (EffectRegion.fields == .modState && c != .keep) || b) ih
      | base r =>
        simp only [List.filterMap_cons, List.any_cons]
        cases hm : mapEffectRegion (selfNodeSlot sp l) (.base r) with
        | none => simp [ih]
        | some R' =>
          have hnm : (R' == .modState) = false := by
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
            obtain ⟨_, _, rfl⟩ := hm; rfl
          simp [hnm, ih]
      | reach x acc =>
        simp only [List.filterMap_cons, List.any_cons]
        cases hm : mapEffectRegion (selfNodeSlot sp l) (.reach x acc) with
        | none => simp [ih]
        | some R' =>
          have hnm : (R' == .modState) = false := by
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
            obtain ⟨_, _, rfl⟩ := hm; rfl
          simp [hnm, ih]
  exact go sp.pe.own.entries

private theorem mapEffectRegion_readsNoHeap {f : Nat → Option Nat} {R R' : EffectRegion}
    (hnh : regionReadsNoHeap R = true) (hm : mapEffectRegion f R = some R') :
    regionReadsNoHeap R' = true := by
  cases R with
  | modState => cases hm; rfl
  | fields => simp [regionReadsNoHeap] at hnh
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨r', hmr', rfl⟩ := hm
    cases r with
    | field x k =>
      simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
      obtain ⟨_, _, rfl⟩ := hmr'; rfl
    | fields x =>
      simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
      obtain ⟨_, _, rfl⟩ := hmr'; rfl
    | spine x p =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path x p fk =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | cls _ | all | allFields | cells _ | viewBuffer _ _ | pathCells _ _ | elemSpines _ _ => simp [regionReadsNoHeap] at hnh

theorem mapSelfOwnSub_readsNoHeap {sp : SelfPoly} {l : Nat}
    (hnh : specReadsNoHeap sp.pe.own = true) :
    specReadsNoHeap (mapSelfOwnSub sp l) = true := by
  simp only [specReadsNoHeap, mapSelfOwnSub, List.all_eq_true, List.mem_filterMap] at hnh ⊢
  rintro ⟨R', c⟩ ⟨⟨R, c'⟩, hmem, hm⟩
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨R'', hmr, rfl, rfl⟩ := hm
  exact mapEffectRegion_readsNoHeap (hnh (R, c') hmem) hmr

/-- Map `sp.pe.own` to current CFG slots at node `l`: exact `mapEffectSpec` when
every root is in `sp.links`, or the sound sub-spec `mapSelfOwnSub` (dropping
unmapped roots) when `sp.pe.own.dflt == .keep`. -/
def mapSelfOwn (sp : SelfPoly) (l : Nat) : Option EffectSpec :=
  match mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s => some s
  | none => if sp.pe.own.dflt == .keep then some (mapSelfOwnSub sp l) else none

theorem mapSelfOwn_dflt_hasModState {sp : SelfPoly} {l : Nat} {s : EffectSpec}
    (h : mapSelfOwn sp l = some s) :
    s.dflt = sp.pe.own.dflt ∧ s.hasModState = sp.pe.own.hasModState := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    unfold mapEffectSpec at hm
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨es', hes', rfl⟩ := hm
    refine ⟨rfl, ?_⟩
    simp only [EffectSpec.hasModState]
    have go : ∀ (es es' : List (EffectRegion × Change)),
        es.mapM (fun (r, c) => (mapEffectRegion (selfNodeSlot sp l) r).bind fun r' => some (r', c)) = some es' →
        es'.any (fun (R, c) => R == .modState && c != .keep) =
        es.any (fun (R, c) => R == .modState && c != .keep) := by
      intro es
      induction es with
      | nil => intro es' h1; simp at h1; subst h1; rfl
      | cons e rest ih =>
        intro es' h1
        obtain ⟨r, c⟩ := e
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', hrc⟩, tl', htl', rfl⟩ := h1
        cases hrc
        have hm_eq : (r' == .modState) = (r == .modState) := by
          cases r with
          | modState => cases hr''; rfl
          | fields => cases hr''; rfl
          | base b =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr''
            obtain ⟨_, _, rfl⟩ := hr''; rfl
          | reach _ _ =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr''
            obtain ⟨_, _, rfl⟩ := hr''; rfl
        simp only [List.any_cons, hm_eq, ih tl' htl']
    exact go sp.pe.own.entries es' hes'
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true => rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact mapSelfOwnSub_dflt_hasModState sp l

theorem mapSelfOwn_readsNoHeap {sp : SelfPoly} {l : Nat} {s : EffectSpec}
    (hnh : specReadsNoHeap sp.pe.own = true) (h : mapSelfOwn sp l = some s) :
    specReadsNoHeap s = true := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    unfold mapEffectSpec at hm
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨es', hes', rfl⟩ := hm
    simp only [specReadsNoHeap, List.all_eq_true] at hnh ⊢
    have go : ∀ (es es' : List (EffectRegion × Change)),
        (∀ x ∈ es, regionReadsNoHeap x.1 = true) →
        es.mapM (fun (r, c) => (mapEffectRegion (selfNodeSlot sp l) r).bind fun r' => some (r', c)) = some es' →
        ∀ x ∈ es', regionReadsNoHeap x.1 = true := by
      intro es
      induction es with
      | nil => intro es' _ h1; simp at h1; subst h1; intro _ hx; cases hx
      | cons e rest ih =>
        intro es' hall h1
        obtain ⟨r, c⟩ := e
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', hrc⟩, tl', htl', rfl⟩ := h1
        cases hrc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact mapEffectRegion_readsNoHeap (hall (r, c) (List.mem_cons_self ..)) hr''
        · exact ih tl' (fun y hy => hall y (List.mem_cons_of_mem _ hy)) htl' x htl
    exact go sp.pe.own.entries es' hnh hes'
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true => rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact mapSelfOwnSub_readsNoHeap hnh

private theorem maxChanges_le_of_subset {xs ys : List Change} (hne : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    (CallEffects.maxChanges xs).le (CallEffects.maxChanges ys) = true := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a as =>
    apply CallEffects.maxChanges_le_of_all
    intro c hc
    cases ys with
    | nil => cases hsub c hc
    | cons b bs => exact le_maxChanges_of_mem' (hsub c hc)

theorem mapSelfOwn_bnd_le {sp : SelfPoly} {l : Nat} {s : EffectSpec} {ρ env₀ : Env}
    (h : mapSelfOwn sp l = some s)
    (hρ : ∀ pos x, selfNodeSlot sp l pos = some x → ρ x = env₀ pos)
    (modLoc : CallEffects.WorldPreds) (hheap : Heap) (loc : Nat) :
    (s.bnd modLoc ρ hheap loc).le (sp.pe.own.bnd modLoc env₀ hheap loc) = true := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    rw [mapEffectSpec_bnd hm hρ]
    exact Change.le_refl _
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true =>
      rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      have hd_eq : sp.pe.own.dflt = .keep := beq_iff_eq.mp hd
      have hsub : ∀ c ∈ (mapSelfOwnSub sp l).cov modLoc ρ hheap loc, c ∈ sp.pe.own.cov modLoc env₀ hheap loc := by
        intro c hc
        simp only [EffectSpec.cov, mapSelfOwnSub, List.mem_map, List.mem_filter, List.mem_filterMap] at hc ⊢
        obtain ⟨⟨R', c'⟩, ⟨⟨⟨R, c''⟩, hmem, hm'⟩, hRm'⟩, rfl⟩ := hc
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm'
        obtain ⟨R'', hmr, rfl, rfl⟩ := hm'
        have hRm : R.mem modLoc env₀ hheap loc = true := by
          rwa [← mapEffectRegion_mem hmr hρ modLoc hheap loc]
        exact ⟨(R, c''), ⟨hmem, hRm⟩, rfl⟩
      unfold EffectSpec.bnd
      cases hcov1 : (mapSelfOwnSub sp l).cov modLoc ρ hheap loc with
      | nil =>
        have hd_sub : (mapSelfOwnSub sp l).dflt = .keep := hd_eq
        simp only [hd_sub]
        cases sp.pe.own.cov modLoc env₀ hheap loc with
        | nil => cases sp.pe.own.dflt <;> rfl
        | cons b bs => cases CallEffects.maxChanges (b :: bs) <;> rfl
      | cons a as =>
        cases hcov2 : sp.pe.own.cov modLoc env₀ hheap loc with
        | nil =>
          have hmem := hsub a (by rw [hcov1]; exact List.mem_cons_self ..)
          rw [hcov2] at hmem; cases hmem
        | cons b bs =>
          exact maxChanges_le_of_subset (List.cons_ne_nil a as)
            (fun c hc => by have := hsub c (by rw [hcov1]; exact hc); rwa [hcov2] at this)

/-- Whether a direct field region `(R, c)` rooted at a `maybeOwned` slot `(s, e)`
is covered by `sp.pe.own` on the entry-parameter branch (`ρ s = env₀ e`, with `e`
entry-public so `< h₀.length`) and by `hst.owned` on the fresh-object branch. -/
def isMaybeOwnedCovered (sp : SelfPoly) (l nEntry : Nat) (modHolders : Option (List Nat))
    (R : EffectRegion) (c : Change) : Bool :=
  match modHolders with
  | none => false
  | some mh =>
    match R with
    | .base (.field s fk) =>
      fk != arraySpineKey &&
      (sp.links.at l).maybeOwned.any fun (s', e) =>
        s' == s && e < nEntry && !mh.contains e &&
        sp.pe.own.entries.any fun (R', c') =>
          c.le c' &&
          match R' with
          | .base (.field p fk') => selfEntryPos sp.receiverless p == some e && fk' == fk
          | .base (.fields p) => selfEntryPos sp.receiverless p == some e
          | _ => false
    | .base (.fields s) =>
      (sp.links.at l).maybeOwned.any fun (s', e) =>
        s' == s && e < nEntry && !mh.contains e &&
        sp.pe.own.entries.any fun (R', c') =>
          c.le c' &&
          match R' with
          | .base (.fields p) => selfEntryPos sp.receiverless p == some e
          | _ => false
    | _ => false

theorem isMaybeOwnedCovered_sound {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {sp : SelfPoly} {l nEntry : Nat} {modHolders : Option (List Nat)}
    {L : List Tm} {d : Tm} {ρ : Env} {owned : Nat → Prop} {modLoc : CallEffects.WorldPreds}
    (hln : LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hownGe : ∀ loc, owned loc → h₀.length ≤ loc)
    (hdirect : ∀ mh, modHolders = some mh → ∀ e, e < nEntry → e ∉ mh →
      ModuleOwnership.DirectOldPublic W₀ h₀ (envOf L d e))
    {R : EffectRegion} {c : Change}
    (hcov : isMaybeOwnedCovered sp l nEntry modHolders R c = true) :
    (∀ loc, loc < h₀.length → R.mem modLoc ρ h₁ loc = true →
      c.le (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (if sp.receiverless then fun pos => match pos with | 0 => .undef | i + 1 => envOf L d i else envOf L d) h₀ loc) = true) ∧
    (∀ loc, h₀.length ≤ loc → ¬ owned loc → R.mem modLoc ρ h₁ loc = false) := by
  let env₀ : Env := if sp.receiverless then fun pos => match pos with | 0 => .undef | i + 1 => envOf L d i else envOf L d
  have henv_pos : ∀ p e, selfEntryPos sp.receiverless p = some e → env₀ p = envOf L d e := by
    intro p e hp
    unfold selfEntryPos at hp; dsimp only [env₀]
    cases hr : sp.receiverless <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hp ⊢
    · cases hp; rfl
    · cases p with
      | zero => cases hp
      | succ i => cases hp; rfl
  unfold isMaybeOwnedCovered at hcov
  cases hmh : modHolders with
  | none => rw [hmh] at hcov; cases hcov
  | some mh =>
    rw [hmh] at hcov
    cases R with
    | modState | fields | reach _ _ => cases hcov
    | base r =>
      cases r with
      | field s fk =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hcov
        obtain ⟨hfk_ne, hany⟩ := hcov
        obtain ⟨⟨s', e⟩, hmem_mo, hcond⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hs_eq, he_lt⟩, he_nm⟩, hany_own⟩ := hcond
        subst hs_eq
        have he_nm' : e ∉ mh := fun hm => by rw [List.contains_iff_mem.mpr hm] at he_nm; cases he_nm
        obtain ⟨⟨R', c'⟩, hmem_own, hmatch⟩ := List.any_eq_true.mp hany_own
        simp only [Bool.and_eq_true] at hmatch
        obtain ⟨hle_c, hR'⟩ := hmatch
        have hdisj := hln.2.2 s' e hmem_mo
        constructor
        · intro loc hlt0 hRm
          simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hRm
          have hfl : loc ∈ Footprints.fieldLocs (ρ s') := by
            cases hlk : (Footprints.fieldsOf (ρ s')).lookup fk with
            | none => rw [hlk] at hRm; cases hRm
            | some l' =>
              rw [hlk] at hRm; simp only [Option.some.injEq] at hRm; subst l'
              have hpair : (fk, loc) ∈ Footprints.fieldsOf (ρ s') := lookup_mem_pair hlk
              exact List.mem_map.mpr ⟨(fk, loc), List.mem_filter.mpr ⟨hpair, by simp [hfk_ne]⟩, rfl⟩
          have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => by
            have := hownGe loc (hown loc hfl); omega
          have hR'm : R'.mem (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc = true := by
            cases R' with
            | modState | fields | reach _ _ => cases hR'
            | base r' =>
              cases r' with
              | field p fk' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hR'
                obtain ⟨hp, rfl⟩ := hR'
                simp only [EffectRegion.mem, Region.mem, beq_iff_eq, henv_pos p e hp, ← hρs]
                exact hRm
              | fields p =>
                simp only [beq_iff_eq] at hR'
                simp only [EffectRegion.mem, Region.mem, List.elem_iff, henv_pos p e hR', ← hρs]
                exact hfl
              | _ => cases hR'
          have hc'_in : c' ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc :=
            List.mem_map.mpr ⟨(R', c'), List.mem_filter.mpr ⟨hmem_own, hR'm⟩, rfl⟩
          unfold EffectSpec.bnd
          cases hcv : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc with
          | nil => rw [hcv] at hc'_in; cases hc'_in
          | cons d0 ds =>
            rw [hcv] at hc'_in
            exact change_le_trans' hle_c (le_maxChanges_of_mem' hc'_in)
        · intro loc hge hno
          cases hRm : (EffectRegion.base (.field s' fk)).mem modLoc ρ h₁ loc with
          | false => rfl
          | true =>
            have hRm' : (Footprints.fieldsOf (ρ s')).lookup fk = some loc := by
              simpa [EffectRegion.mem, Region.mem] using hRm
            have hfl : loc ∈ Footprints.fieldLocs (ρ s') :=
              List.mem_map.mpr ⟨(fk, loc), List.mem_filter.mpr ⟨lookup_mem_pair hRm', by simp [hfk_ne]⟩, rfl⟩
            have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => hno (hown loc hfl)
            have hop := directOldPublic_noHeap_mem (R := .base (.field s' fk)) rfl rfl
              (hρs ▸ hdirect mh hmh e he_lt he_nm') hRm
            have := hop.1; omega
      | fields s =>
        obtain ⟨⟨s', e⟩, hmem_mo, hcond⟩ := List.any_eq_true.mp hcov
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hs_eq, he_lt⟩, he_nm⟩, hany_own⟩ := hcond
        subst hs_eq
        have he_nm' : e ∉ mh := fun hm => by rw [List.contains_iff_mem.mpr hm] at he_nm; cases he_nm
        obtain ⟨⟨R', c'⟩, hmem_own, hmatch⟩ := List.any_eq_true.mp hany_own
        simp only [Bool.and_eq_true] at hmatch
        obtain ⟨hle_c, hR'⟩ := hmatch
        have hdisj := hln.2.2 s' e hmem_mo
        constructor
        · intro loc hlt0 hRm
          simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hRm
          have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => by
            have := hownGe loc (hown loc hRm); omega
          have hR'm : R'.mem (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc = true := by
            cases R' with
            | modState | fields | reach _ _ => cases hR'
            | base r' =>
              cases r' with
              | fields p =>
                simp only [beq_iff_eq] at hR'
                simp only [EffectRegion.mem, Region.mem, List.elem_iff, henv_pos p e hR', ← hρs]
                exact hRm
              | _ => cases hR'
          have hc'_in : c' ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc :=
            List.mem_map.mpr ⟨(R', c'), List.mem_filter.mpr ⟨hmem_own, hR'm⟩, rfl⟩
          unfold EffectSpec.bnd
          cases hcv : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc with
          | nil => rw [hcv] at hc'_in; cases hc'_in
          | cons d0 ds =>
            rw [hcv] at hc'_in
            exact change_le_trans' hle_c (le_maxChanges_of_mem' hc'_in)
        · intro loc hge hno
          cases hRm : (EffectRegion.base (.fields s')).mem modLoc ρ h₁ loc with
          | false => rfl
          | true =>
            have hfl : loc ∈ Footprints.fieldLocs (ρ s') := by
              simpa [EffectRegion.mem, Region.mem] using hRm
            have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => hno (hown loc hfl)
            have hop := directOldPublic_noHeap_mem (R := .base (.fields s')) rfl rfl
              (hρs ▸ hdirect mh hmh e he_lt he_nm') hRm
            have := hop.1; omega
      | _ => cases hcov

/-- Widen every non-`.keep`, non-priv-owned entry of `sp` to `.any` so embedding
into an enclosing `ownOuter` guarantees `ownOuter.bnd = .any` (contradicting
`(ownOuter.bnd ...).le .scalar = true` in `OwnStep`'s `hPcov`). -/
def widenPublicNonKeep (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  { entries := sp.entries.map fun (R, c) =>
      (R, if c == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then c else .any),
    dflt := sp.dflt }

/-- Whether every non-`.keep` entry of `sp` is either `Priv`-owned (`owned`/`ownedArr`),
rooted at a `publicSlots` slot, or a heap-independent region rooted at an entry-public
slot (so any location outside `Priv ∨ owned ∨ Extra` has `sp.bnd = .keep` under `hPcov`,
guaranteeing `ClosedOutRef` without `noLeak`). -/
def specOnlyPublicOrPriv (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec)
    (entryPub : Nat → Bool := fun _ => false) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, c) =>
    c == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R ||
    match effectRegionRoot R with
    | some x => nc.publicSlots.contains x || (regionReadsNoHeap R && entryPub x)
    | none => false

/-- Check one effect-variable instantiation `(k, ik)` of a `CallInst` (Rule **Inst**). -/
def checkCallInstVar {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (inputs : List (Ty ι)) (polyCodes : List (PolyCodeEntry ι)) (g : Goal)
    (nc : LocalConfinement.NodeConf) (node : Node) (fnSlot : Nat) (argTms : List Tm)
    (c : PointClaim ι) (ciNode : Nat) (calleePe : CallEffects.PolyEffect)
    (ownAtCaller : CallEffects.EffectSpec)
    (paramTys : List (Ty ι)) (noCbYet : Bool) (nonScopedLinks : HeapLinks.Links)
    (k : Nat) (ik : CallInstKind) :
    Option CallEffects.EffectSpec := do
  let width := c.context.length
  let B_k ← calleePe.bounds[k]?
  let B_atCaller ← mapEffectSpec (callArgSlotOf node.expression) B_k
  let cbsForK := calleePe.callbacks.filter (·.effectVar == k)
  let ownNoPrivLeak :=
    ownAtCaller.dflt == .keep &&
    ownAtCaller.entries.all fun (R, ch) =>
      ch.le .scalar || R == .modState || isPrivOwnedRegion nc.owned nc.ownedArr R
  match ik with
  | .empty =>
    let ok := cbsForK.all fun cb =>
      (extractCbArrowUnique G (paramTys.getD cb.param [])).isSome &&
      match argTms[cb.param]? with
      | none => true
      | some .undef => true
      | some .nul => true
      | some (.var s) =>
        let T := c.context.getD s []
        s < width && (T.all fun i => G.plain i) && isUndefOrNulTy G T
      | some _ => false
    if ok then some ⟨[], .keep⟩ else none
  | .closed spec cbSlot polyCodeIdx =>
    let pce ← polyCodes[polyCodeIdx]?
    let .closed codeSpec := pce.kind | none
    let e := pce.entry
    if e.spine.isSome then none
    let (_, orig) ← (g.closures.at ciNode).find? (·.1 == cbSlot)
    let origOk :=
      orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
      orig.start == e.start && orig.kind == .call && orig.rest == false &&
      orig.capSlots.length == e.captures.length &&
      (orig.capSlots.zip e.captures).all fun (cs, capTy) =>
        cs < width && c.context.getD cs [] == capTy
    let cbsOk := cbsForK.all fun cb =>
      argTms[cb.param]? == some (.var cbSlot) &&
      match extractCbArrowUnique G (paramTys.getD cb.param []) with
      | some sig => cbRowMatches G e sig
      | none => false
    let mapCap : Nat → Option Nat := fun s =>
      if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
    let specOk :=
      mapEffectSpec mapCap codeSpec == some spec &&
      specReadsNoHeap spec && spec.dflt == .keep &&
      checkWithinBound width nc spec B_atCaller
    let embedOk := match g.selfPoly with
      | none => true
      | some sp =>
        match mapSelfOwn sp ciNode with
        | none => false
        | some ownOuter =>
          checkOwnEmbed width nc noCbYet spec ownOuter &&
          (!sp.pe.ownConfined ||
            (specOnlyPublicOrPriv nc spec && checkOwnEmbed width nc noCbYet (widenPublicNonKeep nc spec) ownOuter))
    if origOk && cbsOk && specOk && embedOk then some spec else none
  | .forwardVar outerVar cbLinkParam freshOwnedSlots =>
    let sp ← g.selfPoly
    let B_outer ← sp.pe.bounds[outerVar]?
    let B_outerAt ← mapEffectSpec (selfNodeSlot sp ciNode) B_outer
    let outerEntrySlot ← (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2)
    let outerCbTy := inputs.getD outerEntrySlot []
    let outerArrow ← extractCbArrowUnique G outerCbTy
    let freshExtraOk := freshOwnedSlots.isEmpty ||
      (calleePe.ownConfined && fnSlot < width && !nc.holders.contains fnSlot && ownNoPrivLeak)
    let cbsOk := freshExtraOk && cbsForK.all fun cb =>
      match argTms[cb.param]? with
      | some (.var s) =>
        s == cbLinkParam &&
        (sp.links.at ciNode).links.contains (s, outerEntrySlot) &&
        extractCbArrowUnique G (paramTys.getD cb.param []) == some outerArrow &&
        checkForwardBound G (paramTys.getD cb.param []) s width nc freshOwnedSlots B_outerAt B_atCaller nonScopedLinks
      | _ => false
    if cbsOk then some B_outerAt else none
  | .joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
    let sp ← g.selfPoly
    let B_outer ← sp.pe.bounds[outerVar]?
    let B_outerAt ← mapEffectSpec (selfNodeSlot sp ciNode) B_outer
    let outerEntrySlot ← (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2)
    let outerCbTy := inputs.getD outerEntrySlot []
    let outerArrow ← extractCbArrowUnique G outerCbTy
    let pce ← polyCodes[polyCodeIdx]?
    let .wrapper codeExtra capCbIdx codeBound capNonEscaping := pce.kind | none
    let e := pce.entry
    if e.spine.isSome then none
    let (_, orig) ← (g.closures.at ciNode).find? (·.1 == cbSlot)
    let outerCbSlot ← orig.capSlots[capCbIdx]?
    let origOk :=
      orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
      orig.start == e.start && orig.kind == .call && orig.rest == false &&
      orig.capSlots.length == e.captures.length &&
      (!((g.scopedSlots.at ciNode).contains outerCbSlot) || capNonEscaping) &&
      (orig.capSlots.zip e.captures).all (fun (cs, capTy) =>
        cs < width && c.context.getD cs [] == capTy) &&
      (sp.links.at ciNode).links.contains (outerCbSlot, outerEntrySlot) &&
      extractCbArrowUnique G (e.captures.getD capCbIdx []) == some outerArrow
    let mapCap : Nat → Option Nat := fun s =>
      if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
    let B_forExtra := if freshOwnedSlots.isEmpty then B_atCaller else stripPrivKeep nc B_atCaller
    let specsOk :=
      mapEffectSpec mapCap codeExtra == some extra &&
      ((codeBound == ⟨[], .any⟩ && B_atCaller.wf &&
        B_atCaller.entries.all fun (R, c) =>
          c == .keep && (regionReadsNoHeap R || match R with
            | .reach x _ => freshOwnedSlots.isEmpty || (x < width && !nc.holders.contains x)
            | _ => false)) ||
       mapEffectSpec mapCap codeBound == some B_outerAt) &&
      specReadsNoHeap extra && extra.dflt == .keep &&
      checkWithinBound width nc extra B_forExtra
    let embedOk :=
      match mapSelfOwn sp ciNode with
      | none => false
      | some ownOuter =>
        checkOwnEmbed width nc noCbYet extra ownOuter &&
        (!sp.pe.ownConfined ||
          (specOnlyPublicOrPriv nc extra && checkOwnEmbed width nc noCbYet (widenPublicNonKeep nc extra) ownOuter) ||
          (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
            ci_idx == capCbIdx || isInertTy G (c.context.getD cs []) ||
            (sp.links.at ciNode).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp inputs.length op))
    let freshExtraOk := freshOwnedSlots.isEmpty ||
      (calleePe.ownConfined && fnSlot < width && !nc.holders.contains fnSlot && ownNoPrivLeak &&
       cbSlot < width && !nc.holders.contains cbSlot &&
       extra.entries.all fun (R, ch) => ch == .keep || R == .modState || isPrivOwnedRegion nc.owned nc.ownedArr R)
    let cbsOk := freshExtraOk && cbsForK.all fun cb =>
      argTms[cb.param]? == some (.var cbSlot) &&
      (match extractCbArrowUnique G (paramTys.getD cb.param []) with
       | some sig => cbRowMatches G e sig
       | none => false) &&
      (freshOwnedSlots.isEmpty || isInertCbParam G (paramTys.getD cb.param [])) &&
      checkForwardBound G outerCbTy outerCbSlot width nc freshOwnedSlots B_outerAt B_atCaller nonScopedLinks
    if origOk && specsOk && embedOk && cbsOk then
      some (combineSpecs extra B_outerAt)
    else none

/-- Guard ensuring that when a callback instantiation uses `.modState` (`hasModState`),
every location `m ≥ s.h.length` allocated after the call entry has `B_at.bnd = .any`
at every intermediate heap `h₁` preserved by `totalSpec`: every entry of `B_at` is
either non-`.modState` heap-free (so `< s.h.length`), `.any`, or a `.reach x acc`
kept unchanged by `totalSpec` (so `reachMem` at `h₁` equals `reachMem` at `s.h`, `< s.h.length`). -/
def modStateBoundGuard (totalSpec : CallEffects.EffectSpec) (nc : LocalConfinement.NodeConf)
    (B_at : CallEffects.EffectSpec) (links : HeapLinks.Links := []) : Bool :=
  let kept := Confinement.specKeptReaches totalSpec nc.publicSlots.contains nc.owned nc.ownedArr nc.freshFields
  B_at.dflt == .any && B_at.wf &&
  B_at.entries.all fun (R, c) =>
    R != .modState &&
    (regionReadsNoHeap R || c == .any ||
     match R with
     | .reach x acc =>
       kept.any (fun (y, accY) => (y == x && accY == acc) || subReachFrom links accY x acc 4 y []) ||
       (totalSpec.dflt == .keep && totalSpec.entries.all fun (R', c') =>
         c' == .keep || R'.disjoint (.reach x acc) ||
         (R' == .modState && nc.publicSlots.contains x) ||
         match R' with
         | .base r' => Confinement.localRegion nc.owned nc.ownedArr nc.freshFields r' && nc.publicSlots.contains x
         | _ => false)
     | _ => false)

/-- Check one `CallInst` at CFG node `ci.node` (`node.expression` is a
polymorphic `.invoke`). Returns `true` iff every effect-variable instantiation
satisfies Rule **Inst** (and embeds into enclosing `selfPoly` if present),
every callback matches `polyCodes` / `ClosureTable` / outer `cbEntrySlots`,
and `ci.resultSpec` covers the combined effect at caller slots. -/
def checkCallInst {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (ci : CallInst) : Bool :=
  match deriv, node.expression with
  | some d, .invoke (.var fnSlot) _ argTms =>
    let nc := conf.at ci.node
    let width := c.context.length
    let derivOk :=
      (ProgramCertificates.claim d).term == node.expression &&
      (ProgramCertificates.claim d).type == c.type &&
      PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
      polyTree G images stepK codes sums d
    if !derivOk then false
    else
      match ExpressionEffects.selectedEffect d, polyDerivParamTys d with
      | some eff, some paramTys =>
        match eff.poly with
        | none => false
        | some calleePe =>
          if ci.insts.length != calleePe.bounds.length then false
          else if ci.width != width then false
          else if !calleePe.callbacks.all (fun cb => cb.effectVar < calleePe.bounds.length) then false
          else if !ci.pubSlots.all nc.publicSlots.contains then false
          else
            match mapCallEffectSpec G c.context node.expression calleePe.own with
            | none => false
            | some ownAtCaller =>
              let noCbYet : Bool := match g.selfPoly with
                | none => true
                | some sp => sp.isBeforeCb ci.node
              let ownEmbedOk : Bool := match g.selfPoly with
                | none => true
                | some sp =>
                  match mapSelfOwn sp ci.node with
                  | none => false
                  | some ownOuter =>
                    let maybeOwn := isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders
                    let ownWidened := widenPublicNonKeep nc ownAtCaller
                    (checkOwnEmbed width nc noCbYet ownAtCaller ownOuter (maybeOwn := maybeOwn) ||
                     checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at ci.node) ownAtCaller) ownOuter (maybeOwn := maybeOwn)) &&
                    (!sp.pe.ownConfined ||
                     (specOnlyPublicOrPriv nc ownAtCaller &&
                       (checkOwnEmbed width nc noCbYet ownWidened ownOuter (maybeOwn := maybeOwn) ||
                        checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at ci.node) ownWidened) ownOuter (maybeOwn := maybeOwn))) ||
                     (calleePe.ownConfined &&
                      (sp.links.at ci.node).links.any fun (s, op) =>
                        s == fnSlot && isOwnCaptureSlot sp inputs.length op))
              if !ownEmbedOk then false
              else
                let nonScopedLinks : HeapLinks.Links :=
                  stepK.links.filter fun lk =>
                    !(g.scopedSlots.at ci.node).contains lk.cell &&
                    !(g.scopedSlots.at ci.node).contains lk.value
                match ci.insts.zipIdx.mapM (fun (ik, k) =>
                    checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik) with
                | none => false
                | some varSpecs =>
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
                       | .closed _ cbSlot _ | .joinInline _ _ cbSlot _ _ =>
                           cbSlot < width && !nc.holders.contains cbSlot
                       | .forwardVar _ cbLinkParam _ =>
                           cbLinkParam < width && !nc.holders.contains cbLinkParam)
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  let modGuardOk : Bool := ci.insts.zipIdx.all fun (ik, k) =>
                    let needsMod : Bool := match ik with
                      | .closed spec _ _ => spec.hasModState
                      | .joinInline _ extra _ _ _ => extra.hasModState
                      | _ => false
                    !needsMod || match calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression)) with
                      | some B_at => modStateBoundGuard totalSpec nc B_at nonScopedLinks
                      | none => false
                  let ensNonScoped : Bool :=
                    (PromiseCalls.ensuresAtoms eff node.expression).all fun a =>
                      a.fact.slots.all fun s => s == 0 || !(g.scopedSlots.at ci.node).contains (s - 1)
                  !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
                  ensNonScoped && freshAnchAll && modGuardOk &&
                  ci.resultSpec == totalSpec && ci.resultSpec.wf &&
                  -- If inside `SelfPoly`, preserve `B_outer.Same` across the call
                  (match g.selfPoly with
                   | none => true
                   | some sp =>
                     sp.pe.bounds.all fun B_j =>
                       specReadsNoHeap B_j ||
                       match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                       | none => false
                       | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => nc.publicSlots.contains x))
      | _, _ => false
  | _, _ => false

/-- Check one bounded-callback call node `cb` inside `SelfPoly` (`Rule Bound` + `Rule Anch`). -/
def checkCbNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (sp : SelfPoly) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (cb : CbCallNode) : Bool :=
  match deriv, node.expression with
  | some d, .invoke (.var fnSlot) recv argTms =>
    let nc := conf.at cb.node
    fnSlot == cb.cbSlot &&
    recv == .undef &&
    !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
    ProgramCertificates.checkScope c.context.length node.expression &&
    ExpressionEffects.valueTerm recv && argTms.all ExpressionEffects.valueTerm &&
    cb.pubSlots.all nc.publicSlots.contains &&
    (ProgramCertificates.claim d).term == node.expression &&
    PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
    (ProgramCertificates.checkTreeUsing G images d codes sums ||
      PromiseCalls.requiresTree G images stepK codes sums d) &&
    match sp.cbEntrySlots.find? (·.1 == cb.cbVar), sp.pe.bounds[cb.cbVar]? with
    | some (_, entrySlot), some B_entry =>
      (sp.links.at cb.node).links.contains (cb.cbSlot, entrySlot) &&
      mapEffectSpec (selfNodeSlot sp cb.node) B_entry == some cb.boundAtNode &&
      cb.boundAtNode.wf &&
      (match extractCbArrowUnique G (inputs.getD entrySlot []), extractCbArrowUnique G (c.context.getD cb.cbSlot []) with
       | some a1, some a2 => a1 == a2 && cbDerivSig d == some a1
       | _, _ => false) &&
      -- `B_j.Same` preserved for all `B_j ∈ sp.pe.bounds`
      sp.pe.bounds.all fun B_j =>
        specReadsNoHeap B_j ||
        match mapEffectSpec (selfNodeSlot sp cb.node) B_j with
        | none => false
        | some B_jAt => specPreservesSame cb.boundAtNode B_jAt (fun x => nc.publicSlots.contains x)
    | _, _ => false
  | _, _ => false

/-- Check that every operand of an `.invoke` is either inert, a primitive
literal, or entry-linked to an own-step capture slot (`isOwnCaptureSlot`) so
caller `noLeak` gives `NoPrivRef` on the entire instantiated call term. -/
def invokeNoLeak {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (links : List (Nat × Nat)) (sp : SelfPoly) (nEntry : Nat) : Tm → Bool
  | .invoke fn recv args =>
    let opOk : Tm → Bool
      | .var s =>
          isInertTy G (ctx.getD s []) ||
          links.any fun (s', origPos) => s' == s && isOwnCaptureSlot sp nEntry origPos
      | .undef | .nul | .tru | .fls | .num _ | .str _ => true
      | _ => false
    opOk fn && opOk recv && args.all opOk
  | _ => false

theorem invokeNoLeak_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (links : List (Nat × Nat))
    (sp : SelfPoly) (nEntry : Nat) (t : Tm) :
    invokeNoLeak (reassign G η) ctx links sp nEntry t =
      invokeNoLeak G ctx links sp nEntry t := by
  have hi : isInertTy (reassign G η) = isInertTy G := by
    funext S; simp only [isInertTy, Parametricity.expand_reassign]; rfl
  simp only [invokeNoLeak, hi]

/-- Direct call `.invoke (.var fn) _ _` whose callee `fn` is linked to an own capture
slot of `sp` and whose selected effect carries `noPrivLeak = true` (`eff.poly = none`).
Such a call preserves `ClosedOutRef` for any `Priv` disjoint from `fn` (including
`PrivE ∨ owned ∨ Extra`), regardless of whether its arguments hold private/owned refs. -/
def invokeNoPrivLeak {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (links : List (Nat × Nat)) (sp : SelfPoly) (nEntry : Nat) : Bool :=
  match node.expression, deriv with
  | .invoke (.var fn) _ _, some d =>
    links.any (fun (s', origPos) => s' == fn && isOwnCaptureSlot sp nEntry origPos) &&
    LocalConfinement.derivChecked G images codes sums c node stepK d &&
    ExpressionEffects.selectedOperands d &&
    match ExpressionEffects.selectedAppEffect d with
    | some eff => eff.preservesClosedOut
    | none => false
  | _, _ => false

theorem invokeNoPrivLeak_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (links : List (Nat × Nat)) (sp : SelfPoly) (nEntry : Nat) :
    invokeNoPrivLeak (reassign G η) (images.reassign η) codes sums c node stepK deriv links sp nEntry =
      invokeNoPrivLeak G images codes sums c node stepK deriv links sp nEntry := by
  unfold invokeNoPrivLeak
  cases node.expression with
  | invoke fn r args =>
    cases fn with
    | var f =>
      cases deriv with
      | none => rfl
      | some d =>
        simp only [LocalConfinement.derivChecked_reassign]
    | _ => rfl
  | _ => rfl

/-- Untrusted heuristic mirror of `invokeNoPrivLeak` for `proposeOwnConfined`. -/
def invokeLikelyNoPrivLeak {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (c : PointClaim ι) (node : Node) (links : List (Nat × Nat)) (sp : SelfPoly)
    (nEntry : Nat) : Bool :=
  match node.expression with
  | .invoke (.var fn) _ _ =>
    links.any (fun (s', origPos) => s' == fn && isOwnCaptureSlot sp nEntry origPos) &&
    (LocalConfinement.callEffectsOfNode G c node).any (fun eff => eff.poly.isNone && eff.noPrivLeak)
  | _ => false

/-- Check one non-callback, non-poly-call own-step node inside `SelfPoly`. -/
def checkOwnStep {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (nEntry : Nat) (sp : SelfPoly) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  let nc := conf.at l
  let width := c.context.length
  let noCbYet := sp.isBeforeCb l
  let keptPub := isKeptPublicReach sp l nEntry conf.modHolders
  let keptPubReg := isKeptPublicRegion sp l nEntry conf.modHolders
  let keepsBounds := fun (stepSpec : CallEffects.EffectSpec) =>
    sp.pe.bounds.all fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame stepSpec B_jAt (fun x => nc.publicSlots.contains x) keptPub
  -- Pure / allocating steps extend the heap by a prefix; every region except the
  -- global-heap-scanning `.allFields` (`isSpineCell`) is prefix-invariant.
  if Purity.inspectTerm node.expression && checkScope width node.expression then
    sp.pe.bounds.all fun B_j => B_j.entries.all fun (R, _) => R != .base .allFields
  else if LocalConfinement.isConfArrElemWrite width nc node.expression then
    -- Modifies only a locally confined `ownedArr` spine/cell (disjoint from all non-holder `B_j` roots).
    sp.pe.bounds.all fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt =>
        B_jAt.entries.all fun (R, _) =>
          regionReadsNoHeap R ||
          match R with
          | .reach y _ => y < width && !nc.holders.contains y
          | _ => false
  else
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if x < width && y < width then
        -- Case 2a: write to locally confined `owned` object
        if f != arraySpineKey && nc.owned.contains x &&
            (sp.pe.bounds.all fun B_j =>
              specReadsNoHeap B_j ||
              match mapEffectSpec (selfNodeSlot sp l) B_j with
              | none => false
              | some B_jAt =>
                B_jAt.entries.all fun (R, _) =>
                  regionReadsNoHeap R ||
                  match R with
                  | .reach z _ => z < width && !nc.holders.contains z
                  | _ => false) then
          true
        -- Case 2b: direct write to an entry-linked param field covered by `sp.pe.own`
        else if (sp.links.at l).links.any (fun (s, origPos) =>
            s == x &&
            sp.pe.own.entries.any (fun (R, ch) =>
              ((ch == .any && (!sp.pe.ownConfined || isInertTy G (c.context.getD y []) || nc.publicSlots.contains x)) ||
               (ch == .scalar && fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []))) &&
              match R with
              | .base (.field p fk) => selfEntryPos sp.receiverless p == some origPos && fk == f
              | _ => false)) &&
            keepsBounds ⟨[(.base (.field x f), .any)], .keep⟩ then
          true
        -- Case 2c: direct write to a module-confined `modOwned` object covered by `@state: any`
        else if (sp.links.at l).modOwned.contains x && noCbYet &&
            (!sp.pe.ownConfined || isInertTy G (c.context.getD y [])) &&
            sp.pe.own.entries.any (fun (R, ch) => ch == .any && R == .modState) &&
            keepsBounds CallEffects.EffectSpec.modStateOnly then
          true
        -- Case 2d: direct write to a `maybeOwned` defaulted-param field covered by `sp.pe.own`
        else if f != arraySpineKey &&
            (sp.links.at l).maybeOwned.any (fun (s, origPos) =>
              s == x &&
              sp.pe.own.entries.any (fun (R, ch) =>
                ((ch == .any && (!sp.pe.ownConfined || isInertTy G (c.context.getD y []))) ||
                 (ch == .scalar && fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []))) &&
                match R with
                | .base (.field p fk) => selfEntryPos sp.receiverless p == some origPos && fk == f
                | _ => false)) &&
            keepsBounds ⟨[(.base (.field x f), .any)], .keep⟩ then
          true
        else false
      else false
    | _ =>
      if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
          (sp.pe.bounds.all fun B_j =>
            specReadsNoHeap B_j ||
            match mapEffectSpec (selfNodeSlot sp l) B_j with
            | none => false
            | some B_jAt =>
              B_jAt.entries.all fun (R, _) =>
                regionReadsNoHeap R ||
                match R with
                | .reach z _ => z < width && !nc.holders.contains z
                | _ => false) then
        true
      else
        match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
              mapSelfOwn sp l with
        | some callSpec, some ownAtNode =>
          let entryPub := isEntryPublicSlot conf.modHolders nEntry (sp.links.at l).links
          let maybeOwn := isMaybeOwnedCovered sp l nEntry conf.modHolders
          let callWidened := widenPublicNonKeep nc callSpec
          (checkOwnEmbed width nc noCbYet callSpec ownAtNode entryPub maybeOwn keptPubReg ||
           checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn keptPubReg) &&
          (!sp.pe.ownConfined ||
           (specOnlyPublicOrPriv nc callSpec entryPub &&
             (checkOwnEmbed width nc noCbYet callWidened ownAtNode entryPub maybeOwn keptPubReg ||
              checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callWidened) ownAtNode entryPub maybeOwn keptPubReg)) ||
           ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
            (invokeNoLeak G c.context (sp.links.at l).links sp nEntry node.expression ||
             invokeNoPrivLeak G images codes sums c node stepK deriv (sp.links.at l).links sp nEntry))) &&
          keepsBounds callSpec
        | _, _ => false

/-- Check that `sp.beforeCb` is a sound under-approximation of "no bounded
callback or forwarding polymorphic call has run yet" at node `l`. -/
def checkBeforeCbNode (g : Goal) (sp : SelfPoly) (l : Nat) (node : Node) : Bool :=
  let mayRunCb :=
    sp.cbNodes.any (·.node == l) ||
    g.callInsts.any (fun ci => ci.node == l && ci.insts.any fun
      | .forwardVar .. | .joinInline .. => true
      | .empty | .closed .. => false)
  let outVal := sp.isBeforeCb l && !mayRunCb
  let normalOk := (LocalConfinement.normalExits node).all fun (t, _) =>
    !sp.isBeforeCb t.label || outVal
  let handOk := node.handler.isNone
  normalOk && handOk

/-- Check `Goal` at start label `start`. -/
def checkGoalStart (g : Goal) (start : Nat) : Bool :=
  checkClosureStart g.closures start &&
  match g.selfPoly with
  | none => true
  | some sp =>
    sp.pe.own.wf &&
    specReadsNoHeap sp.pe.own &&
    sp.pe.bounds.all (·.wf) &&
    sp.pe.callbacks.all (·.preWf) &&
    checkEntryLinksStart sp.links start sp.confined

/-- Check `Goal` at one visited CFG node `l`. -/
def checkGoalNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  let retAliasAt : Option Nat :=
    if LocalConfinement.freeSlotsNotIn c.context.length 0 (g.scopedSlots.at l) node.expression then
      LocalConfinement.callRetAliasSlot G images codes sums c node stepK deriv
    else none
  (checkClosureNode g.closures l node &&
   match g.selfPoly with | none => true | some sp => decide (sp.nParams ≤ inputs.length)) &&
  (match g.selfPoly with
   | none => true
   | some sp => checkEntryLinksNode sp.links c.context.length l node retAliasAt (conf.at l).owned && checkBeforeCbNode g sp l node) &&
  -- Every polymorphic call node must appear in `g.callInsts` and pass `checkCallInst`.
  let isPolyCall : Bool := match deriv with
    | some d => match ExpressionEffects.selectedEffect d with
      | some eff => eff.poly.isSome
      | none => false
    | none => false
  let instAt := g.callInsts.find? (·.node == l)
  let instOk : Bool := match instAt with
    | some ci => checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci
    | none => !isPolyCall
  let selfOk : Bool := match g.selfPoly with
    | none => true
    | some sp =>
      match instAt with
      | some _ => true -- already checked ownEmbed & B.Same inside `checkCallInst`
      | none =>
        match sp.cbNodes.find? (·.node == l) with
        | some cb => checkCbNode G images codes sums inputs sp conf node c stepK deriv cb
        | none => checkOwnStep G images codes sums inputs.length sp conf l node c stepK deriv
  instOk && selfOk

theorem isInertCbParam_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (T : Ty ι) :
    isInertCbParam (reassign G η) T = isInertCbParam G T := by
  have h1 : isInertTy (reassign G η) = isInertTy G := by
    funext S
    simp only [isInertTy, Parametricity.expand_reassign]
    rfl
  have h2 : (reassign G η).plain = G.plain := rfl
  have h3 : (reassign G η).clauses = G.clauses := rfl
  simp only [isInertCbParam, isInertArrow, h1, h2, h3]

theorem checkForwardBound_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (cbParamTy : Ty ι) (cbSlot width : Nat)
    (nc : LocalConfinement.NodeConf) (freshOwnedSlots : List Nat) (B_outer B_inner : EffectSpec)
    (links : HeapLinks.Links := []) :
    checkForwardBound (reassign G η) cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner links =
      checkForwardBound G cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner links := by
  simp only [checkForwardBound, isInertCbParam_reassign]

theorem checkCallInstVar_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (inputs : List (Ty ι)) (polyCodes : List (PolyCodeEntry ι))
    (g : Goal) (nc : LocalConfinement.NodeConf) (node : Node) (fnSlot : Nat) (argTms : List Tm)
    (c : PointClaim ι) (ciNode : Nat) (calleePe : CallEffects.PolyEffect)
    (ownAtCaller : CallEffects.EffectSpec)
    (paramTys : List (Ty ι)) (noCbYet : Bool) (nonScopedLinks : HeapLinks.Links)
    (k : Nat) (ik : CallInstKind) :
    checkCallInstVar (reassign G η) inputs polyCodes g nc node fnSlot argTms c ciNode calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik =
      checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ciNode calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik := by
  have hplain : ∀ i, (reassign G η).plain i = G.plain i := fun _ => rfl
  have hi : ∀ S, isInertTy (reassign G η) S = isInertTy G S := fun S => by
    simp only [isInertTy, Parametricity.expand_reassign]; rfl
  unfold checkCallInstVar
  cases ik <;> simp only [isUndefOrNulTy_reassign, extractCbArrowUnique_reassign,
    cbRowMatches_reassign, checkForwardBound_reassign, isInertCbParam_reassign, hplain, hi]

theorem checkCallInst_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (ci : CallInst) :
    checkCallInst (reassign G η) (images.reassign η) codes sums inputs polyCodes g conf node c stepK deriv ci =
      checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci := by
  cases deriv with
  | none => rfl
  | some d =>
    cases node with
    | mk expr cont hand =>
      cases expr with
      | invoke fn recv argTms =>
        cases fn with
        | var fnSlot =>
          simp only [checkCallInst, Parametricity.intRefines_reassign, polyTree_reassign,
            mapCallEffectSpec_reassign, checkCallInstVar_reassign, isInertCbParam_reassign,
            LocalConfinement.confinedCallNormal_reassign]
        | _ => rfl
      | _ => rfl

theorem checkCbNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (sp : SelfPoly) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (cb : CbCallNode) :
    checkCbNode (reassign G η) (images.reassign η) codes sums inputs sp conf node c stepK deriv cb =
      checkCbNode G images codes sums inputs sp conf node c stepK deriv cb := by
  cases deriv with
  | none => rfl
  | some d =>
    cases node with
    | mk expr cont hand =>
      cases expr with
      | invoke fn recv argTms =>
        cases fn with
        | var fnSlot =>
          simp only [checkCbNode, Parametricity.intRefines_reassign, Parametricity.checkTree_reassign,
            Parametricity.requiresTree_reassign, extractCbArrowUnique_reassign,
            LocalConfinement.confinedCallNormal_reassign]
        | _ => rfl
      | _ => rfl

theorem checkOwnStep_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (nEntry : Nat) (sp : SelfPoly) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    checkOwnStep (reassign G η) (images.reassign η) codes sums nEntry sp conf l node c stepK deriv =
      checkOwnStep G images codes sums nEntry sp conf l node c stepK deriv := by
  have hi : ∀ S, isInertTy (reassign G η) S = isInertTy G S := fun S => by
    simp only [isInertTy, Parametricity.expand_reassign]; rfl
  unfold checkOwnStep
  simp only [LocalConfinement.confinedCallNormal_reassign, LocalConfinement.modCallSpec_reassign,
    invokeNoLeak_reassign, invokeNoPrivLeak_reassign, fieldIsInert_reassign, hi]

theorem checkGoalNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    checkGoalNode (reassign G η) (images.reassign η) codes sums inputs polyCodes g conf l node c stepK deriv =
      checkGoalNode G images codes sums inputs polyCodes g conf l node c stepK deriv := by
  unfold checkGoalNode
  simp only [LocalConfinement.callRetAliasSlot_reassign, checkCallInst_reassign, checkCbNode_reassign, checkOwnStep_reassign]


end Verification.PolyCalls
