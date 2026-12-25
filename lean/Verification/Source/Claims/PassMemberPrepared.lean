module

import all Init.Util
import all Verification.Source.SourceRequests
public import Verification.Source.Claims.MemberRun
import all Verification.Source.Claims.MemberRun
import all Verification.Source.Claims.CallbackPost

public section

/-! Loop-invariant member preparation (`MemberPrep`), prepared single-pass
execution (`passMemberGraphPrepared`), and its exact equivalence to
`passMemberGraph` (`passMemberGraphPrepared_eq`). -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open EquationGraphs (Tree)

/-- Loop-invariant preparation of an unqualified member across settling rounds:
its expression obligations, rendered node plans, vocabulary, proposed fresh
heads, nested closure checks (`codesInOrder`), and confinement proposal.
None of these depend on `r.candidates` or main-graph given lines (`graph`,
`regional`, `footprintRegional`). -/
structure MemberPrep (F : EquationStore.Frozen) where
  e : List (ProgramCertificates.Evidence (EquationStore.CheckedLabel F.equations F.primitive))
  rendered : List (ProgramCertificates.Evidence (EquationStore.CheckedLabel F.equations F.primitive))
  pool : List (Ty (EquationStore.CheckedLabel F.equations F.primitive))
  givenFresh : Array (List Nat)
  codeRuns : List (CodeRun (EquationStore.CheckedLabel F.equations F.primitive)
    (CertificateProducer.Answered (StoreView.graph F.store)))
  table : List (CodeEntry (EquationStore.CheckedLabel F.equations F.primitive))
  sumsAnswers : CertificateProducer.Answered (StoreView.graph F.store)
  cbPostCodes : List (CodeEntry (EquationStore.CheckedLabel F.equations F.primitive))
  cbAnswers : CertificateProducer.Answered (StoreView.graph F.store)
  confinement : Option LocalConfinement.Table
  freshCodes : List (CodeEntry (EquationStore.CheckedLabel F.equations F.primitive))
  freshAnswers : CertificateProducer.Answered (StoreView.graph F.store)
  vocabBase : CertificateProducer.VocabularyBase (EquationStore.CheckedLabel F.equations F.primitive)
  isPoly : Bool := false
  polyGoal : Option (PolyCalls.Goal × LocalConfinement.Table) := none

/-- Compute `MemberPrep` once for an unqualified member whose preliminary
checks and expression obligations succeed. Returns `none` otherwise (so the
caller falls back to `passMemberGraph`). -/
def FilePlans.prepareMember (f : FilePlans) (fuel : Nat) (i : Nat)
    («given» : Option (Std.HashMap String Json)) : Option (MemberPrep f.F) :=
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let answers : CertificateProducer.Answered G := {}
  match f.plans[i]? with
  | some (.ok (.graph _ _ r)) =>
    let bounded := !(r.footprint == .top && !r.onThrow && !r.fresh) &&
      !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)
    if !(RequestJson.asyncEffects r.async r.footprint && (!r.async || !r.fresh) &&
        RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated) then none
    else if bounded && !(r.footprint != .top || r.fresh) then none
    else if !r.ensures.isEmpty && r.qualification.isSome then none
    else if r.qualification.isSome then none
    else
    let labels := SinglePass.timedKind "outside: search labels" fun _ => r.searchLabels
    match SinglePass.timedKind "outside: expression claims searched" fun _ =>
        ExpressionClaims.produceUsing G I labels (StoreView.valid r.types)
          (StoreView.projection r.types) fuel r.obligations { answers with summaries := #[], summaryAnswers := {} } with
    | .error _ => none
    | .ok (e, next) =>
      let (rendered, next) := SinglePass.timedKind "outside: node plans rendered" fun _ =>
        ExpressionClaims.renderKnownUsing G I labels (StoreView.valid r.types) r.nodePlans next
      let vocabBase := SinglePass.timedKind "outside: vocabulary" fun _ => CertificateProducer.vocabularyBase G labels
      let pool := SinglePass.timedKind "outside: vocabulary" fun _ => CertificateProducer.vocabularyFrom vocabBase r.claims r.inputs
      let line := given.bind fun m => m.get? (f.fr.unitId i)
      let givenFresh := proposeFreshHeads G r.program r.claims r.start
      let codeStep := runCodeStep G I r (f.fr.unitId i) given none line vocabBase fuel (e ++ rendered)
      if isPolyUnit G r then
        let (codeRuns, table, accCodes, sumsAnswers) := polyCodesInOrder G r codeStep next
        let (cbPostCodes, cbAnswers) := computeCbPostCodes G I r vocabBase pool fuel (e ++ rendered) (GraphCode.admits table) accCodes sumsAnswers givenFresh
        let pg := PolyCalls.proposePolyGoal G r.program r.claims r.start
          r.poly (!r.receiver) r.confinedEntry r.publicEntry [] none (r.inputs.length - r.siblings.length)
        some ⟨e, rendered, pool, givenFresh, codeRuns, table, sumsAnswers, cbPostCodes, cbAnswers, none, [], cbAnswers, vocabBase, true, some pg⟩
      else
        let (codeRuns, table, sumsAnswers) := codesInOrder (·.1.entry) codeStep [] next r.codes.zipIdx
        let (cbPostCodes, cbAnswers) := computeCbPostCodes G I r vocabBase pool fuel (e ++ rendered) (GraphCode.admits table) r.codes.zipIdx sumsAnswers givenFresh
        let confinement := proposeConfinement (f.fr.isInitialization i) G r.program r.claims r.start [] r.publicEntry (r.effectSpec.isSome && r.publicEntry.isSome) (preservesPublicTarget r) r.confinedEntry.modOwned r.confinedEntry.modCells r.confinedEntry.modClosure (noPrivLeakTarget r)
        let (freshCodes, freshAnswers) := computeFreshCodes G I r vocabBase fuel (e ++ rendered) (GraphCode.admits (table ++ cbPostCodes)) cbAnswers
        some ⟨e, rendered, pool, givenFresh, codeRuns, table, sumsAnswers, cbPostCodes, cbAnswers, confinement, freshCodes, freshAnswers, vocabBase, false, none⟩
  | _ => none

/-- `passMemberGraph` at `compare := false, debugNode := 1000000000, repeats := 1,
observe := none, framed := [], fallback := true` reusing a precomputed
`MemberPrep`. Proved equal to `passMemberGraph` by
`passMemberGraphPrepared_eq`. -/
def FilePlans.passMemberGraphPrepared (f : FilePlans) (fuel : Nat) (i : Nat)
    («given» : Option (Std.HashMap String Json)) (counting grading : Bool)
    (prep : MemberPrep f.F) :
    Except String (MemberRun (EquationStore.CheckedLabel f.F.equations f.F.primitive)
      (CertificateProducer.Answered (StoreView.graph f.F.store))) :=
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  match (f.plans[i]?).getD (.error s!"no unit {i}") with
  | .error err => .error err
  | .ok (.graph name _ r) =>
    let bounded := !(r.footprint == .top && !r.onThrow && !r.fresh) &&
      !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)
    if !(RequestJson.asyncEffects r.async r.footprint && (!r.async || !r.fresh) &&
        RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated) then
      .ok (.before name (.refused "the declared effect"))
    else if bounded && !(r.footprint != .top || r.fresh) then
      .ok (.before name (.refused "the declared effect"))
    else if !r.ensures.isEmpty && r.qualification.isSome then
      .ok (.before name (.refused "a postcondition"))
    else if r.qualification.isSome then
      .ok (.before name (.refused "a qualified body"))
    else
    let bound := if bounded then some (RunBound.ofRequest r.footprint r.onThrow r.fresh) else none
    let line := given.bind fun m => m.get? (f.fr.unitId i)
    let main : GivenHeads _ := match line with
      | some l => match (l.getObjVal? "graph").bind (GivenHeads.fromJson r.program.length) with
        | Except.ok g => g
        | Except.error _ => {}
      | none => {}
    match prep.codeRuns.find? fun c => !(c.outcome matches .accepted) with
    | some c => .ok { name, codes := prep.codeRuns, outcome := c.outcome, line := c.line }
    | none =>
      let codes := GraphCode.admits (prep.table ++ prep.cbPostCodes)
      if prep.isPoly then
        .ok (passPolyMember G I name r prep.vocabBase prep.pool fuel 1000000000 prep.e prep.rendered
          prep.codeRuns codes prep.cbAnswers #[] main.implies main.args main.inputs prep.givenFresh counting grading
          prep.polyGoal prep.cbPostCodes)
      else match r.regional with
      | some (_, regions) =>
        if r.async || r.fresh || !GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions then
          .ok { name, codes := prep.codeRuns, outcome := .refused "spine regions" }
        else
          .ok (f.passOrdinaryMember fuel i name r prep.vocabBase prep.pool 1000000000 prep.e prep.rendered
            prep.codeRuns codes prep.cbAnswers prep.cbPostCodes (prep.freshCodes, prep.freshAnswers) prep.confinement
            bound line #[] main.implies main.args main.inputs prep.givenFresh none none false counting grading [] true)
      | none =>
        .ok (f.passOrdinaryMember fuel i name r prep.vocabBase prep.pool 1000000000 prep.e prep.rendered
          prep.codeRuns codes prep.cbAnswers prep.cbPostCodes (prep.freshCodes, prep.freshAnswers) prep.confinement
          bound line #[] main.implies main.args main.inputs prep.givenFresh none none false counting grading [] true)

/-- Member `i` of `g` differs from `f` at most in `r.candidates`, sharing `F` and `fr`. -/
def SameMemberPrep (f g : FilePlans) (i : Nat) : Prop :=
  ∃ (hF : g.F = f.F), g.fr = f.fr ∧
    ∃ (n : String) (p : Span)
      (r₁ r₂ : SourceRequest (EquationStore.Checked f.F.equations f.F.primitive)
        (EquationStore.CheckedLabel f.F.equations f.F.primitive)),
      f.plans[i]? = some (.ok (.graph n p r₁)) ∧
      hF ▸ g.plans[i]? = some (.ok (.graph n p r₂)) ∧
      r₂ = { r₁ with candidates := r₂.candidates }

theorem SameMemberPrep.of_prepareMember {f : FilePlans} {fuel i : Nat}
    {given : Option (Std.HashMap String Json)} {prep : MemberPrep f.F}
    (h : f.prepareMember fuel i given = some prep) : SameMemberPrep f f i := by
  unfold FilePlans.prepareMember at h
  cases hp : f.plans[i]? with
  | none => rw [hp] at h; cases h
  | some p =>
    cases p with
    | error _ => rw [hp] at h; cases h
    | ok p =>
      cases p with
      | graph n pos r => exact ⟨rfl, rfl, n, pos, r, r, hp, hp, rfl⟩

theorem SameMemberPrep.dropCandidates {f g : FilePlans} {i l : Nat} {drop : List HeapKnowledge.Candidate}
    (h : SameMemberPrep f g i) : SameMemberPrep f (g.dropCandidates i l drop) i := by
  rcases f with ⟨pf, frf, Ff, plansf, slotsf, prf, pdf⟩
  rcases g with ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩
  obtain ⟨hF, hfr, n, pos, r₁, r₂, hf, hg, hr⟩ := h
  dsimp only at hF hfr hf hg
  subst hF
  dsimp only at hg
  have hdrop : (FilePlans.dropCandidates ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩ i l drop).plans[i]? =
      some (.ok (.graph n pos { r₂ with candidates := r₂.candidates.map fun (l', as) =>
        if l' == l then (l', as.filter (!drop.contains ·)) else (l', as) })) := by
    unfold FilePlans.dropCandidates
    dsimp only
    rw [List.getElem?_map, List.getElem?_zipIdx]
    simp only [Nat.zero_add, hg, Option.map_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Except.map, FunctionPlan.mapRequest]
  exact ⟨rfl, hfr, n, pos, r₁, _, hf, hdrop, by rw [hr]; rfl⟩

theorem SameMemberPrep.setCandidates {f g : FilePlans} {i : Nat} {cs : List (Nat × List HeapKnowledge.Candidate)}
    (h : SameMemberPrep f g i) : SameMemberPrep f (g.setCandidates i cs) i := by
  rcases f with ⟨pf, frf, Ff, plansf, slotsf, prf, pdf⟩
  rcases g with ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩
  obtain ⟨hF, hfr, n, pos, r₁, r₂, hf, hg, hr⟩ := h
  dsimp only at hF hfr hf hg
  subst hF
  dsimp only at hg
  have hset : (FilePlans.setCandidates ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩ i cs).plans[i]? =
      some (.ok (.graph n pos { r₂ with candidates := cs })) := by
    unfold FilePlans.setCandidates
    dsimp only
    rw [List.getElem?_map, List.getElem?_zipIdx]
    simp only [Nat.zero_add, hg, Option.map_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Except.map, FunctionPlan.mapRequest]
  exact ⟨rfl, hfr, n, pos, r₁, _, hf, hset, by rw [hr]; rfl⟩

theorem searchLabels_with_candidates {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (r : SourceRequest σ ι) (cs : List (Nat × List HeapKnowledge.Candidate)) :
    ({ r with candidates := cs } : SourceRequest σ ι).searchLabels = r.searchLabels := by
  rfl

theorem codeHints_with_candidates {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (r : SourceRequest σ ι) (cs : List (Nat × List HeapKnowledge.Candidate)) :
    ({ r with candidates := cs } : SourceRequest σ ι).codeHints = r.codeHints := by
  rfl

theorem aliases_with_candidates {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (r : SourceRequest σ ι) (cs : List (Nat × List HeapKnowledge.Candidate)) :
    ({ r with candidates := cs } : SourceRequest σ ι).aliases = r.aliases := by
  unfold SourceRequest.aliases
  cases r.qualification <;> rfl

theorem computeCbPostCodes_with_candidates {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (r : SourceRequest σ ι) (cs : List (Nat × List HeapKnowledge.Candidate))
    (vocabBase : CertificateProducer.VocabularyBase ι) (pool : List (Ty ι)) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (baseCodes : CodeEntry ι → Bool)
    (accCodes : List (CodeRequest ι × Nat)) (sumsAnswers : CertificateProducer.Answered G)
    (givenFresh : Array (List Nat)) :
    computeCbPostCodes G I { r with candidates := cs } vocabBase pool fuel knownEv baseCodes accCodes sumsAnswers givenFresh =
      computeCbPostCodes G I r vocabBase pool fuel knownEv baseCodes accCodes sumsAnswers givenFresh := by
  have hal := aliases_with_candidates r cs
  have hch := codeHints_with_candidates r cs
  have hpropose : proposeCapturePre G I { r with candidates := cs } pool fuel knownEv baseCodes sumsAnswers givenFresh =
      proposeCapturePre G I r pool fuel knownEv baseCodes sumsAnswers givenFresh := by
    unfold proposeCapturePre
    simp only [hal]
  have hstep : ∀ tc cap, checkCbPostCodeOne G I { r with candidates := cs } vocabBase fuel knownEv baseCodes tc cap =
      checkCbPostCodeOne G I r vocabBase fuel knownEv baseCodes tc cap := by
    intro tc cap; funext a ⟨q, ci⟩
    unfold checkCbPostCodeOne
    simp only [hch, hal]
  unfold computeCbPostCodes
  have hunit : unitResultElementsClosed G { r with candidates := cs } = unitResultElementsClosed G r := rfl
  have hargs : unitResultElementsCbArgs G { r with candidates := cs } = unitResultElementsCbArgs G r := rfl
  rw [hunit, hargs]
  cases unitResultElementsClosed G r with
  | none => rfl
  | some tc =>
    dsimp only
    split
    · rfl
    · rw [hpropose, hstep tc]

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    Except.bind (Except.ok a) f = f a := rfl

private theorem passPolyMember_polyGoal {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : NormalGraph ι) (I : PositiveCertificates.InstanceImageCheck G)
    (name : String) (r : SourceRequest σ ι)
    (vocabBase : CertificateProducer.VocabularyBase ι) (pool : List (Ty ι))
    (fuel debugNode : Nat) (e rendered : List (ProgramCertificates.Evidence ι))
    (codeRuns : List (CodeRun ι (CertificateProducer.Answered G)))
    (codes : CodeEntry ι → Bool) (cbAnswers : CertificateProducer.Answered G)
    (reference : Array HeapKnowledge.Knowledge)
    (givenImplies : Array (List (PromiseCalls.Implication ι)))
    (givenArgs : Array (List Nat)) (givenInputs : Array (List (Nat × Nat)))
    (givenFresh : Array (List Nat)) (counting grading : Bool)
    (cbPostCodes : List (CodeEntry ι))
    (pg : PolyCalls.Goal × LocalConfinement.Table)
    (hpg : pg = PolyCalls.proposePolyGoal G r.program r.claims r.start
      r.poly (!r.receiver) r.confinedEntry r.publicEntry [] none (r.inputs.length - r.siblings.length)) :
    passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns codes cbAnswers
      reference givenImplies givenArgs givenInputs givenFresh counting grading (some pg) cbPostCodes =
    passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns codes cbAnswers
      reference givenImplies givenArgs givenInputs givenFresh counting grading none cbPostCodes := by
  have hmatch : ∀ (recv : Bool) (nParams : Nat),
      recv = !r.receiver → nParams = r.inputs.length - r.siblings.length →
      ∀ (polyCodes : List (PolyCalls.PolyCodeEntry ι)),
      (if polyCodes.isEmpty = true then
          PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly (!r.receiver) r.confinedEntry r.publicEntry [] none (r.inputs.length - r.siblings.length)
        else
          PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly recv r.confinedEntry r.publicEntry polyCodes none nParams) =
      PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly recv r.confinedEntry r.publicEntry polyCodes none nParams := by
    intro recv nParams hr hn polyCodes; subst hr; subst hn; cases polyCodes <;> rfl
  suffices ∀ a b,
      passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns codes cbAnswers
        reference givenImplies givenArgs givenInputs givenFresh counting grading (some pg) cbPostCodes = a →
      passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns codes cbAnswers
        reference givenImplies givenArgs givenInputs givenFresh counting grading none cbPostCodes = b →
      a = b from this _ _ rfl rfl
  intro a b ha hb
  subst hpg
  unfold passPolyMember at ha hb
  split at ha
  · rename_i h1; rw [ite_eq_left h1] at hb; exact ha.symm.trans hb
  · rename_i h1; rw [ite_eq_right h1] at hb
    split at ha
    · rename_i h2; rw [ite_eq_left h2] at hb; exact ha.symm.trans hb
    · rename_i h2; rw [ite_eq_right h2] at hb
      extract_lets recv nParams at ha
      simp (config := { zeta := false }) only [hmatch recv nParams rfl rfl] at ha
      simp (config := { zeta := false }) only [] at hb
      exact ha.symm.trans hb

theorem passMemberGraphPrepared_eq {f g : FilePlans} {fuel i : Nat}
    {given₀ gv : Option (Std.HashMap String Json)} {counting grading : Bool} {prep : MemberPrep f.F}
    (hF : g.F = f.F)
    (hprep : f.prepareMember fuel i given₀ = some prep)
    (hsame : SameMemberPrep f g i)
    (hcodes : codesOfLine (f.fr.unitId i) gv = codesOfLine (f.fr.unitId i) given₀) :
    g.passMemberGraphPrepared fuel i gv counting grading (hF ▸ prep) =
      g.passMemberGraph fuel i false 1000000000 1 gv none counting grading [] true := by
  rcases f with ⟨pf, frf, Ff, plansf, slotsf, prf, pdf⟩
  rcases g with ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩
  dsimp only at hF
  subst hF
  obtain ⟨_, hfr, n₁, p₁, r₁, r₂, hf, hg, hr⟩ := hsame
  dsimp only at hfr hf hg hprep hcodes ⊢
  subst hfr
  have hsl : r₂.searchLabels = r₁.searchLabels := by rw [hr]; exact searchLabels_with_candidates r₁ r₂.candidates
  have hch : r₂.codeHints = r₁.codeHints := by rw [hr]; exact codeHints_with_candidates r₁ r₂.candidates
  have hal : r₂.aliases = r₁.aliases := by rw [hr]; exact aliases_with_candidates r₁ r₂.candidates
  generalize r₂.candidates = cs at hr
  unfold FilePlans.prepareMember at hprep
  dsimp only at hprep
  rw [hf] at hprep
  dsimp only [SinglePass.timedKind] at hprep
  by_cases h1 : (!(RequestJson.asyncEffects r₁.async r₁.footprint && (!r₁.async || !r₁.fresh) &&
      RequestJson.statedWithin r₁.async r₁.footprint r₁.onThrow r₁.fresh r₁.stated)) = true
  · rw [ite_eq_left h1] at hprep; cases hprep
  rw [ite_eq_right h1] at hprep
  by_cases h2 : ((!(r₁.footprint == .top && !r₁.onThrow && !r₁.fresh) &&
      !(!r₁.fresh && r₁.program.all fun n => Purity.pureTerm n.expression)) &&
      !(r₁.footprint != .top || r₁.fresh)) = true
  · rw [ite_eq_left h2] at hprep; cases hprep
  rw [ite_eq_right h2] at hprep
  by_cases h3 : (!r₁.ensures.isEmpty && r₁.qualification.isSome) = true
  · rw [ite_eq_left h3] at hprep; cases hprep
  rw [ite_eq_right h3] at hprep
  by_cases h4 : r₁.qualification.isSome = true
  · rw [ite_eq_left h4] at hprep; cases hprep
  rw [ite_eq_right h4] at hprep
  cases he : ExpressionClaims.produceUsing (StoreView.graph Fg.store) (StoreView.images Fg.store)
      r₁.searchLabels (StoreView.valid r₁.types) (StoreView.projection r₁.types) fuel r₁.obligations
      { summaries := #[], summaryAnswers := {} } with
  | error _ => rw [he] at hprep; cases hprep
  | ok en =>
    rw [he] at hprep
    dsimp only at hprep
    have hq : r₁.qualification = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hx => h4 (by simp [hx])
    have hcg : ∀ n ci, codeGivenAt (ι := EquationStore.CheckedLabel Fg.equations Fg.primitive) (frg.unitId i) gv n ci =
        codeGivenAt (frg.unitId i) given₀ n ci := codeGivenAt_eq hcodes
    let G : NormalGraph (EquationStore.CheckedLabel Fg.equations Fg.primitive) := StoreView.graph Fg.store
    let I : PositiveCertificates.InstanceImageCheck G := StoreView.images Fg.store
    have hbd1 : (!(RequestJson.asyncEffects r₂.async r₂.footprint && (!r₂.async || !r₂.fresh) &&
        RequestJson.statedWithin r₂.async r₂.footprint r₂.onThrow r₂.fresh r₂.stated)) = false := by
      rw [hr]; exact Bool.eq_false_iff.mpr h1
    have hbd2 : ((!(r₂.footprint == .top && !r₂.onThrow && !r₂.fresh) &&
        !(!r₂.fresh && r₂.program.all fun n => Purity.pureTerm n.expression)) &&
        !(r₂.footprint != .top || r₂.fresh)) = false := by
      rw [hr]; exact Bool.eq_false_iff.mpr h2
    have hq2 : r₂.qualification = none := by rw [hr]; exact hq
    have hprod2 : ExpressionClaims.produceUsing (StoreView.graph Fg.store) (StoreView.images Fg.store)
        r₂.searchLabels (StoreView.valid r₂.types) (StoreView.projection r₂.types) fuel r₂.obligations
        { ({} : CertificateProducer.Answered (StoreView.graph Fg.store)) with summaries := #[], summaryAnswers := {} } = .ok en := by
      rw [hsl, hr]; exact he
    have hrend2 : ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2 =
        ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2 := by
      rw [hsl, hr]
    let g' : FilePlans := { p := pg, fr := frg, F := Fg, plans := plansg, slots := slotsg, proposalRefused := prg, proposalDropped := pdg }
    have hplan : g'.plans[i]? = some (.ok (.graph n₁ p₁ r₂)) := hg
    -- Normalize both sides' common preamble once.
    suffices ∀ res₁ res₂,
        g'.passMemberGraph fuel i false 1000000000 1 gv none counting grading [] true = res₁ →
        g'.passMemberGraphPrepared fuel i gv counting grading prep = res₂ →
        res₂ = res₁ from this _ _ rfl rfl
    intro res₁ res₂ h hp
    unfold FilePlans.passMemberGraph at h
    unfold FilePlans.passMemberGraphPrepared at hp
    dsimp only [g'] at h hp
    rw [hplan] at h hp
    simp only [Option.getD_some, Bind.bind, except_bind_ok, FunctionPlan.certify,
      Pure.pure, Except.pure, SinglePass.timedKind, SinglePass.runRecorded, hbd1, hbd2, hq2, Option.isSome_none,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, hprod2, Bool.not_false, Bool.false_and, Option.map_none,
      Option.bind_none] at h hp
    have hhr0 : List.range (1 - 1) = [] := rfl
    simp only [hhr0, ForIn.forIn, ForIn'.forIn', List.forIn', List.forIn'.loop,
      Pure.pure, Except.pure, except_bind_ok] at h
    have hfind_eq : ∀ (rs : List (CodeRun (EquationStore.CheckedLabel Fg.equations Fg.primitive) (CertificateProducer.Answered G)))
        (p₁ p₂ : CodeRun (EquationStore.CheckedLabel Fg.equations Fg.primitive) (CertificateProducer.Answered G) → Bool),
        (∀ c, p₁ c = p₂ c) → rs.find? p₁ = rs.find? p₂ := by
      intro rs p₁ p₂ hp'; have : p₁ = p₂ := funext hp'; rw [this]
    let step₂ := runCodeStep G I r₂ (frg.unitId i) gv none (gv.bind fun m => m.get? (frg.unitId i))
      (CertificateProducer.vocabularyBase G r₂.searchLabels) fuel
      (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2).1)
    let step₁ := runCodeStep G I r₁ (frg.unitId i) given₀ none (given₀.bind fun m => m.get? (frg.unitId i))
      (CertificateProducer.vocabularyBase G r₁.searchLabels) fuel
      (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
    have hstep_eq : step₂ = step₁ := by
      funext table sumsAnswers ⟨q, ci⟩
      dsimp only [step₂, step₁]
      unfold runCodeStep
      simp only [SinglePass.runRecorded]
      rw [hrend2, hch, hal, hsl, hcg, hr]
    by_cases h5 : isPolyUnit G r₁ = true
    · rw [ite_eq_left h5] at hprep
      have hprepEq := Option.some.inj hprep
      have h5' : isPolyUnit (StoreView.graph Fg.store) r₂ = true := by rw [hr]; exact h5
      simp only [h5', ↓reduceIte] at h
      subst hprepEq
      dsimp only at hp
      simp only [↓reduceIte] at hp
      have hpcio : polyCodesInOrder G r₂ step₂
          (ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2).2 =
          polyCodesInOrder G r₁ step₁
          (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).2 := by
        rw [hrend2, hstep_eq]; unfold polyCodesInOrder; simp only [hch]; rw [hr]
      rw [hpcio] at h
      split at h <;> split at hp
      · rename_i c₁ h₁ _ c₂ h₂
        cases h₁.symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
        rw [← h, ← hp]
      · rename_i c₁ h₁ _ h₂
        cases h₁.symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
      · rename_i _ h₁ _ c₂ h₂
        cases (Option.eq_none_iff_forall_ne_some.mpr h₁).symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
      · rw [← h, ← hp]
        dsimp only
        rw [hrend2, hsl, hr]
        let polyRes := polyCodesInOrder G r₁ step₁
          (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).2
        have hcb := computeCbPostCodes_with_candidates G I r₁ cs
          (CertificateProducer.vocabularyBase G r₁.searchLabels)
          (CertificateProducer.vocabularyFrom (CertificateProducer.vocabularyBase G r₁.searchLabels) r₁.claims r₁.inputs)
          fuel
          (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
          (GraphCode.admits polyRes.2.1) polyRes.2.2.1 polyRes.2.2.2
          (proposeFreshHeads G r₁.program r₁.claims r₁.start)
        rw [hcb]
        exact congrArg Except.ok (passPolyMember_polyGoal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)
    · rw [ite_eq_right h5] at hprep
      have hprepEq := Option.some.inj hprep
      have h5' : isPolyUnit (StoreView.graph Fg.store) r₂ = false := by rw [hr]; exact Bool.eq_false_iff.mpr h5
      simp only [h5', Bool.false_eq_true, ↓reduceIte] at h
      subst hprepEq
      dsimp only at hp
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      have hcio : codesInOrder (·.1.entry) step₂ []
          (ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2).2 r₂.codes.zipIdx =
          codesInOrder (·.1.entry) step₁ []
          (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).2 r₁.codes.zipIdx := by
        rw [hrend2, hstep_eq, hr]
      rw [hcio] at h
      split at h <;> split at hp
      · rename_i c₁ h₁ _ c₂ h₂
        cases h₁.symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
        rw [← h, ← hp]
      · rename_i c₁ h₁ _ h₂
        cases h₁.symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
      · rename_i _ h₁ _ c₂ h₂
        cases (Option.eq_none_iff_forall_ne_some.mpr h₁).symm.trans ((hfind_eq _ _ _ (fun c => by cases c.outcome <;> rfl)).trans h₂)
      · rw [← h, ← hp]
        dsimp only
        let ordRes := codesInOrder (·.1.entry) step₁ []
          (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).2 r₁.codes.zipIdx
        let cbRes := computeCbPostCodes G I r₁
          (CertificateProducer.vocabularyBase G r₁.searchLabels)
          (CertificateProducer.vocabularyFrom (CertificateProducer.vocabularyBase G r₁.searchLabels) r₁.claims r₁.inputs)
          fuel
          (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
          (GraphCode.admits ordRes.2.1) r₁.codes.zipIdx ordRes.2.2
          (proposeFreshHeads G r₁.program r₁.claims r₁.start)
        have hcb : computeCbPostCodes G I r₂ (CertificateProducer.vocabularyBase G r₂.searchLabels)
            (CertificateProducer.vocabularyFrom (CertificateProducer.vocabularyBase G r₂.searchLabels) r₂.claims r₂.inputs)
            fuel
            (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2).1)
            (GraphCode.admits ordRes.2.1) r₂.codes.zipIdx ordRes.2.2
            (proposeFreshHeads G r₂.program r₂.claims r₂.start) = cbRes := by
          rw [hrend2, hsl, hr]
          exact computeCbPostCodes_with_candidates G I r₁ cs _ _ _ _ _ _ _ _
        have hfc : computeFreshCodes G I r₂ (CertificateProducer.vocabularyBase G r₂.searchLabels) fuel
            (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₂.searchLabels (StoreView.valid r₂.types) r₂.nodePlans en.2).1)
            (GraphCode.admits (ordRes.2.1 ++ cbRes.1)) cbRes.2 =
            computeFreshCodes G I r₁ (CertificateProducer.vocabularyBase G r₁.searchLabels) fuel
            (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
            (GraphCode.admits (ordRes.2.1 ++ cbRes.1)) cbRes.2 := by
          unfold computeFreshCodes
          rw [hrend2, hsl]
          have hstepF : checkFreshCodeOne G I r₂ (CertificateProducer.vocabularyBase G r₁.searchLabels) fuel
              (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
              (GraphCode.admits (ordRes.2.1 ++ cbRes.1)) =
              checkFreshCodeOne G I r₁ (CertificateProducer.vocabularyBase G r₁.searchLabels) fuel
              (en.1 ++ (ExpressionClaims.renderKnownUsing G I r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
              (GraphCode.admits (ordRes.2.1 ++ cbRes.1)) := by
            funext a ⟨q, ci⟩; unfold checkFreshCodeOne; rw [hch, hal, hr]
          rw [hstepF, hr]
        cases r₂.regional with
        | none =>
          dsimp only
          rw [hcb, hfc, hrend2, hsl, hr]
          rfl
        | some rg =>
          dsimp only
          split
          · rfl
          · rw [hcb, hfc, hrend2, hsl, hr]
            rfl

end Verification.SourceClaimJson
