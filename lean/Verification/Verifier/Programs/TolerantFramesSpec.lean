module

public import Verification.Verifier.Programs.TolerantFramesComposeRunSound

@[expose] public section

/-! # Tolerant frames: soundness of checked closed `EffectSpec` and world-monotone `PlainFreshAt`

When `SinglePass.run` accepts with `effectSpec = some g`, it has checked
`SinglePass.checkWalkEffectSpec` (`g.spec.wf`, `checkStartEntry g.table start`,
and `EffectSpecCheck.checkNode` on every visited node). This module proves:
1. `rolesPreserved_transfer`, `WBelow`: world monotonicity across `Admissible`.
2. `StepPlainFresh`, `stepChecked_plainOwnAlloc`, `plainOwnAlloc_of_plainNew`,
   `promiseOf_result_prim`, `stepExtra_plainFresh`: world-monotone `owner = none`
   (`isConfined = false`) obligations on `isPlainOwnAlloc` and `eff.plainFreshResult`
   calls inside the same step world `U` that preserves the walk's node invariant.
3. `specd_of_walk`: packages `NodesCheckedStep` + `graph_safeV` to discharge
   the `SafePostExcV` `specd` field of `Target.GraphGuarantee` (carrying
   `PlainFreshRegionAt`, `PlainFreshObjectAt`, `PlainFreshArrFieldsAt`) for both
   unframed and confined walks. -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.HeapObservations Verification.EffectSpecCheck Verification.Footprints
open Verification.HeapExpressionRules Verification.PointClaims

section Helpers
variable {ι : Type} [Labels ι]

/-- `RolesPreserved W₀ s.W` transfers across any admissible step `Admissible s s'`. -/
theorem rolesPreserved_transfer {n₀ : Nat} {W₀ : WorldT n₀} {s s' : IndexedHeap}
    (ha : Admissible s s') (hr : EffectSpecCheck.RolesPreserved W₀ s.W) :
    EffectSpecCheck.RolesPreserved W₀ s'.W := by
  intro l role hl
  have h1 := hr l role hl
  exact WExt_roleAt ha.2 (by simpa [roleAt_trunc] using h1)

/-- Lift any `NodesChecked` with `RolesPreserved W₀ s.W`. -/
theorem nodesChecked_rolesPreserved {P : Program} {pre : Nat → Assertion} {Ξres Tres : Fam}
    {m n₀ : Nat} {W₀ : WorldT n₀}
    (hw : NodesChecked P pre Ξres Tres (fun _ => True) (fun _ => True) m) :
    NodesChecked P (fun l ρ m s => pre l ρ m s ∧ EffectSpecCheck.RolesPreserved W₀ s.W)
      Ξres Tres (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => EffectSpecCheck.RolesPreserved W₀ s.W)
    (fun _ _ ha hr => rolesPreserved_transfer ha hr) hw.toR).toPlain

/-- `AdminClosed` lifts across adjoining `RolesPreserved W₀ s.W`. -/
theorem adminClosed_rolesPreserved {pre : Nat → Assertion} {m n₀ : Nat} {W₀ : WorldT n₀}
    (hac : AdminClosed pre m) :
    AdminClosed (fun l ρ m s => pre l ρ m s ∧ EffectSpecCheck.RolesPreserved W₀ s.W) m :=
  fun l ρ s s' ha hh ⟨hp, hr⟩ => ⟨hac l ρ s s' ha hh hp, rolesPreserved_transfer ha hr⟩

/-- `s.W` extends a truncation of `W₀` (`WBelow`), stronger than `RolesPreserved`
and preserved by every admissible transition (`Admissible`). -/
def WBelow {n₀ : Nat} (W₀ : WorldT n₀) (s : IndexedHeap) : Prop :=
  ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W

/-- `WBelow W₀ s` implies `RolesPreserved W₀ s.W`. -/
theorem rolesPreserved_of_wBelow {n₀ : Nat} {W₀ : WorldT n₀} {s : IndexedHeap}
    (hb : WBelow W₀ s) : EffectSpecCheck.RolesPreserved W₀ s.W := by
  obtain ⟨hs, hw⟩ := hb
  intro l role hl
  exact WExt_roleAt hw (by simpa [roleAt_trunc] using hl)

/-- `WBelow W₀ s` transfers across any admissible step `Admissible s s'`. -/
theorem wBelow_transfer {n₀ : Nat} {W₀ : WorldT n₀} {s s' : IndexedHeap}
    (ha : Admissible s s') (hb : WBelow W₀ s) : WBelow W₀ s' := by
  obtain ⟨hs, hw⟩ := hb
  have hs' : s'.n ≤ n₀ := Nat.le_trans ha.1 hs
  refine ⟨hs', WExt_trans ?_ ha.2⟩
  simpa [trunc_trunc] using WExt_trunc ha.1 hw

/-- Lift any `NodesChecked` with `WBelow W₀ s`. -/
theorem nodesChecked_wBelow {P : Program} {pre : Nat → Assertion} {Ξres Tres : Fam}
    {m n₀ : Nat} {W₀ : WorldT n₀}
    (hw : NodesChecked P pre Ξres Tres (fun _ => True) (fun _ => True) m) :
    NodesChecked P (fun l ρ m s => pre l ρ m s ∧ WBelow W₀ s)
      Ξres Tres (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => WBelow W₀ s)
    (fun _ _ ha hb => wBelow_transfer ha hb) hw.toR).toPlain

/-- `AdminClosed` lifts across adjoining `WBelow W₀ s`. -/
theorem adminClosed_wBelow {pre : Nat → Assertion} {m n₀ : Nat} {W₀ : WorldT n₀}
    (hac : AdminClosed pre m) :
    AdminClosed (fun l ρ m s => pre l ρ m s ∧ WBelow W₀ s) m :=
  fun l ρ s s' ha hh ⟨hp, hb⟩ => ⟨hac l ρ s s' ha hh hp, wBelow_transfer ha hb⟩

/-- The `owned` local-confinement slots available to `EffectSpecCheck` at label `l`. -/
def specConfOwned (conf : Option LocalConfinement.Table) : Nat → List Nat :=
  match conf with
  | some tbl => fun l => if tbl.framedNodes.contains l then (tbl.at l).owned else []
  | none => fun _ => []

/-- Unpack `checkWalkEffectSpec` at any visited node with known `P[l]?` and `stepped`. -/
private theorem checkNode_of_walkEffectSpec {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {g : EffectSpecCheck.Goal} {w : SinglePass.Walk ι}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : EffectSpecCheck.ConfinedEntry} {confOwned : Nat → List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    (h : SinglePass.checkWalkEffectSpec G I codes sums P claims start g w (fun _ => none) pub inWidth ce confOwned freshCodes useThrowOnly inTys = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    g.spec.wf = true ∧
    EffectSpecCheck.checkStartEntry g.table start g.confined = true ∧
    ∃ cl, claims[l]? = some cl ∧
      EffectSpecCheck.checkNode G I codes sums g.spec g.onThrow g.freshRegion g.table l
        node cl st.stepK st.stepDeriv (fun _ => false) none pub inWidth ce (confOwned l) freshCodes useThrowOnly inTys g.freshObj g.freshArrFields
        (SinglePass.entrySlotInert (lw.entry.getD { names := [] })) = true := by
  simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at h
  obtain ⟨⟨hwf, hstart⟩, hall⟩ := h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have h1 := List.all_eq_true.mp hall l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at h1
  cases hcl : claims[l]? with
  | none => rw [hcl] at h1; cases h1
  | some cl =>
    rw [hcl] at h1
    exact ⟨hwf, hstart, cl, rfl, h1⟩

/-- World-monotone `owner = none` (`isConfined = false`) obligations on a single
step's exit world `U`, heap `h'`, and result `v`. -/
def StepPlainFresh (G : NormalGraph ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    {mU : Nat} (U : WorldT mU) (h' : Heap) (v : Val) : Prop :=
  (ProgramTyping.isPlainOwnAlloc node.expression = true →
    ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false) ∧
  (∀ d eff, deriv = some d →
    LocalConfinement.derivChecked G images codes sums c node stepK d = true →
    ExpressionEffects.selectedOperands d = true →
    (ProgramCertificates.claim d).type = c.type →
    ExpressionEffects.selectedEffect d = some eff →
    eff.plainFreshResult = true →
    (eff.schema.normal.freshRegionResult = true → ∀ sp, Footprints.spineOf v = some sp → isConfined U sp = false) ∧
    (eff.schema.normal.freshObjectResult = true → ∀ loc ∈ Footprints.ownOf v, isConfined U loc = false) ∧
    (eff.schema.normal.freshArrFieldsResult = true →
      ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, h'[loc]? = some u →
        ∀ sp, Footprints.spineOf u = some sp → isConfined U sp = false) ∧
    (eff.schema.normal.freshBufferResult = true → ∀ sp, HeapKnowledge.elementsOf v = some sp → isConfined U sp = false))

theorem steps_raises_det :
    ∀ {k₁ k₂ : Nat} {h h₁ h₂ : Heap} {t t₁ t₂ e₁ e₂ : Tm},
    Steps k₁ h t h₁ t₁ → Raises t₁ e₁ → Steps k₂ h t h₂ t₂ → Raises t₂ e₂ →
    h₁ = h₂ ∧ t₁ = t₂ ∧ e₁ = e₂
  | 0, 0, _, _, _, _, _, _, _, _, .refl, hr₁, .refl, hr₂ => ⟨rfl, rfl, Raises_det hr₁ hr₂⟩
  | 0, _ + 1, _, _, _, _, _, _, _, _, .refl, hr₁, .next st _, _ => absurd st (raises_no_step hr₁)
  | _ + 1, 0, _, _, _, _, _, _, _, _, .next st _, _, .refl, hr₂ => absurd st (raises_no_step hr₂)
  | _ + 1, _ + 1, _, _, _, _, _, _, _, _, .next st₁ rest₁, hr₁, .next st₂ rest₂, hr₂ => by
    obtain ⟨rfl, rfl⟩ := Step_det st₁ st₂
    exact steps_raises_det rest₁ hr₁ rest₂ hr₂

private theorem safePostExc_map_exc {Ξ₁ Ξ₂ T : Fam} {Qn : Post} {Qe : Heap → Prop}
    (hΞ : ∀ j W e, Ξ₁ j W e → Ξ₂ j W e) :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm},
    SafePostExc Ξ₁ T Qn Qe n W h t → SafePostExc Ξ₂ T Qn Qe n W h t
  | 0, _, _, _, hs => hs
  | _ + 1, _, _, _, ⟨href, hbody⟩ =>
    ⟨href, match hbody with
      | .inl (.inl h) => .inl (.inl h)
      | .inl (.inr ⟨⟨e, hr, hsc, h1⟩, hQe⟩) => .inl (.inr ⟨⟨e, hr, hsc, hΞ _ _ _ h1⟩, hQe⟩)
      | .inr ⟨U, h', t', hx, hu, st, hok, hs'⟩ => .inr ⟨U, h', t', hx, hu, st, hok, safePostExc_map_exc hΞ hs'⟩⟩

/-- `SafePostExc` carries witnessing `Steps` on both normal and raised exits,
together with `RefsOk` of the returned / raised value. -/
theorem safePostExc_with_steps_both {Ξ T : Fam} {Qn : Post} {Qe : Heap → Prop} :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm},
    SafePostExc Ξ T Qn Qe n W h t →
    SafePostExc (fun j U e => Ξ j U e ∧ RefsOk U e ∧ ∃ k h' t', k < n ∧ Steps k h t h' t' ∧ Raises t' e)
      (fun j U u => T j U u ∧ RefsOk U u)
      (fun h' v => Qn h' v ∧ ∃ k, k < n ∧ Steps k h t h' v)
      (fun h' => Qe h' ∧ ∃ k t' e, k < n ∧ Steps k h t h' t' ∧ Raises t' e)
      n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t ⟨href, hbody⟩
    refine ⟨href, ?_⟩
    rcases hbody with (⟨hv, hT, hQn⟩ | ⟨⟨e, hr, hsc, hΞ⟩, hQe⟩) | ⟨U, h', t', hx, hu, st, hok, hs'⟩
    · exact .inl (.inl ⟨hv, ⟨hT, href⟩, hQn, 0, Nat.zero_lt_succ n, .refl⟩)
    · have href_e : RefsOk W e := fun r hrm => href r (Kinds.raises_refs hr r hrm)
      exact .inl (.inr ⟨⟨e, hr, hsc, hΞ, href_e, 0, h, t, Nat.zero_lt_succ n, .refl, hr⟩,
        hQe, 0, t, e, Nat.zero_lt_succ n, .refl, hr⟩)
    · refine .inr ⟨U, h', t', hx, hu, st, hok, ?_⟩
      exact safePostExc_map_exc
        (fun j V e ⟨hΞ, href_e, k, h1, t1, hkn, hst, hr1⟩ =>
          ⟨hΞ, href_e, k + 1, h1, t1, Nat.succ_lt_succ hkn, .next st hst, hr1⟩)
        (SafePostExc.weaken
          (fun h1 v ⟨hQ, k, hkn, hst⟩ => ⟨hQ, k + 1, Nat.succ_lt_succ hkn, .next st hst⟩)
          (fun h1 ⟨hQ, k, t1, e1, hkn, hst, hr1⟩ => ⟨hQ, k + 1, t1, e1, Nat.succ_lt_succ hkn, .next st hst, hr1⟩)
          (ih hs'))

private theorem isPlainOwnAlloc_subst : ∀ {t : Tm} (d : Nat) (v : Tm),
    ProgramTyping.isPlainOwnAlloc t = true → ProgramTyping.isPlainOwnAlloc (subst d v t) = true
  | .makeAt .absent _ _, _, _, _ => rfl
  | .letE _ b, d, v, h => isPlainOwnAlloc_subst (d + 1) v h
  | .var _, _, _, h | .invoke .., _, _, h | .construct .., _, _, h
  | .nul, _, _, h | .undef, _, _, h | .tru, _, _, h | .fls, _, _, h
  | .num _, _, _, h | .str _, _, _, h | .bigint _, _, _, h | .sym _, _, _, h
  | .objAt .., _, _, h | .makeAt (.view ..) _ _, _, _, h | .makeAt (.bound ..) _ _, _, _, h
  | .makeAt (.graph ..) _ _, _, _, h | .readAt .., _, _, h | .indexAt .., _, _, h
  | .writeAt .., _, _, h | .test .., _, _, h | .ite .., _, _, h | .arith .., _, _, h
  | .arr _, _, _, h | .viewSpine .., _, _, h | .arrLit _, _, _, h | .elemAt .., _, _, h
  | .setElem .., _, _, h | .truncSpine .., _, _, h | .lenOf _, _, _, h | .spread _, _, _, h | .throw _, _, _, h
  | .merge .., _, _, h | .makeKey .., _, _, h | .goto .., _, _, h | .frame .., _, _, h => by
    simp [ProgramTyping.isPlainOwnAlloc] at h

private theorem isPlainOwnAlloc_instantiate : ∀ {t : Tm} (d : Nat) (ρ : Env),
    ProgramTyping.isPlainOwnAlloc t = true → ProgramTyping.isPlainOwnAlloc (instantiate d ρ t) = true
  | .makeAt .absent _ _, _, _, _ => rfl
  | .letE _ b, d, ρ, h => isPlainOwnAlloc_instantiate (d + 1) ρ h
  | .var _, _, _, h | .invoke .., _, _, h | .construct .., _, _, h
  | .nul, _, _, h | .undef, _, _, h | .tru, _, _, h | .fls, _, _, h
  | .num _, _, _, h | .str _, _, _, h | .bigint _, _, _, h | .sym _, _, _, h
  | .objAt .., _, _, h | .makeAt (.view ..) _ _, _, _, h | .makeAt (.bound ..) _ _, _, _, h
  | .makeAt (.graph ..) _ _, _, _, h | .readAt .., _, _, h | .indexAt .., _, _, h
  | .writeAt .., _, _, h | .test .., _, _, h | .ite .., _, _, h | .arith .., _, _, h
  | .arr _, _, _, h | .viewSpine .., _, _, h | .arrLit _, _, _, h | .elemAt .., _, _, h
  | .setElem .., _, _, h | .truncSpine .., _, _, h | .lenOf _, _, _, h | .spread _, _, _, h | .throw _, _, _, h
  | .merge .., _, _, h | .makeKey .., _, _, h | .goto .., _, _, h | .frame .., _, _, h => by
    simp [ProgramTyping.isPlainOwnAlloc] at h

private theorem steps_plainOwnAlloc_fields_ge :
    ∀ {k : Nat} {h h' : Heap} {t v : Tm},
    ProgramTyping.isPlainOwnAlloc t = true →
    Steps k h t h' v → isVal v = true →
    ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → h.length ≤ loc := by
  intro k; induction k with
  | zero =>
    intro h h' t v hpo hst hv
    cases hst
    cases t with
    | makeAt _ _ _ => simp [isVal] at hv
    | letE _ _ => simp [isVal] at hv
    | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo
  | succ k ih =>
    intro h h' t v hpo hst hv fs cd oid heq kf loc hmem
    cases hst with
    | next step rest =>
      have hlen : h.length ≤ _ := steps_len_le (.next step .refl)
      cases t with
      | makeAt pr ns args =>
        cases pr with
        | absent =>
          cases step with
          | makeArg _ _ _ =>
            exact Nat.le_trans hlen (ih rfl rest hv fs cd oid heq kf loc hmem)
          | makeFields _ _ =>
            cases rest with
            | next st2 _ => exact absurd st2 (value_no_step rfl)
            | refl =>
              cases heq
              have hsg : ∀ (base : Nat) (ks : List PropKey) (p : PropKey × Nat),
                  p ∈ slots base ks → base ≤ p.2 := by
                intro base ks; induction ks generalizing base with
                | nil => intro p hp; cases hp
                | cons _ ks ih' =>
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact Nat.le_refl base
                  · exact Nat.le_trans (Nat.le_succ base) (ih' (base + 1) p hp')
              exact hsg h.length ns (kf, loc) hmem
        | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo
      | letE a b =>
        have hpb : ProgramTyping.isPlainOwnAlloc b = true := hpo
        cases step with
        | letC _ =>
          exact Nat.le_trans hlen (ih (t := .letE _ b) hpb rest hv fs cd oid heq kf loc hmem)
        | letV _ =>
          exact Nat.le_trans hlen (ih (isPlainOwnAlloc_subst 0 a hpb) rest hv fs cd oid heq kf loc hmem)
      | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo

/-- `PlainNew h.length U` implies every own field of an `isPlainOwnAlloc` result
has `isConfined U loc = false`. -/
theorem plainOwnAlloc_of_plainNew {k mU : Nat} {U : WorldT mU} {h h' : Heap} {t v : Tm} {ρ : Env}
    (hpo : ProgramTyping.isPlainOwnAlloc t = true)
    (hpn : ProgramTyping.PlainNew h.length U)
    (hst : Steps k h (instantiate 0 ρ t) h' v) (hv : isVal v = true) :
    ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false := by
  intro fs cd oid heq kf loc hmem
  have hge := steps_plainOwnAlloc_fields_ge (isPlainOwnAlloc_instantiate 0 ρ hpo) hst hv fs cd oid heq kf loc hmem
  simp only [isConfined]
  cases hr : roleAt U loc with
  | none => rfl
  | some r => simp [hpn loc hge r hr]

private theorem requiresApp_false_of_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {p : ProgramCertificates.Evidence ι} {ownedArr : List Nat}
    (hpo : ProgramTyping.isPlainOwnAlloc (claim p).term = true) :
    PromiseCalls.requiresApp G images k codes sums p ownedArr = false := by
  obtain ⟨j, r, ps⟩ := p
  cases r with
  | app _ | construct _ =>
    simp only [PromiseCalls.requiresApp]
    cases hlocal : decide (LocalUsing G images j _ (ps.map claim) codes (sums := sums) (allowRequires := true)) with
    | false => simp
    | true =>
      have hl := of_decide_eq_true hlocal
      cases j with
      | mk Γ t A =>
        simp only [claim] at hpo
        cases t with
        | makeAt _ _ _ => simp [LocalUsing] at hl
        | letE _ _ => simp [LocalUsing] at hl
        | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo
  | _ => rfl

private theorem requiresTree_false_of_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {p : ProgramCertificates.Evidence ι} {ownedArr : List Nat}
    (hpo : ProgramTyping.isPlainOwnAlloc (claim p).term = true) :
    PromiseCalls.requiresTree G images k codes sums p ownedArr = false := by
  obtain ⟨j, r, ps⟩ := p
  cases r with
  | sub c =>
    cases ps with
    | cons q rest =>
      cases rest with
      | nil =>
        simp only [PromiseCalls.requiresTree]
        cases hlocal : decide (LocalUsing G images j (.sub c) [claim q] codes (sums := sums)) with
        | false => rfl
        | true =>
          have hl := of_decide_eq_true hlocal
          simp only [LocalUsing] at hl
          have htm : (claim q).term = j.term := hl.2.1
          simp only [Bool.true_and]
          exact requiresApp_false_of_plainOwnAlloc (htm ▸ hpo)
      | cons _ _ => rfl
    | nil => rfl
  | app _ | construct _ => exact requiresApp_false_of_plainOwnAlloc hpo
  | _ => rfl

private theorem plainOwnAlloc_not_readSlot {t : Tm} (hpo : ProgramTyping.isPlainOwnAlloc t = true) :
    HeapExpressionRules.readSlot t = none := by
  cases t with
  | makeAt _ _ _ => rfl
  | letE _ _ => rfl
  | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo

private theorem plainOwnAlloc_not_call {t : Tm} (hpo : ProgramTyping.isPlainOwnAlloc t = true) :
    (match t with | .invoke .. | .construct .. => false | _ => true) = true := by
  cases t with
  | makeAt _ _ _ => rfl
  | letE _ _ => rfl
  | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo

private theorem checkStepResult_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {tree : Bool}
    (hpo : ProgramTyping.isPlainOwnAlloc j.term = true)
    (hok : tree = false → passTreeOk G images k codes sums e = true)
    (hc : (HeapExpressionRules.checkStepResult G images j k e codes sums (tree := tree)).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums) :
    HasTyUsing G images j.context j.term j.type := by
  have extract : ∀ (p : ProgramCertificates.Evidence ι), passTree e = some p → claim p = j →
      (tree = true → (HeapExpressionRules.treeChecked G images p codes sums tree).accepted = true) →
      HasTyUsing G images j.context j.term j.type := by
    intro p hpt hcj htr
    cases tree with
    | true =>
      have hacc : checkTreeUsing G images p codes sums = true := htr rfl
      exact hcj ▸ ProgramCertificates.checkTreeUsing_sound p hacc hcodes hsums
    | false =>
      have hok' := hok rfl
      simp only [passTreeOk, hpt, Bool.or_eq_true] at hok'
      rcases hok' with hct | hrt
      · exact hcj ▸ ProgramCertificates.checkTreeUsing_sound p hct hcodes hsums
      · rw [requiresTree_false_of_plainOwnAlloc (hcj ▸ hpo)] at hrt; cases hrt
  have ofCheckedOut : ∀ (p : ProgramCertificates.Evidence ι) (b : Bool) (out' : HeapKnowledge.Knowledge),
      passTree e = some p → (b = true → claim p = j) →
      (HeapExpressionRules.checkedOutput G images p b out' codes sums tree).value = some out →
      HasTyUsing G images j.context j.term j.type := by
    intro p b out' hpt hcj hco
    simp only [HeapExpressionRules.checkedOutput, CheckResult.value_bind_const,
      CheckResult.accepted_ofBool, CheckResult.value_map_const] at hco
    split at hco
    · rename_i hb
      split at hco
      · rename_i ha; exact extract p hpt (hcj hb) (fun _ => ha)
      · cases hco
    · cases hco
  cases e with
  | ordinary p =>
    exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
  | pure p =>
    exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
  | reading p =>
    exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
  | created p =>
    simp only [HeapExpressionRules.checkStepResult, CheckResult.value_bind_const,
      CheckResult.accepted_ofBool] at hc
    split at hc
    · rename_i hd
      split at hc
      · rename_i ha; exact extract p rfl (of_decide_eq_true hd).1 (fun _ => ha)
      · cases hc
    · cases hc
  | allocated p =>
    simp only [HeapExpressionRules.checkStepResult] at hc
    split at hc
    · exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
    · split at hc
      · exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
      · split at hc
        · exact ofCheckedOut p _ _ rfl (fun hb => (of_decide_eq_true hb).1) hc
        · simp at hc
  | typedRead _ _ =>
    simp only [HeapExpressionRules.checkStepResult, plainOwnAlloc_not_readSlot hpo] at hc
    simp at hc
  | observedRead _ _ =>
    simp only [HeapExpressionRules.checkStepResult, plainOwnAlloc_not_readSlot hpo] at hc
    simp [CheckResult.fromOption] at hc
  | slicedRead _ _ _ _ _ =>
    simp only [HeapExpressionRules.checkStepResult, plainOwnAlloc_not_readSlot hpo] at hc
    simp at hc
  | knownValue _ _ =>
    simp only [HeapExpressionRules.checkStepResult, CheckResult.fromOption] at hc
    split at hc
    · rename_i h; obtain ⟨htm, -⟩ := h; rw [htm] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
    · cases hc
  | linkedRead _ _ _ =>
    simp only [HeapExpressionRules.checkStepResult, plainOwnAlloc_not_readSlot hpo] at hc
    simp at hc
  | written _ _ _ _ =>
    simp only [HeapExpressionRules.checkStepResult] at hc
    cases htm : j.term with
    | makeAt _ _ _ => rw [htm] at hc; simp [HeapExpressionRules.writeSlots] at hc
    | letE _ _ => rw [htm] at hc; simp [HeapExpressionRules.writeSlots] at hc
    | _ => rw [htm] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
  | boundedWrite _ _ _ _ =>
    simp [HeapExpressionRules.checkStepResult] at hc
  | boundedLengthWrite _ _ =>
    simp [HeapExpressionRules.checkStepResult] at hc
  | boundedRead _ _ _ =>
    simp [HeapExpressionRules.checkStepResult] at hc
  | ownIndexRead _ _ _ =>
    simp [HeapExpressionRules.checkStepResult] at hc

private theorem selectedEffect_none_of_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {k : HeapKnowledge.Knowledge} :
    ∀ (d : ProgramCertificates.Evidence ι),
      ProgramTyping.isPlainOwnAlloc (claim d).term = true →
      (checkTreeUsing G images d codes sums = true ∨ PromiseCalls.requiresTree G images k codes sums d = true) →
      ExpressionEffects.selectedEffect d = none := by
  intro d hpo hc
  match d with
  | .node j rule ps =>
    have hpo_j : ProgramTyping.isPlainOwnAlloc j.term = true := hpo
    cases rule with
    | app _ =>
      rcases hc with hct | hrt
      · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at hct
        have hl := hct.1
        cases j with | mk Γ t A =>
        cases t <;> simp [ProgramTyping.isPlainOwnAlloc] at hpo_j <;> simp [LocalUsing] at hl
      · rw [requiresTree_false_of_plainOwnAlloc hpo] at hrt; cases hrt
    | callRest _ _ _ _ _ =>
      rcases hc with hct | hrt
      · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at hct
        have hl := hct.1
        cases j with | mk Γ t A =>
        cases t <;> simp [ProgramTyping.isPlainOwnAlloc] at hpo_j <;> simp [LocalUsing] at hl
      · rw [requiresTree_false_of_plainOwnAlloc hpo] at hrt; cases hrt
    | construct _ =>
      rcases hc with hct | hrt
      · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at hct
        have hl := hct.1
        cases j with | mk Γ t A =>
        cases t <;> simp [ProgramTyping.isPlainOwnAlloc] at hpo_j <;> simp [LocalUsing] at hl
      · rw [requiresTree_false_of_plainOwnAlloc hpo] at hrt; cases hrt
    | sub _ =>
      cases ps with
      | nil => rfl
      | cons p rest =>
        cases rest with
        | nil =>
          rcases hc with hct | hrt
          · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hct
            have htm : (claim p).term = j.term := hct.1.2.1
            exact selectedEffect_none_of_plainOwnAlloc (k := k) p (htm ▸ hpo_j)
              (.inl (hct.2 ⟨p, List.Mem.head _⟩ (List.mem_attach _ _)))
          · rw [requiresTree_false_of_plainOwnAlloc hpo] at hrt; cases hrt
        | cons _ _ => rfl
    | _ => rfl

private theorem passRunChecker_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {pc : SinglePass.PassChecker G images} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hpo : ProgramTyping.isPlainOwnAlloc j.term = true)
    (hok : pc.selectChecks = false → passTreeOk G images k codes sums e = true)
    (hsel : (pc.checker.select j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums) :
    ∃ (subtyping : BodySubtyping G), HasTyUsing G images (subtyping := subtyping) j.context j.term j.type := by
  have hrun := pass_select_run hok hsel
  have hnotApp : ∀ p, claim p = j →
      (checkTreeUsing G images p codes sums = true ∨ PromiseCalls.requiresTree G images k codes sums p = true) →
      ExpressionEffects.selectedEffect p = none := fun p hcj hc =>
    selectedEffect_none_of_plainOwnAlloc p (hcj ▸ hpo) hc
  have hrecvNone : PromiseCalls.receiverSlot j.term = none := by
    cases ht : j.term with
    | makeAt _ _ _ => rfl
    | letE _ _ => rfl
    | _ => rw [ht] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
  have hkeepCallF : PromiseCalls.keepsCall G images j e codes sums = false := by
    cases e <;> simp [PromiseCalls.keepsCall]
    rename_i p; intro hcj hsc _
    cases hct : checkTreeUsing G images p codes sums with
    | false => rfl
    | true =>
      have hne := hnotApp p hcj (.inl hct)
      simp [ExpressionEffects.selectedCallWithin, hne] at hsc
  have hfreshCallF : PromiseCalls.freshCall G images j e codes sums = false := by
    cases e <;> simp [PromiseCalls.freshCall]
    rename_i p; by_cases h1 : claim p = j ∧ ExpressionEffects.selectedOperands p = true ∧
        checkTreeUsing G images p codes sums = true
    · simp [h1, hnotApp p h1.1 (.inl h1.2.2)]
    · split <;> simp_all
  have hownCallN : PromiseCalls.ownCall G images j e codes sums = none := by
    simp [PromiseCalls.ownCall, hrecvNone]
  have helemCallN : PromiseCalls.elementsCall G images j e codes sums = none := by
    cases e <;> simp [PromiseCalls.elementsCall, PromiseCalls.stepProof, hrecvNone]
  have hreqCallF : PromiseCalls.requiresCall G images j k e codes sums = false := by
    cases e <;> simp [PromiseCalls.requiresCall]
    rename_i p; intro hcj; exact requiresTree_false_of_plainOwnAlloc (hcj ▸ hpo)
  have hnotBW : ∀ a i v p, e = .boundedWrite a i v p → False := by
    intro a i v p heq; subst heq
    cases pc with
    | ordinary _ =>
      simp only [passRunChecker, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
        CheckResult.map, Option.map_eq_some_iff] at hrun
      obtain ⟨_, hbw, _⟩ := hrun
      split at hbw
      · rename_i hcb
        simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq] at hcb
        have hx := IndexWrites.boundedSlots_eq hcb.1.1.1.1
        rw [hx] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
      · simp at hbw
    | qualified _ _ =>
      simp only [passRunChecker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
        Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
        Checker.subtypingSteps, CheckResult.map, Option.map_eq_some_iff,
        hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte,
        HeapExpressionRules.checkStepResult] at hrun
      obtain ⟨_, h1, _⟩ := hrun; simp at h1
  have hnotBLW : ∀ a i, e = .boundedLengthWrite a i → False := by
    intro a i heq
    subst heq
    cases pc with
    | ordinary _ =>
      simp only [passRunChecker, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
        CheckResult.map, Option.map_eq_some_iff] at hrun
      obtain ⟨_, hlw, _⟩ := hrun
      split at hlw
      · rename_i hcb
        simp only [IndexWrites.boundedLengthWriteCheck, Bool.and_eq_true, beq_iff_eq] at hcb
        have hx := IndexWrites.boundedLengthSlots_eq hcb.1.1.1.1.1
        rw [hx] at hpo
        simp [ProgramTyping.isPlainOwnAlloc] at hpo
      · simp at hlw
    | qualified _ _ =>
      simp only [passRunChecker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
        Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
        Checker.subtypingSteps, CheckResult.map, Option.map_eq_some_iff,
        hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte,
        HeapExpressionRules.checkStepResult] at hrun
      obtain ⟨_, h1, _⟩ := hrun
      simp at h1
  have hnotBR : ∀ a i p, e = .boundedRead a i p → False := by
    intro a i p heq; subst heq
    cases pc with
    | ordinary _ =>
      simp only [passRunChecker, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
        CheckResult.map, Option.map_eq_some_iff] at hrun
      obtain ⟨_, hbr, _⟩ := hrun
      split at hbr
      · rename_i hcb
        unfold IndexWrites.boundedReadCheck at hcb
        cases ht : j.term with
        | makeAt _ _ _ => rw [ht] at hcb; simp [IndexWrites.boundedReadSlots] at hcb
        | letE _ _ => rw [ht] at hcb; simp [IndexWrites.boundedReadSlots] at hcb
        | _ => rw [ht] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
      · simp at hbr
    | qualified _ _ =>
      simp only [passRunChecker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
        Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
        Checker.subtypingSteps, CheckResult.map, Option.map_eq_some_iff,
        hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte,
        HeapExpressionRules.checkStepResult] at hrun
      obtain ⟨_, h1, _⟩ := hrun; simp at h1
  have hnotOIR : ∀ a k p, e = .ownIndexRead a k p → False := by
    intro a key p heq; subst heq
    cases pc with
    | ordinary _ =>
      simp only [passRunChecker, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
        CheckResult.map, Option.map_eq_some_iff] at hrun
      obtain ⟨_, hoir, _⟩ := hrun
      split at hoir
      · rename_i hcb
        unfold IndexWrites.ownIndexReadCheck at hcb
        cases ht : j.term with
        | makeAt _ _ _ => rw [ht] at hcb; simp at hcb
        | letE _ _ => rw [ht] at hcb; simp at hcb
        | _ => rw [ht] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
      · simp at hoir
    | qualified _ _ =>
      simp only [passRunChecker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
        Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
        Checker.subtypingSteps, CheckResult.map, Option.map_eq_some_iff,
        hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte,
        HeapExpressionRules.checkStepResult] at hrun
      obtain ⟨_, h1, _⟩ := hrun; simp at h1
  cases pc with
  | ordinary cbPosts =>
    have hok' := hok rfl
    simp only [passRunChecker, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
      Checker.indexing, Checker.emptyArrays, Checker.negatingSlots, Checker.callbackResultCalls,
      Checker.ensuringCalls, Checker.elementCalls, Checker.requiringCalls, Checker.allocatingCalls,
      Checker.keepingOwnCalls, Checker.keepingCalls, passSteps, CheckResult.map, Option.map_eq_some_iff,
      hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨_, hrun, _⟩ := hrun
    cases he : e with
    | boundedWrite a i v p => exact absurd he (hnotBW a i v p)
    | boundedLengthWrite a i => exact absurd he (hnotBLW a i)
    | boundedRead a i p => exact absurd he (hnotBR a i p)
    | ownIndexRead a key p => exact absurd he (hnotOIR a key p)
    | _ =>
      rw [he] at hrun hok'
      simp only [hok', ↓reduceIte] at hrun
      obtain ⟨_, hrun, _⟩ := hrun
      obtain ⟨_, hrun, _⟩ := hrun
      obtain ⟨_, hrun, _⟩ := hrun
      have hbase : ∃ o, (HeapExpressionRules.checkStepResult G images j k e codes sums (tree := false)).value = some o := by
        rw [he]
        split at hrun
        · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun
          split at hrun
          · split at hrun
            · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
            · exact ⟨_, hrun⟩
          · split at hrun
            · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun
              split at hrun
              · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
              · exact ⟨_, hrun⟩
            · split at hrun
              · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
              · exact ⟨_, hrun⟩
        · split at hrun
          · split at hrun
            · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
            · exact ⟨_, hrun⟩
          · split at hrun
            · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun
              split at hrun
              · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
              · exact ⟨_, hrun⟩
            · split at hrun
              · dsimp only at hrun; obtain ⟨_, hrun, _⟩ := Option.map_eq_some_iff.mp hrun; exact ⟨_, hrun⟩
              · exact ⟨_, hrun⟩
      obtain ⟨o, ho⟩ := hbase
      exact ⟨BodySubtyping.ordinary G images, checkStepResult_plainOwnAlloc hpo (fun _ => he ▸ hok') ho hcodes hsums⟩
  | qualified sub ord =>
    simp only [passRunChecker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
      Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
      Checker.subtypingSteps, CheckResult.map, Option.map_eq_some_iff,
      hkeepCallF, hfreshCallF, hownCallN, helemCallN, hreqCallF, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨_, hrun, _⟩ := hrun
    cases he : e with
    | ordinary p =>
      rw [he] at hrun
      simp only [CheckResult.value_bind_const, CheckResult.accepted_ofBool] at hrun
      change (if decide (claim p = j ∧ checkScope j.context.length j.term = true) &&
        checkTreeWith G images sub.check p codes sums then some _ else none) = some _ at hrun
      split at hrun
      · rename_i tests
        simp only [Bool.and_eq_true, decide_eq_true_eq] at tests
        exact ⟨sub, tests.1.1 ▸ checkTreeWith_sound sub p tests.2 hcodes hsums ord⟩
      · cases hrun
    | _ =>
      rw [he] at hrun
      exact ⟨BodySubtyping.ordinary G images, checkStepResult_plainOwnAlloc (tree := true) hpo (fun h => by cases h) hrun hcodes hsums⟩

/-- Every `isPlainOwnAlloc` step accepted by `StepChecked` (`allowPoly = false`)
allocates all own fields of its returned object with `isConfined = false`. -/
theorem stepChecked_plainOwnAlloc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {pc : PassChecker G images} {codes : CodeEntry ι → Bool}
    {c : PointClaim ι} {node : Node} {entry : SinglePass.State} {ms : List Nat}
    {fresh : Nat} {answers ans : Answered G} {st : Stepped ι} {ownedArr : List Nat}
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m : Nat} {s : IndexedHeap}
    (h : StepChecked G images pc codes c node entry ms fresh answers ans st false ownedArr)
    (hpo : ProgramTyping.isPlainOwnAlloc node.expression = true)
    (hS : StateHolds G entry I start ε ρ m s) (he : EnvOk G c.context ρ s.n s.W)
    (hcodes : CodesSound G codes) (hsum : SummariesSound G images answers.summaries.toList)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    Safe (excOf G) (fun j U v => meaning G c.type j U v ∧
        ∀ fs cd oid, v = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false)
      s.n s.W s.h (instantiate 0 ρ node.expression) := by
  have hk := stateHolds_stepKnowledge hS he c.context.length ms (wholeOf G c.context entry.store node.expression)
  have heR : EnvOk G (jOf G c node entry ms).context ρ s.n s.W := PromiseCalls.envOk_intRefine he hk.1.2.2.2.2.2
  rcases h with ⟨x, hc, -⟩ | ⟨-, effect, a0, hacc, hss⟩
  · obtain ⟨i, hi, -⟩ := copiedOf_some hc
    rw [hi] at hpo; simp [ProgramTyping.isPlainOwnAlloc] at hpo
  · have hsum' := (hss hsum).2
    rcases hacc with hacc1 | ⟨images', cbPosts, hext, hacc2⟩
    · rcases hacc1 with ⟨out, pre, hsel, hpt, -⟩ | ⟨hfalse, -⟩ | ⟨-, p, -, -, hclm, hrt, -⟩
      · obtain ⟨sub, hty⟩ := passRunChecker_plainOwnAlloc (j := jOf G c node entry ms)
          hpo (passTreeCheck_ok hpt) hsel hcodes hsum'
        exact ProgramTyping.HasTyUsing.sound_plainOwnAlloc hty hpo heR s.adm s.ok href
      · cases hfalse
      · rw [requiresTree_false_of_plainOwnAlloc (hclm ▸ hpo)] at hrt; cases hrt
    · rcases hacc2 with ⟨out, pre, hsel, hpt, -⟩ | ⟨hfalse, -⟩ | ⟨-, p, -, -, hclm, hrt, -⟩
      · have hsum2 := ProgramCertificates.summariesSound_knownExt hext hsum'
        obtain ⟨sub, hty⟩ := passRunChecker_plainOwnAlloc (j := jOf G c node entry ms)
          hpo (passTreeCheck_ok hpt) hsel hcodes hsum2
        exact ProgramTyping.HasTyUsing.sound_plainOwnAlloc hty hpo heR s.adm s.ok href
      · cases hfalse
      · rw [requiresTree_false_of_plainOwnAlloc (hclm ▸ hpo)] at hrt; cases hrt

/-- Every checked promise call (`PromiseCalls.promiseOf G d = some _`) returns
a primitive (`true`, `false`, or `undefined`). -/
theorem promiseOf_result_prim {G : NormalGraph ι} {images : InstanceImageCheck G} {d : ProgramCertificates.Evidence ι}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {k : HeapKnowledge.Knowledge}
    {ownedArr : List Nat} {x : CallEffects.Effect × Nat × Ty ι}
    (hp : PromiseCalls.promiseOf G d = some x)
    (hc : checkTreeUsing G images d codes sums = true ∨ PromiseCalls.requiresTree G images k codes sums d ownedArr = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ n W h} (he : EnvOk G (claim d).context ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ (claim d).term)) :
    Safe (excOf G) (fun _ _ u => u = .tru ∨ u = .fls ∨ u = .undef)
      n W h (instantiate 0 ρ (claim d).term) := by
  obtain ⟨⟨Γ, t, A⟩, r0, ps, rfl⟩ := PromiseCalls.promiseOf_app hp
  have hlocal_trees : (∃ allow, LocalUsing G images ⟨Γ, t, A⟩ (.app r0) (ps.map claim) codes (sums := sums) (allowRequires := allow)) ∧
      (∀ e ∈ ps, checkTreeUsing G images e codes sums = true) := by
    rcases hc with hc | hc
    · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      exact ⟨⟨false, hc.1⟩, fun e he' => hc.2 ⟨e, he'⟩ (List.mem_attach _ _)⟩
    · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true] at hc
      exact ⟨⟨true, hc.1.1.2⟩, fun e he' => hc.1.2 ⟨e, he'⟩ (List.mem_attach _ _)⟩
  obtain ⟨⟨allow, hlocal⟩, htrees⟩ := hlocal_trees
  simp only [PromiseCalls.promiseOf] at hp
  split at hp
  case isFalse => contradiction
  rename_i hvals
  simp only [List.all_eq_true, Bool.and_eq_true] at hvals
  have typed : ∀ p ∈ ps.map claim, HasTyUsing G images p.context p.term p.type := by
    intro p hm
    obtain ⟨e, heq, rfl⟩ := List.mem_map.mp hm
    exact checkTreeUsing_sound e (htrees e heq) hcodes hsums
  have hvals' : ∀ p ∈ ps.map claim, ExpressionEffects.valueTerm p.term = true ∧
      checkScope p.context.length p.term = true := by
    intro p hm
    obtain ⟨e, heq, rfl⟩ := List.mem_map.mp hm
    exact hvals e heq
  generalize ps.map claim = qs at hp hlocal typed hvals'
  split at hp
  case h_2 => contradiction
  rename_i f rv args jf jr jas
  obtain ⟨hΓf, htf, hΓr, htr, hargs, hundef, hcontexts, _⟩ := hlocal
  split at hp
  case h_2 => contradiction
  rename_i L S hF
  obtain ⟨s, hs, hsome⟩ := List.exists_of_findSome?_eq_some hp
  split at hsome
  case isFalse => contradiction
  rename_i hsig
  obtain ⟨hrecv, hargsig, hreq, hpre, hpreClean, hpoly⟩ := hsig
  have context : ∀ p ∈ jf :: jr :: jas, p.context = Γ := by
    intro p hp'
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | rfl | hp'
    · exact hΓf
    · exact hΓr
    · exact hcontexts p hp'
  have typed' : ∀ p ∈ jf :: jr :: jas, HasTyUsing G images Γ p.term p.type := by
    intro p hp'; simpa only [context p hp'] using typed p hp'
  have values : ∀ p ∈ jf :: jr :: jas, isVal (instantiate 0 ρ p.term) = true := by
    intro p hp'
    exact ExpressionEffects.valueTerm_instantiate (hvals' p hp').1 (hvals' p hp').2
      (by simpa [claim, context p hp'] using he)
  have refsOf := ExpressionEffects.invoke_refs htf htr hargs hundef href
  cases n with
  | zero => exact href
  | succ n =>
    have member : ∀ p ∈ jf :: jr :: jas, meaning G p.type (n + 1) W (instantiate 0 ρ p.term) := by
      intro p hp'
      exact safe_value_mem (values p hp') ((typed' p hp').sound _ _ h ρ he hw hh (refsOf p hp'))
    have hf := ((represents_raw hF (n + 1) W _) (member jf (by simp))).1
    have hpw := hf.2 s hs
    have hArgs := ExpressionEffects.argument_values (ps := jas)
      (fun p hp' => typed' p (by simp [hp'])) (fun p hp' => values p (by simp [hp'])) he hw hh
      (fun p hp' => refsOf p (by simp [hp']))
    have actual : (jas.take args.length).map (fun p => instantiate 0 ρ p.term) = args.map (instantiate 0 ρ) := by
      simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρ)) hargs
    have ha : ArgsShort (jas.map (fun p => meaning G p.type)) (n + 1) W (args.map (instantiate 0 ρ)) := by
      rw [← actual]
      apply ArgsShort_of_pad (pad := (jas.drop args.length).map (fun p => instantiate 0 ρ p.term))
      · intro v hv'
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
        simp [hundef p hp', instantiate]
      · simpa [← List.map_append, List.take_append_drop] using hArgs
    have hvs : CallArguments.Values (args.map (instantiate 0 ρ)) := by
      rw [← actual]
      intro v hv'
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
      exact values p (by simp [List.mem_of_mem_take hp'])
    have hr := member jr (by simp)
    have hrval := values jr (by simp)
    rw [hargsig, hrecv] at hpw
    have hs' := CallEffects.call_safe hpoly
      (P := ArgsShort (jas.map (fun p => meaning G p.type)))
      (Adm.of_transfer (fun ha j hj U hx => ArgsShort_transfer (fun T hm => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm; exact meaning_adm G p.type) ha j hj U hx))
      (meaning_adm G jr.type) (by simpa [List.map_map, Function.comp_def, CallEffects.PolyArgsShort.eq_none hpoly] using hpw) hr hrval hvs ha hw hh
      (CallEffects.Effect.requires_none hreq hpre hpreClean _ _ _)
      (by simpa [claim, htf, htr, instantiate, instantiateArgs_eq_map] using href)
    have hterm : instantiate 0 ρ (.invoke f rv args) = .invoke (instantiate 0 ρ jf.term)
        (instantiate 0 ρ jr.term) (args.map (instantiate 0 ρ)) := by
      simp [instantiate, instantiateArgs_eq_map, htf, htr]
    simp only [claim]
    rw [hterm]
    refine HeapObservations.SafePostW.erase
      (HeapObservations.consequence (fun _ _ u hu => ?_) (fun _ _ _ => trivial) hs')
    split at hsome
    · rename_i p heff
      simp only [CallEffects.Effect.result, heff, CallEffects.TypePromise.result] at hu
      rcases hu with ⟨rfl, _⟩ | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · rename_i p heff
      simp only [CallEffects.Effect.result, heff, CallEffects.TypePromise.result] at hu
      exact .inr (.inr hu.1)
    · contradiction

/-- Boolean test matching `stepExtra_plainFresh`'s call branch: a checked
non-promise call derivation whose selected effect carries `plainFreshResult`. -/
def isPlainFreshCall (G : NormalGraph ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  match deriv with
  | some d =>
    (ProgramCertificates.claim d).type == c.type &&
    LocalConfinement.derivChecked G images codes sums c node stepK d &&
    ExpressionEffects.selectedOperands d &&
    (PromiseCalls.promiseOf G d).isNone &&
    match ExpressionEffects.selectedEffect d with
    | some eff => eff.plainFreshResult
    | none => false
  | none => false

/-- Extract the 4 world-monotone `isConfined = false` clauses from `Effect.exitPost`'s
7th conjunct (`eff.plainFreshResult = true`) after truncating `s₁.W` to `W'`. -/
theorem plainFreshResult_of_exitPost {eff : CallEffects.Effect} {mU : Nat}
    {s₀ s₁ : IndexedHeap} {W' : WorldT mU} {hm : mU ≤ s₁.n} {r : Val} {args : List Val} {v : Val}
    (hU : trunc mU hm s₁.W = W')
    (hpf : eff.plainFreshResult = true)
    (hexit : eff.exitPost .normal r args s₀ s₁ v) :
    (eff.schema.normal.freshRegionResult = true → ∀ sp, Footprints.spineOf v = some sp → isConfined W' sp = false) ∧
    (eff.schema.normal.freshObjectResult = true → ∀ loc ∈ Footprints.ownOf v, isConfined W' loc = false) ∧
    (eff.schema.normal.freshArrFieldsResult = true →
      ∀ kf loc, (kf, loc) ∈ fieldsOf v → ∀ u, s₁.h[loc]? = some u →
        ∀ sp, Footprints.spineOf u = some sp → isConfined W' sp = false) ∧
    (eff.schema.normal.freshBufferResult = true → ∀ sp, HeapKnowledge.elementsOf v = some sp → isConfined W' sp = false) := by
  obtain ⟨hfr, hfo, hfaf, hfb⟩ := hexit.2.2.2.2.2.1 rfl hpf
  have htr : ∀ loc, isConfined s₁.W loc = false → isConfined W' loc = false := by
    intro loc hl; rw [← hU]; simpa [isConfined, roleAt_trunc] using hl
  exact ⟨fun h sp hsp => htr sp (hfr h sp hsp),
    fun h loc hloc => htr loc (hfo h loc hloc),
    fun h kf loc hm u hu sp hsp => htr sp (hfaf h kf loc hm u hu sp hsp),
    fun h sp hel => htr sp (hfb h sp hel)⟩

theorem selectedEffect_is_call {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {k : HeapKnowledge.Knowledge}
    {eff : CallEffects.Effect} :
    ∀ (q : ProgramCertificates.Evidence ι), ExpressionEffects.selectedEffect q = some eff →
      (checkTreeUsing G images q codes sums = true ∨ PromiseCalls.requiresTree G images k codes sums q = true) →
      (match (ProgramCertificates.claim q).term with | .invoke .. | .construct .. => true | _ => false) = true := by
  intro q hsq hcq
  match q with
  | .node jq rq psq =>
    cases rq with
    | app _ | construct _ =>
      rcases hcq with hct | hrt
      · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at hct
        have hl := hct.1
        cases jq with | mk Γq tq Aq => cases tq <;> first | rfl | simp [LocalUsing] at hl
      · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true, decide_eq_true_eq] at hrt
        have hl := hrt.1.1.2
        cases jq with | mk Γq tq Aq => cases tq <;> first | rfl | simp [LocalUsing] at hl
    | callRest _ _ _ _ _ =>
      rcases hcq with hct | hrt
      · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at hct
        have hl := hct.1
        cases jq with | mk Γq tq Aq => cases tq <;> first | rfl | simp [LocalUsing] at hl
      · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp] at hrt
    | sub _ =>
      cases psq with
      | nil => simp [ExpressionEffects.selectedEffect] at hsq
      | cons q1 rest =>
        cases rest with
        | nil =>
          rcases hcq with hct | hrt
          · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hct
            have htm1 : (ProgramCertificates.claim q1).term = jq.term := hct.1.2.1
            exact htm1 ▸ selectedEffect_is_call (k := k) q1 hsq (.inl (hct.2 ⟨q1, List.Mem.head _⟩ (List.mem_attach _ _)))
          · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at hrt
            have htm1 : (ProgramCertificates.claim q1).term = jq.term := hrt.1.2.1
            have hra := hrt.2
            cases q1 with
            | node jq1 rq1 psq1 =>
              cases rq1 <;> simp [PromiseCalls.requiresApp] at hra
              · have hl := hra.1.1.2; cases jq1 with | mk Γ1 t1 A1 => simp only [ProgramCertificates.claim] at htm1 ⊢; rw [← htm1]; cases t1 <;> first | rfl | simp [LocalUsing] at hl
              · have hl := hra.1.1.2; cases jq1 with | mk Γ1 t1 A1 => simp only [ProgramCertificates.claim] at htm1 ⊢; rw [← htm1]; cases t1 <;> first | rfl | simp [LocalUsing] at hl
        | cons _ _ => simp [ExpressionEffects.selectedEffect] at hsq
    | _ => simp [ExpressionEffects.selectedEffect] at hsq

/-- Discharge `StepPlainFresh` for any checked node `na` (unframed walks) by
combining `hjY` with `stepChecked_plainOwnAlloc`, `selected_exits_sound` /
`requiresTree_exits_sound`, or `promiseOf_result_prim`. -/
theorem stepExtra_plainFresh {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images}
    {P : Program} {w : Walk ι} {startNames : List Nat} {ctx : Nat → List (Ty ι)}
    {ε : HeapKnowledge.EntryState} {l m : Nat} {ownedArr : List Nat}
    {na : NodeChecked G images codes pc P w startNames ctx l false ownedArr} {ys : List (PromiseCalls.Yield ι)}
    {ρ : Env} {s : IndexedHeap} {cn ce : Footprints.Closed}
    (hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s)
    (he : EnvOk G na.c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds na.st.stepK ε ρ s.h)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images_c sums)
    (hye : StepYieldsEmpty G na.node na.st → ys = [])
    (hjY : SafePostExc (excOf G) (fun j U u => meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u)
      (fun h' v => cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h')
      (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression))
    (hr : RefsOk s.W (instantiate 0 ρ na.node.expression)) :
    ∃ Extra : Fam,
      SafePostExc (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u)
        (fun h' v => cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h')
        (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
      (∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
        (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v) →
        (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ Extra (s'.n + 1) U v) →
        StepPlainFresh G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv s'.W s'.h v) := by
  by_cases hpo : ProgramTyping.isPlainOwnAlloc na.node.expression = true
  · have hy : ys = [] := hye ⟨by
        generalize na.node.expression = expr at hpo ⊢
        cases expr with | makeAt _ _ _ => rfl | letE _ _ => rfl | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo,
      .inr (.inr (by
        generalize na.node.expression = expr at hpo ⊢
        cases expr with | makeAt _ _ _ => rfl | letE _ _ => rfl | _ => simp [ProgramTyping.isPlainOwnAlloc] at hpo))⟩
    have hsafe := stepChecked_plainOwnAlloc na.hstep hpo hS he hcodes na.sums hr
    refine ⟨fun _ U u => ∀ fs cd oid, u = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false, ?_, ?_⟩
    · have hs' : SafePost (excOf G)
          (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧
            ∀ fs cd oid, u = .objAt fs cd oid → ∀ kf loc, (kf, loc) ∈ fs → isConfined U loc = false)
          (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
        HeapObservations.consequence
          (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hy]; intro _ hm; cases hm⟩, h2⟩)
          (fun _ _ _ => trivial) (HeapObservations.of_safe hsafe)
      exact SafePostExc.conj_post hjY hs'
    · intro s' v _ _ _ ⟨U, hU, hown⟩
      refine ⟨fun _ fs cd oid hv kf loc hmem => ?_, fun d eff _ hdc _ _ heff _ => ?_⟩
      · rw [← hU]; simpa [isConfined, roleAt_trunc] using hown fs cd oid hv kf loc hmem
      · simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdc
        have hnone := selectedEffect_none_of_plainOwnAlloc d (hdc.1.1 ▸ hpo) hdc.2
        rw [hnone] at heff; cases heff
  · by_cases hpfc : isPlainFreshCall G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv = true
    · have hcomm : ∃ d, na.st.stepDeriv = some d ∧ (ProgramCertificates.claim d).type = na.c.type ∧
            LocalConfinement.derivChecked G images_c codes sums na.c na.node na.st.stepK d = true ∧
            ExpressionEffects.selectedOperands d = true ∧ (PromiseCalls.promiseOf G d).isNone = true ∧
            ∃ eff, ExpressionEffects.selectedEffect d = some eff := by
        cases hsd : na.st.stepDeriv with
        | none => simp [isPlainFreshCall, hsd] at hpfc
        | some d =>
          simp only [isPlainFreshCall, hsd] at hpfc
          cases hse : ExpressionEffects.selectedEffect d with
          | none => simp [hse] at hpfc
          | some eff =>
            simp only [hse, Bool.and_eq_true, beq_iff_eq] at hpfc
            exact ⟨d, rfl, hpfc.1.1.1.1, hpfc.1.1.1.2, hpfc.1.1.2, hpfc.1.2, eff, hse⟩
      obtain ⟨d, hsd, hty, hdrv, hsel_op, hprom, eff, hse⟩ := hcomm
      simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdrv
      obtain ⟨⟨htm, href_ctx⟩, htree_or_req⟩ := hdrv
      have hcall_head : (match na.node.expression with | .invoke .. | .construct .. => true | _ => false) = true :=
        htm ▸ selectedEffect_is_call (k := na.st.stepK) d hse htree_or_req
      have hy : ys = [] := hye ⟨by
          generalize na.node.expression = expr at hcall_head ⊢
          cases expr <;> first | rfl | simp at hcall_head,
        .inl (by rw [hsd]; simpa using hprom)⟩
      have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
        PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
      obtain ⟨pad, _, hv_call⟩ : ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
          SafePostExcV (excOf G) (meaning G na.c.type)
            (eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
              (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
            (eff.heldExc (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
              (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
            s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
        rcases htree_or_req with hchk_t | hreq_t
        · obtain ⟨pad, hpad, _, hsV⟩ := ExpressionEffects.selected_exits_sound d hchk_t hsel_op hse hcodes hsums hed s.adm s.ok (htm ▸ hr)
          rw [htm, hty] at hsV; exact ⟨pad, hpad, hsV⟩
        · obtain ⟨eff', hse', hrun_req⟩ := PromiseCalls.requiresTree_exits_sound hcodes hsums d hreq_t
          rw [hse] at hse'; cases hse'
          obtain ⟨pad, hpad, hsV⟩ := hrun_req hed hkS s.adm s.ok (htm ▸ hr)
          rw [htm, hty] at hsV; exact ⟨pad, hpad, hsV⟩
      let Qcall := eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h
      refine ⟨fun j U u => ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
          0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u, ?_, ?_⟩
      · have hs' : SafePost (excOf G)
            (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧
              ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
                0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u)
            (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
          HeapObservations.consequence
            (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hy]; intro _ hm; cases hm⟩, h2⟩)
            (fun _ _ _ => trivial) (safePostExcV_into_result_ok s.adm s.ok hv_call)
        exact SafePostExc.conj_post hjY hs'
      · intro s' v _ hv ⟨k, _, hst⟩ ⟨U, hU, hQ⟩
        obtain ⟨hposU, hadmU, hokU, s₀, _, hexitW⟩ := hQ s'.h hv ⟨k, hst⟩
        let s₁ : IndexedHeap := ⟨s'.n + 1, U, s'.h, hposU, hadmU, hokU⟩
        have hexit := hexitW s₀.pos s₀.adm s₀.ok hposU hadmU hokU
        refine ⟨fun hpo2 => absurd hpo2 hpo, fun d' eff' hsd' _ _ _ hse' hpf_eff => ?_⟩
        rw [hsd] at hsd'; cases hsd'
        rw [hse] at hse'; cases hse'
        exact plainFreshResult_of_exitPost (s₁ := s₁) (hm := Nat.le_succ s'.n) hU hpf_eff hexit
    · refine ⟨fun _ _ _ => True,
        SafePostExc.conj_post hjY (HeapObservations.consequence (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ h => h) hjY.post),
        fun s' v _ hv ⟨k, hkn, hst⟩ _ => ⟨fun hpo2 => absurd hpo2 hpo, fun d eff hsd hdc hops hty hse hpf_eff => ?_⟩⟩
      cases hprom : PromiseCalls.promiseOf G d with
      | none =>
        exfalso; apply hpfc
        simp [isPlainFreshCall, hsd, hty, hdc, hops, hprom, hse, hpf_eff]
      | some x =>
        simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdc
        have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
          PromiseCalls.envOk_intRefines hdc.1.2 he hkS.2.2.2.2.2
        have hprim := promiseOf_result_prim hprom hdc.2 hcodes hsums hed s.adm s.ok (hdc.1.1 ▸ hr)
        rw [hdc.1.1] at hprim
        obtain ⟨_, _, _, _, _, _, _, hv_prim⟩ := EffectSpecCheck.safe_steps_val hkn s.adm s.ok hst hprim hv
        rcases hv_prim with rfl | rfl | rfl <;>
          exact ⟨fun _ _ h => by simp [Footprints.spineOf, fieldsOf] at h,
            fun _ _ h => by simp [Footprints.ownOf, fieldsOf] at h,
            fun _ _ _ h => by simp [fieldsOf] at h,
            fun _ _ h => by simp [HeapKnowledge.elementsOf] at h⟩

/-- `NodesCheckedV` paired with a step-world predicate `stepOk l ρ s s' v`
holding in the SAME step world `s'.W` that preserves `pre`. -/
def NodesCheckedStep (P : Program) (pre : Nat → Assertion) (Ξres Tres : Fam)
    (Qret : WPost)
    (stepOk : Nat → Env → IndexedHeap → IndexedHeap → Val → Prop) (m : Nat) : Prop :=
  ∀ l ρ (s : IndexedHeap), pre l ρ m s → ∃ node, P[l]? = some node ∧
    (RefsOk s.W (instantiate 0 ρ node.expression) → RootsOk s.W ρ →
    ∃ (Ξ T : Fam) (cn ce : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
      SafePostExc Ξ T (fun h' v => cn.Holds s.h h' ∧ Qn h' v) (fun h' => ce.Holds s.h h' ∧ Qe h')
        s.n s.W s.h (instantiate 0 ρ node.expression) ∧
      NodeObligationsV pre Ξres Tres Qret (fun _ _ _ _ => True) Ξ T cn ce Qn Qe ρ m s node.continuation node.handler ∧
      ∀ (s' : IndexedHeap) v, Action cn.fp ρ s s' → isVal v = true → Above T s' v → Qn s'.h v →
        stepOk l ρ s s' v)

end Helpers

section SpecSound
variable {ι : Type} [Labels ι]

private theorem mapEnv_rootsOk {n : Nat} {W : WorldT n} {ρ : Env} {m : PointClaims.Mapping}
    (hρ : RootsOk W ρ) : RootsOk W (PointClaims.mapEnv m ρ) :=
  fun i => hρ (PointClaims.slot m i)

private theorem push_rootsOk {n : Nat} {W : WorldT n} {ρ : Env} {v : Val}
    (hρ : RootsOk W ρ) (hv : RefsOk W v) : RootsOk W (push v ρ) := by
  intro i; cases i with
  | zero => exact hv
  | succ j => exact hρ j

/-- **Discharge `Target.GraphGuarantee.specd` (`SafePostExcV`) together with an
optional world-indexed return postcondition `Qextra`** (used by confined runs to
establish `PreservesClosedPublic` and `PlainFreshRegionAt`/`PlainFreshObjectAt`/
`PlainFreshArrFieldsAt` in the SAME `SafePostExcV` world `V`). -/
theorem specd_of_walk_with {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    (publicEntry : Option (List Nat) := none)
    (modClosureEntry : List Nat := [])
    (extraEntry : (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → Prop := fun _ _ _ => True)
    (hpub_eq : publicEntry = c.confinement.bind (·.modHolders))
    (hp : RunPremises G I c after admits)
    (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    {r : RunWalkA G I c} (hchk : WalkChecked c r) (hpoly : c.poly = none)
    {pre : MixedAssignment ι → (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → Nat → Nat → Assertion}
    {Qextra : MixedAssignment ι → (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → WPost}
    (hwalk : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesCheckedStep c.P (pre η k₀ W₀ ε ε.heap.length) (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (Qextra η k₀ W₀ ε)
        (fun l _ _ s' v => ∀ (hl : r.w.visited l),
          StepPlainFresh (reassign G η) ((after.images I).reassign η) c.codes after.summaries.toList
            (r.node l hl).c (r.node l hl).node (r.node l hl).st.stepK (r.node l hl).st.stepDeriv s'.W s'.h v)
        ε.heap.length)
    (hac : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε, AdminClosed (pre η k₀ W₀ ε ε.heap.length) ε.heap.length)
    (hanti : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε l ρ s, pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      passPreT (reassign G η) r.w (List.range c.inputs.length) ε r.ctx l ρ ε.heap.length s)
    (howned : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hclean : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      ∀ l (_hl : r.w.visited l) ρ (s : IndexedHeap),
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      ∀ x ∈ Target.ownedArrAt c.confinement l, Footprints.NoNonIndexOwnFields (ρ x))
    (hstart : ∀ η, admits η → ∀ ρ (s : IndexedHeap),
      EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
      HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length ρ s.W s.h →
      (∀ i ∈ modClosureEntry, ModuleOwnership.ConfinedClosure s.h.length s.W (ρ i)) →
      extraEntry s.n s.W ⟨ρ, s.h⟩ →
      pre η s.n s.W ⟨ρ, s.h⟩ s.h.length c.start ρ s.h.length s) :
    ∀ sp onThrow freshRegion freshObj freshArrFields ce, Target.specOf c.effectSpec = some (sp, onThrow, freshRegion, freshObj, freshArrFields, ce) →
      ∀ E K, GraphCode.program E K = c.P → ∀ η, admits η → ∀ n W h L d comp,
      EntryHolds (reassign G η) c.inputs c.entrySeparation c.entryIndices (envOf L d) n W h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length (envOf L d) W h →
      ce.HoldsAlways h W (envOf L d) →
      (∀ i ∈ modClosureEntry, ModuleOwnership.ConfinedClosure h.length W (envOf L d i)) →
      extraEntry n W ⟨envOf L d, h⟩ →
      RefsOk W (.goto E K c.start L d comp) →
      SafePostExcV (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun k V h' v => Qextra η n W ⟨envOf L d, h⟩ k V h' v ∧
          sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h' ∧
          (freshRegion = true → ModuleOwnership.PlainFreshRegionAt V h.length h' v) ∧
          (freshObj = true → ModuleOwnership.PlainFreshObjectAt V h.length v) ∧
          (freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt V h.length h' v))
        (fun _ _ h' _ => onThrow = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
        n W h (.goto E K c.start L d comp) := by
  intro sp onThrow freshRegion freshObj freshArrFields ce hsp E K hP η hη n W h L d comp he hpub hce hmcl hextra hgo
  cases hes : c.effectSpec with
  | none => rw [hes] at hsp; cases hsp
  | some g =>
    rw [hes] at hsp
    simp only [Target.specOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsp
    obtain ⟨hacc, hscope, hcodes, hsums, _⟩ := hp
    obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
    have hwes := effectSpec_of_accepts hacc hes hw
    simp only [hpoly, Option.isSome_none, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hwes
    have hwf : g.spec.wf = true := by
      simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.1
    have hstart_tbl : EffectSpecCheck.checkStartEntry g.table c.start g.confined = true := by
      simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.2
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    let G' := reassign G η
    let I' := after.images I
    have hcodes' : CodesSound G' c.codes := codesSound_reassign hcodes η
    have hfc' : EffectSpecCheck.FreshCodesSoundAt G' c.freshCodes := EffectSpecCheck.freshCodesSound_at hfc η
    have hsums' : SummariesSound G' (I'.reassign η) after.summaries.toList :=
      Parametricity.summariesSound_reassign G η I' (ProgramCertificates.summariesSound_knownExt (after.images_knownExt I) hsums)
    obtain ⟨hv_entry, hs, hi, ha, ho⟩ := he
    let ε : HeapKnowledge.EntryState := ⟨envOf L d, h⟩
    have htb : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression := by
      intro node hm
      have hne : node.expression ∈ E := by
        obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp (hP.symm ▸ hm)
        exact (List.of_mem_zip hz).1
      exact Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression hne)
    let P_full : Nat → Assertion := fun l ρ m s =>
      pre η n W ε h.length l ρ m s ∧
      WBelow W s ∧
      RootsOk s.W ρ ∧
      ((g.onThrow = false ∧ (g.table.at l).throwOnly = true) ∨
        (EffectSpecCheck.SpecAtFull G' c.freshCodes g.spec g.onThrow true W g.table ε.env ε.heap l ρ s.h ∧
         EffectSpecCheck.PlainFreshAt s.W g.table l ρ s.h))
    have hdown_full : AdminClosed P_full h.length := by
      intro l ρ s s' hadm hh ⟨hp1, hwb, hρ, hinv⟩
      refine ⟨hac η W ε l ρ s s' hadm hh hp1, wBelow_transfer hadm hwb,
        fun i => RefsOk_mono hadm.2 (RefsOk_trunc hadm.1 (hρ i)), ?_⟩
      rcases hinv with hdead | ⟨hsatF, hpf⟩
      · exact .inl hdead
      · exact .inr ⟨hh ▸ hsatF, hh ▸ hpf.mono hadm.1 hadm.2 s.ok hρ⟩
    have hwalk_step := hwalk η hη W ε ho htb
    have hnodesV : NodesCheckedV c.P P_full (excOf G')
        (GoalHolds G' c.goal (c.goal.argument ε.env))
        (fun k V h' v => Qextra η n W ε k V h' v ∧
          g.spec.Holds (CallEffects.WorldPreds.ofWorld W) ε.env ε.heap h' ∧
          (g.freshRegion = true → ModuleOwnership.PlainFreshRegionAt V h.length h' v) ∧
          (g.freshObj = true → ModuleOwnership.PlainFreshObjectAt V h.length v) ∧
          (g.freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt V h.length h' v))
        (fun _ _ h' _ => g.onThrow = true → g.spec.Holds (CallEffects.WorldPreds.ofWorld W) ε.env ε.heap h')
        h.length := by
      intro l ρ s ⟨hp1, hwb, hρ_inv, hinv⟩
      obtain ⟨node, hP_l, hck⟩ := hwalk_step l ρ s hp1
      obtain ⟨hpass, hctx_ok⟩ := hanti η W ε l ρ s hp1
      have hroles : EffectSpecCheck.RolesPreserved W s.W := rolesPreserved_of_wBelow hwb
      have hl : r.w.visited l := hpass.1
      let na0 := r.node l hl
      have hpf_flag : c.poly.isSome = false := by simp [hpoly]
      let na : NodeChecked G' (I.reassign η) c.codes pc' c.P r.w (List.range c.inputs.length) r.ctx l false (Target.ownedArrAt c.confinement l) :=
        (nodeChecked_reassign hpc na0).castAllowPoly hpf_flag
      have hnode_eq : node = na.node := by
        have h1 := na.hP; rw [hP_l] at h1; exact Option.some.inj h1
      subst hnode_eq
      have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
      obtain ⟨lw, hlw, hvis⟩ := hl'
      have hstep_rec := hst_eq l hl
      simp only [hlw, Option.bind_some] at hstep_rec
      obtain ⟨-, -, cl, hcl, hchk_l⟩ := checkNode_of_walkEffectSpec hwes hlw hvis na0.hP hstep_rec
      obtain ⟨_, _, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
      have hlt_cl : l < c.claims.length := by
        cases hlt' : decide (l < c.claims.length) with
        | true => exact of_decide_eq_true hlt'
        | false =>
          have : c.claims[l]? = none := List.getElem?_eq_none (by simpa using hlt')
          rw [this] at hcl; cases hcl
      have hcl_eq : cl = na0.c := by
        have h1 : c.claims[l] = cl := by
          have := List.getElem?_eq_getElem hlt_cl
          rw [hcl] at this; exact Option.some.inj this.symm
        change cl = (r.node l hl).c
        rw [hrc, hclaimed]; simpa [hlt_cl] using h1.symm
      subst hcl_eq
      have hlw_entry : lw.entry.getD { names := [] } = na.entry := by
        have h1 : na.entry = r.w.entry l := na.hentry
        rw [h1, hweq]; simp [ofPass, hlw]
      have hchk_re : EffectSpecCheck.checkNode G' (I'.reassign η) c.codes after.summaries.toList
          g.spec g.onThrow g.freshRegion g.table l na.node na.c na.st.stepK na.st.stepDeriv
          (fun _ => false) none (c.confinement.bind (·.modHolders)) c.inputs.length
          g.confined (specConfOwned c.confinement l) c.freshCodes true c.inputs g.freshObj g.freshArrFields
          (SinglePass.entrySlotInert na.entry) = true := by
        have hre := EffectSpecCheck.checkNode_reassign G η I' c.codes after.summaries.toList
          g.spec g.onThrow g.freshRegion g.table l na0.node na0.c na0.st.stepK na0.st.stepDeriv
          (fun _ => false) none (c.confinement.bind (·.modHolders)) c.inputs.length
          g.confined (specConfOwned c.confinement l) c.freshCodes true c.inputs g.freshObj g.freshArrFields
          (SinglePass.entrySlotInert na.entry)
        exact hre.trans (hlw_entry ▸ hchk_l)
      have hS : StateHolds G' na.entry (r.w.implies l) (List.range c.inputs.length) ε ρ h.length s := na.hentry ▸ hpass.2
      have hextra_l : ∀ j, j < na.c.context.length → SinglePass.entrySlotInert na.entry j = true →
          fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none := fun j _ hi => by
        obtain ⟨V, harr, hobj, hmem⟩ := entrySlotInert_sound hS hi
        exact EffectSpecCheck.valueSet_inert_sound harr hobj hmem
      have he_l : EnvOk G' na.c.context ρ s.n s.W := na.hctx ▸ hctx_ok
      refine ⟨na.node, hP_l, fun href hρ => ?_⟩
      obtain ⟨Ξ, T, cn, ce_cl, Qn, Qe, hsaf, hobl, hstep_ok⟩ := hck href hρ
      obtain ⟨-, hkS, -, _, _, hparts⟩ :=
        stepChecked_parts_clean na.hstep hS na.wf na.below na.width he_l hcodes' na.sums (hclean η hη W ε l hl ρ s hp1)
      have hsafe_ty := SafePostW.erase (SafePostExc.post (hparts.1 href hρ))
      have hsaf_st := safePostExc_with_steps_both hsaf
      refine ⟨fun j U e => Ξ j U e ∧ RefsOk U e ∧ ∃ k h' t', k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' t' ∧ Raises t' e,
        fun j U u => T j U u ∧ RefsOk U u,
        cn, ce_cl,
        fun h' v => Qn h' v ∧ ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v,
        fun h' => Qe h' ∧ ∃ k t' e, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' t' ∧ Raises t' e,
        SafePostExc.weaken (fun h' v ⟨⟨hc1, hq1⟩, hst1⟩ => ⟨hc1, hq1, hst1⟩)
          (fun h' ⟨⟨hc1, hq1⟩, hst1⟩ => ⟨hc1, hq1, hst1⟩) hsaf_st,
        ⟨fun j U h' v hv hT hcn ⟨hQn, _⟩ => hobl.shape j U h' v hv hT.1 hcn hQn, ?_, ?_⟩⟩
      -- Normal exit
      · intro s' v hact hv ⟨U, hU, hT_U, hvref_U⟩ ⟨hQn, k, hkn, hst⟩
        have hnorm0 := hobl.normal s' v hact hv ⟨U, hU, hT_U⟩ hQn
        have hwb' : WBelow W s' := wBelow_transfer hact.1 hwb
        have hρ' : RootsOk s'.W ρ := fun i => RefsOk_mono hact.1.2 (RefsOk_trunc hact.1.1 (hρ i))
        have hvref' : RefsOk s'.W v := hU ▸ RefsOk_trunc (Nat.le_succ _) hvref_U
        have hown_l : ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
            (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → s'.h[loc]? = some u :=
          howned η hη W ε htb l hl ρ s s'.h v k hp1 href hρ hv hst hkn
        have hstep_pf := hstep_ok s' v hact hv ⟨U, hU, hT_U⟩ hQn hl
        have hthrowOnly_exit : g.onThrow = false → (g.table.at l).throwOnly = true →
            (na.node.continuation = .ret →
              g.spec.Holds (CallEffects.WorldPreds.ofWorld W) ε.env ε.heap s'.h ∧
              (g.freshRegion = true → ModuleOwnership.PlainFreshRegionAt s'.W h.length s'.h v) ∧
              (g.freshObj = true → ModuleOwnership.PlainFreshObjectAt s'.W h.length v) ∧
              (g.freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt s'.W h.length s'.h v)) ∧
            ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
              ((g.onThrow = false ∧ (g.table.at t.label).throwOnly = true) ∨
               (EffectSpecCheck.SpecAtFull G' c.freshCodes g.spec g.onThrow true W g.table ε.env ε.heap t.label
                  (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h ∧
                EffectSpecCheck.PlainFreshAt s'.W g.table t.label
                  (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h)) := fun honF hto => by
          have hchk_to := hchk_re
          unfold EffectSpecCheck.checkNode at hchk_to
          simp only [honF, hto, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.and_eq_true] at hchk_to
          have hnorm_to := hchk_to.1
          split at hnorm_to
          · rename_i e heq
            rw [heq] at hst; simp only [instantiate] at hst
            exact absurd hv (EffectSpecCheck.throw_no_val hst)
          · simp only [Bool.and_eq_true] at hnorm_to
            refine ⟨fun hcr => (by rw [hcr] at hnorm_to; cases hnorm_to.1), fun t pushed hm => .inl ⟨honF, ?_⟩⟩
            exact List.all_eq_true.mp hnorm_to.2 (t, pushed) hm
        have hinv_exit :
            (na.node.continuation = .ret →
              g.spec.Holds (CallEffects.WorldPreds.ofWorld W) ε.env ε.heap s'.h ∧
              (g.freshRegion = true → ModuleOwnership.PlainFreshRegionAt s'.W h.length s'.h v) ∧
              (g.freshObj = true → ModuleOwnership.PlainFreshObjectAt s'.W h.length v) ∧
              (g.freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt s'.W h.length s'.h v)) ∧
            ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
              ((g.onThrow = false ∧ (g.table.at t.label).throwOnly = true) ∨
               (EffectSpecCheck.SpecAtFull G' c.freshCodes g.spec g.onThrow true W g.table ε.env ε.heap t.label
                  (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h ∧
                EffectSpecCheck.PlainFreshAt s'.W g.table t.label
                  (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h)) := by
          rcases hinv with ⟨honF, hto⟩ | ⟨hsatF, hpf⟩
          · exact hthrowOnly_exit honF hto
          · by_cases hdead_l : (g.onThrow = false ∧ (g.table.at l).throwOnly = true)
            · exact hthrowOnly_exit hdead_l.1 hdead_l.2
            · have hsat_l : EffectSpecCheck.SpecAt g.spec W g.table ε.env ε.heap l ρ s.h := by
                rcases hsatF with ⟨_, honF, hto⟩ | ⟨hsat', _⟩
                · exact absurd ⟨honF, hto⟩ hdead_l
                · exact hsat'
              obtain ⟨_, hret_sp, hexits_sp⟩ := EffectSpecCheck.checkNode_sound_normal_full
                (G := G') (images := I'.reassign η) (codes := c.codes) (sums := after.summaries.toList)
                (ε := ε) hchk_re hwf hcodes' hfc' hsums' ho (GraphCode.goto_refs hgo).2 hroles (hpub_eq ▸ hpub) hce
                hwb (fun _ => hv_entry) hown_l (fun _ => hpf) he_l hρ hkS hsatF hsafe_ty href hv hst hkn hextra_l
              obtain ⟨mU, _, U', _, _, _, _, hT_ty⟩ := EffectSpecCheck.safe_steps_val hkn s.adm s.ok hst hsafe_ty hv
              have hT_inert' : True → LocalConfinement.inertTy G' na.c.type = true →
                  fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := fun _ hin =>
                EffectSpecCheck.inert_fields_view (LocalConfinement.inertTy_sound hin hT_ty)
              have hs_triv : Safe (excOf G') (fun _ _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
                Safe_mono s.n (fun _ _ _ _ _ => trivial) s.W s.h _ hsafe_ty
              obtain ⟨_, hpf_ok⟩ := EffectSpecCheck.checkNode_sound_plainFresh
                (G := G') (images := I'.reassign η) (codes := c.codes) (sums := after.summaries.toList)
                (mU := s'.n) (hmU := hact.1.1) (U := s'.W) (T := fun _ _ _ => True)
                hchk_re hcodes' hsums' ho he_l hρ hkS hsat_l hpf hT_inert' hs_triv href hv hst hkn
                hact.1.2 s'.ok trivial (fun _ => hstep_pf.1) (fun _ => hstep_pf.2) hextra_l
              obtain ⟨hret_pf, hexits_pf⟩ := hpf_ok (fun ⟨_, h1, h2⟩ => hdead_l ⟨h1, h2⟩)
              refine ⟨fun hcr => ?_, fun t pushed hm => .inr ⟨hexits_sp t pushed hm, hexits_pf t pushed hm⟩⟩
              obtain ⟨hsh, hfr1, hfo1, hfaf1⟩ := hret_sp hcr
              obtain ⟨hfr2, hfo2, hfaf2⟩ := hret_pf hcr
              exact ⟨hsh, fun h => ⟨hfr1 h, hfr2 h⟩, fun h => ⟨hfo1 h, hfo2 h⟩, fun h => ⟨hfaf1 h, hfaf2 h⟩⟩
        cases hk : na.node.continuation with
        | ret =>
          rw [hk] at hnorm0
          exact ⟨hnorm0.1, hnorm0.2, hinv_exit.1 hk⟩
        | bind tgt =>
          rw [hk] at hnorm0
          exact ⟨hnorm0, hwb', mapEnv_rootsOk (push_rootsOk hρ' hvref'),
            hinv_exit.2 tgt true (by simp [LocalConfinement.normalExits, hk])⟩
        | effect tgt =>
          rw [hk] at hnorm0
          exact ⟨hnorm0, hwb', mapEnv_rootsOk hρ',
            hinv_exit.2 tgt false (by simp [LocalConfinement.normalExits, hk])⟩
        | branch y n =>
          rw [hk] at hnorm0
          rcases hnorm0 with ⟨rfl, hy⟩ | ⟨rfl, hn⟩
          · exact .inl ⟨rfl, hy, hwb', mapEnv_rootsOk hρ',
              hinv_exit.2 y false (by simp [LocalConfinement.normalExits, hk])⟩
          · exact .inr ⟨rfl, hn, hwb', mapEnv_rootsOk hρ',
              hinv_exit.2 n false (by simp [LocalConfinement.normalExits, hk])⟩
        | branchBind y n =>
          rw [hk] at hnorm0
          rcases hnorm0 with ⟨rfl, hy⟩ | ⟨rfl, hn⟩
          · exact .inl ⟨rfl, hy, hwb', mapEnv_rootsOk (push_rootsOk hρ' hvref'),
              hinv_exit.2 y true (by simp [LocalConfinement.normalExits, hk])⟩
          · exact .inr ⟨rfl, hn, hwb', mapEnv_rootsOk (push_rootsOk hρ' hvref'),
              hinv_exit.2 n true (by simp [LocalConfinement.normalExits, hk])⟩
        | tagBind tag y n =>
          rw [hk] at hnorm0
          rcases hnorm0 with ⟨ht, hy⟩ | ⟨ht, hn⟩
          · exact .inl ⟨ht, hy, hwb', mapEnv_rootsOk (push_rootsOk hρ' hvref'),
              hinv_exit.2 y true (by simp [LocalConfinement.normalExits, hk])⟩
          · exact .inr ⟨ht, hn, hwb', mapEnv_rootsOk (push_rootsOk hρ' hvref'),
              hinv_exit.2 n true (by simp [LocalConfinement.normalExits, hk])⟩
      -- Raise / handler exit
      · intro s' e hact hsc ⟨U, hU, hΞ_U, href_eU, k₂, h₂, t₂, _, hst₂, hraise₂⟩ ⟨hQe, k, t', e', hkn, hst, hraise⟩
        obtain ⟨_, _, he_eq⟩ := steps_raises_det hst hraise hst₂ hraise₂
        subst he_eq
        have hraise0 := hobl.raise s' e' hact hsc ⟨U, hU, hΞ_U⟩ hQe
        have hwb' : WBelow W s' := wBelow_transfer hact.1 hwb
        have hρ' : RootsOk s'.W ρ := fun i => RefsOk_mono hact.1.2 (RefsOk_trunc hact.1.1 (hρ i))
        have href_e' : RefsOk s'.W e' := hU ▸ RefsOk_trunc (Nat.le_succ _) href_eU
        have hsatF_l : EffectSpecCheck.SpecAtFull G' c.freshCodes g.spec g.onThrow true W g.table ε.env ε.heap l ρ s.h := by
          rcases hinv with ⟨honF, hto⟩ | ⟨hsatF, _⟩
          · exact .inl ⟨rfl, honF, hto⟩
          · exact hsatF
        obtain ⟨hexc', hhand'⟩ := EffectSpecCheck.checkNode_sound_handler_full (ε := ε) hchk_re hwf hcodes' hsums'
          ho (GraphCode.goto_refs hgo).2 hroles (hpub_eq ▸ hpub) he_l hρ hkS hsatF_l hsafe_ty href hraise hst hkn hextra_l
        cases hh : na.node.handler with
        | none =>
          rw [hh] at hraise0
          exact ⟨hraise0.1, fun hot => hexc' (.inl hot)⟩
        | some tgt =>
          rw [hh] at hraise0
          refine ⟨hraise0, hwb', mapEnv_rootsOk (push_rootsOk hρ' href_e'), ?_⟩
          rcases hinv with ⟨honF, hto⟩ | ⟨_, hpf⟩
          · left
            unfold EffectSpecCheck.checkNode at hchk_re
            simp only [honF, hto, Bool.not_false, Bool.true_and, ↓reduceIte, hh, Bool.and_eq_true] at hchk_re
            exact ⟨honF, hchk_re.2⟩
          · have hpf_h := EffectSpecCheck.checkNode_sound_handler_plainFresh
              (G := G') (images := I'.reassign η) (codes := c.codes) (sums := after.summaries.toList)
              (mU := s'.n) (hmU := hact.1.1) (U := s'.W) (h' := s'.h) (e := e')
              hchk_re hρ hpf hact.1.2 tgt hh
            rcases hpf_h with ⟨_, honF, hto⟩ | hpf'
            · exact .inl ⟨honF, hto⟩
            · exact .inr ⟨hhand' tgt hh, hpf'⟩
    exact graph_safeV (hP ▸ hnodesV) hdown_full n W h _ _ .goto ha ho
      (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
      (fun hq ha' ho' => ⟨hstart η hη (envOf L d) ⟨n, W, h, hq, ha', ho'⟩ hv_entry hs hi hpub hmcl hextra,
        ⟨Nat.le_refl n, by rw [trunc_id]; exact WExt_refl W⟩,
        (GraphCode.goto_refs hgo).2,
        .inr ⟨.inr ⟨EffectSpecCheck.specAt_start hstart_tbl hce, EffectSpecCheck.freshClosuresAt_start hstart_tbl⟩,
          EffectSpecCheck.PlainFreshAt.start hstart_tbl⟩⟩)

/-- **Discharge `Target.GraphGuarantee.specd` (`SafePostExcV`)** without an extra
return postcondition. -/
theorem specd_of_walk {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    (publicEntry : Option (List Nat) := none)
    (modClosureEntry : List Nat := [])
    (hpub_eq : publicEntry = c.confinement.bind (·.modHolders))
    (hp : RunPremises G I c after admits)
    (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    {r : RunWalkA G I c} (hchk : WalkChecked c r) (hpoly : c.poly = none)
    {pre : MixedAssignment ι → (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → Nat → Nat → Assertion}
    (hwalk : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesCheckedStep c.P (pre η k₀ W₀ ε ε.heap.length) (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ _ _ _ => True)
        (fun l _ _ s' v => ∀ (hl : r.w.visited l),
          StepPlainFresh (reassign G η) ((after.images I).reassign η) c.codes after.summaries.toList
            (r.node l hl).c (r.node l hl).node (r.node l hl).st.stepK (r.node l hl).st.stepDeriv s'.W s'.h v)
        ε.heap.length)
    (hac : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε, AdminClosed (pre η k₀ W₀ ε ε.heap.length) ε.heap.length)
    (hanti : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε l ρ s, pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      passPreT (reassign G η) r.w (List.range c.inputs.length) ε r.ctx l ρ ε.heap.length s)
    (howned : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hclean : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      ∀ l (_hl : r.w.visited l) ρ (s : IndexedHeap),
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      ∀ x ∈ Target.ownedArrAt c.confinement l, Footprints.NoNonIndexOwnFields (ρ x))
    (hstart : ∀ η, admits η → ∀ ρ (s : IndexedHeap),
      EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
      HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length ρ s.W s.h →
      (∀ i ∈ modClosureEntry, ModuleOwnership.ConfinedClosure s.h.length s.W (ρ i)) →
      pre η s.n s.W ⟨ρ, s.h⟩ s.h.length c.start ρ s.h.length s) :
    ∀ sp onThrow freshRegion freshObj freshArrFields ce, Target.specOf c.effectSpec = some (sp, onThrow, freshRegion, freshObj, freshArrFields, ce) →
      ∀ E K, GraphCode.program E K = c.P → ∀ η, admits η → ∀ n W h L d comp,
      EntryHolds (reassign G η) c.inputs c.entrySeparation c.entryIndices (envOf L d) n W h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length (envOf L d) W h →
      ce.HoldsAlways h W (envOf L d) →
      (∀ i ∈ modClosureEntry, ModuleOwnership.ConfinedClosure h.length W (envOf L d i)) →
      RefsOk W (.goto E K c.start L d comp) →
      SafePostExcV (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun _ V h' v => sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h' ∧
          (freshRegion = true → ModuleOwnership.PlainFreshRegionAt V h.length h' v) ∧
          (freshObj = true → ModuleOwnership.PlainFreshObjectAt V h.length v) ∧
          (freshArrFields = true → ModuleOwnership.PlainFreshArrFieldsAt V h.length h' v))
        (fun _ _ h' _ => onThrow = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
        n W h (.goto E K c.start L d comp) := by
  intro sp onThrow freshRegion freshObj freshArrFields ce hsp E K hP η hη n W h L d comp he hpub hce hmcl hgo
  exact HeapObservations.SafePostExcV.weaken (fun _ _ _ _ h => h.2) (fun _ _ _ _ h => h)
    (specd_of_walk_with publicEntry modClosureEntry (fun _ _ _ => True) hpub_eq hp hfc hchk hpoly
      (Qextra := fun _ _ _ _ _ _ _ _ => True) hwalk hac hanti howned hclean
      (fun η hη ρ s hv hs hi hpub hmcl _ => hstart η hη ρ s hv hs hi hpub hmcl)
      sp onThrow freshRegion freshObj freshArrFields ce hsp E K hP η hη n W h L d comp he hpub hce hmcl trivial hgo)

end SpecSound

end Verification.TolerantFrames
