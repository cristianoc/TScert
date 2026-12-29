module

public import Verification.Verifier.Programs.EffectSpecCheck.SoundnessStep

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

section Check
variable {ι : Type} [DecidableEq ι]

/-- `argMatchesTy` implies semantic typing `meaning G A m W (instantiate 0 ρ a)`. -/
private theorem argMatchesTy_sound {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W) {a : Tm} {A : Ty ι}
    (hm : argMatchesTy G ctx a A = true) :
    meaning G A n W (instantiate 0 ρ a) := by
  cases a with
  | var u =>
    simp only [argMatchesTy] at hm
    cases hcu : ctx[u]? with
    | none => rw [hcu] at hm; cases hm
    | some B =>
      rw [hcu] at hm
      have hBA : B = A := beq_iff_eq.mp hm
      subst hBA
      simpa [instantiate] using he.2 u B hcu
  | undef =>
    simp only [argMatchesTy] at hm
    simpa [instantiate] using PromiseCalls.admitsUndef_sound hm n W
  | _ => simp [argMatchesTy] at hm

private theorem argsT_of_zip {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W) :
    ∀ {args : List Tm} {As : List (Ty ι)},
    args.length = As.length →
    (args.zip As).all (fun (a, A) => argMatchesTy G ctx a A) = true →
    ArgsT (As.map (meaning G)) n W (instantiateArgs 0 ρ args)
  | [], [], _, _ => by simp [instantiateArgs, ArgsT]
  | a :: rest, A :: As', hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [instantiateArgs, List.map_cons, ArgsT]
    exact ⟨argMatchesTy_sound he hall.1, argsT_of_zip he (Nat.succ.inj hlen) hall.2⟩

private theorem argsShort_of_zip {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W)
    {args : List Tm} {As : List (Ty ι)}
    (hlen : args.length = As.length)
    (hall : (args.zip As).all (fun (a, A) => argMatchesTy G ctx a A) = true) :
    ArgsShort (As.map (meaning G)) n W (instantiateArgs 0 ρ args) := by
  have hilen : (instantiateArgs 0 ρ args).length = args.length := by
    rw [instantiateArgs_eq_map, List.length_map]
  refine ⟨by rw [hilen, List.length_map, hlen]; exact Nat.le_refl _, ?_, ?_⟩
  · rw [hilen, hlen, List.take_of_length_le (by simp)]
    exact argsT_of_zip he hlen hall
  · intro A hA
    rw [hilen, hlen, List.drop_of_length_le (by simp)] at hA
    cases hA

private theorem instantiateArgs_values {width : Nat} {ρ : Env}
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true) :
    ∀ {args : List Tm}, args.all (isPureValArg width) = true →
    CallArguments.Values (instantiateArgs 0 ρ args)
  | [], _ => fun _ h => by cases h
  | a :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isPureValArg_isVal hval_lt hall.1
    · exact instantiateArgs_values hval_lt hall.2 x hx

/-- `captureFieldsSpecOf` over mutated captures that are all `FreshObjectAt m₀`
or inert preserves every location `< m₀` AND satisfies `Post [(.allFields, .any)] ρ h h'`. -/
private theorem captureFieldsSpec_keeps {m₀ n : Nat} {W : WorldT n} {h h' : Heap}
    {arity : Nat} {mutCaps : List Nat} {r : Val} {args caps : List Val} {self : Val} {ρ : Env}
    (hok : HeapOk n W h) (hm₀ : m₀ ≤ h.length)
    (hmut_lt : ∀ ci ∈ mutCaps, ci < caps.length)
    (hcaps_refs : ∀ c ∈ caps, RefsOk W c)
    (hcaps_fresh : ∀ ci ∈ mutCaps, ∀ hci : ci < caps.length,
      FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))
    (hholds : (captureFieldsSpecOf arity mutCaps).Holds (WorldPreds.ofWorld W)
      (envOf (r :: CallArguments.parameters arity args ++ (caps ++ [self])) .nul) h h') :
    (∀ l, l < m₀ → h'[l]? = h[l]?) ∧ Post [(.allFields, .any)] ρ h h' ∧
    (∀ l u, h[l]? = some u → (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u) := by
  let env_c := envOf (r :: CallArguments.parameters arity args ++ (caps ++ [self])) .nul
  have hplen : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
  have hcap_get : ∀ ci (hci : ci < caps.length), env_c (1 + arity + ci) = caps[ci] := by
    intro ci hci
    simp only [env_c, envOf, List.getD_eq_getElem?_getD, List.cons_append]
    have hpre : (r :: CallArguments.parameters arity args).length = 1 + arity := by
      simp [hplen]; omega
    rw [show 1 + arity + ci = (r :: CallArguments.parameters arity args).length + ci by omega]
    rw [show r :: (CallArguments.parameters arity args ++ (caps ++ [self])) =
      (r :: CallArguments.parameters arity args) ++ (caps ++ [self]) from rfl]
    rw [List.getElem?_append_right (by omega)]
    have hsub : (r :: CallArguments.parameters arity args).length + ci -
        (r :: CallArguments.parameters arity args).length = ci := by omega
    rw [hsub, List.getElem?_append_left hci, List.getElem?_eq_getElem hci]; rfl
  have hmem_cap : ∀ l, l < h.length →
      (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l ≠ .keep →
      ∃ ci, ci ∈ mutCaps ∧ ∃ hci : ci < caps.length, l ∈ fieldLocs caps[ci] := by
    intro l hlt hne
    unfold CallEffects.EffectSpec.bnd CallEffects.EffectSpec.cov at hne
    cases hcs : ((captureFieldsSpecOf arity mutCaps).entries.filter
        (fun e => e.1.mem (WorldPreds.ofWorld W) env_c h l)).map Prod.snd with
    | nil =>
      rw [hcs] at hne
      exact absurd rfl hne
    | cons c0 cs0 =>
      have hmem0 : c0 ∈ ((captureFieldsSpecOf arity mutCaps).entries.filter
          (fun e => e.1.mem (WorldPreds.ofWorld W) env_c h l)).map Prod.snd := by rw [hcs]; exact .head _
      obtain ⟨⟨R, c1⟩, hfm, _⟩ := List.mem_map.mp hmem0
      obtain ⟨he, hrm⟩ := List.mem_filter.mp hfm
      simp only [captureFieldsSpecOf, List.mem_map] at he
      obtain ⟨ci, hci_m, hpair⟩ := he
      cases hpair
      have hci : ci < caps.length := hmut_lt ci hci_m
      simp only [CallEffects.EffectRegion.mem,
        Region.mem, List.contains_iff_mem, hcap_get ci hci] at hrm
      exact ⟨ci, hci_m, hci, hrm⟩
  have hloc_info : ∀ l, l < h.length →
      (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l ≠ .keep →
      m₀ ≤ l ∧ (Region.allFields.mem ρ h l = true) ∧ (∀ r, roleAt W l = some r → r.kind ≠ .arraySpine ∧ r.kind ≠ .elem) := by
    intro l hlt hne
    obtain ⟨ci, hci_m, hci, hfl⟩ := hmem_cap l hlt hne
    have hcmem : caps[ci] ∈ caps := List.getElem_mem hci
    have hge : m₀ ≤ l := by
      rcases hcaps_fresh ci hci_m hci with hfo | ⟨hno, _⟩
      · cases hcv : caps[ci] with
        | objAt fs cd oid =>
          rw [hcv] at hfl hfo
          simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter] at hfl
          obtain ⟨⟨k, l'⟩, ⟨hkm, _⟩, rfl⟩ := hfl
          exact hfo.2 l' (List.mem_map.mpr ⟨(k, l'), hkm, rfl⟩)
        | _ => rw [hcv] at hfl; simp [fieldLocs, fieldsOf] at hfl
      · simp [fieldLocs, hno] at hfl
    have hallf_kind : (Region.allFields.mem ρ h l = true) ∧ (∀ r, roleAt W l = some r → r.kind ≠ .arraySpine ∧ r.kind ≠ .elem) := by
      cases hcv : caps[ci] with
      | objAt fs cd oid =>
        rw [hcv] at hfl
        simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter, bne_iff_ne] at hfl
        obtain ⟨⟨k, l'⟩, ⟨hkm, hne_k⟩, rfl⟩ := hfl
        have hsr : SlotRole k (roleAt W l') :=
          (hcaps_refs caps[ci] hcmem) (.slot k l') (by rw [hcv]; exact TolerantFrames.Reach.slot_mem_refs hkm)
        cases hrl : roleAt W l' with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hcat_val : role.category = .value ∧ role.kind ≠ .arraySpine ∧ role.kind ≠ .elem := by
            cases role with
            | mk base o =>
              cases base with
              | field _ | cell _ => exact ⟨rfl, by simp [Role.kind, BaseRole.kind], by simp [Role.kind, BaseRole.kind]⟩
              | spine sf =>
                cases sf with
                | array => exact absurd hsr hne_k
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr
          obtain ⟨v, hv, hcat, -⟩ := hok.2 l' role hrl
          have hna : isArr v = false := by
            have hcc := Cat.category hcat
            rw [hcat_val.1] at hcc
            cases hv0 : v <;> (rw [hv0] at hcc; simp [isArr, contentsCategory] at hcc ⊢)
          have hns : isSpineCell h l' = false := by
            cases hsc : isSpineCell h l' with
            | false => rfl
            | true =>
              obtain ⟨o, hre⟩ := Footprints.HeapOk.isSpineCell_role hok hsc
              rw [hrl] at hre; cases hre
              exact absurd rfl hcat_val.2.2
          refine ⟨by simp [Region.mem, hv, hna, hns], fun r' hr' => ?_⟩
          cases hr'; exact hcat_val.2
      | _ => rw [hcv] at hfl; simp [fieldLocs, fieldsOf] at hfl
    exact ⟨hge, hallf_kind.1, hallf_kind.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l hlt0
    have hlt : l < h.length := Nat.lt_of_lt_of_le hlt0 hm₀
    have hu : h[l]? = some (h[l]'hlt) := List.getElem?_eq_getElem hlt
    obtain ⟨w, hw, hch⟩ := hholds.2 l _ hu
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; rw [hw, hch, ← hu]
    · have ⟨hge, _, _⟩ := hloc_info l hlt hk
      omega
  · refine ⟨hholds.1, fun l v hv => ?_⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨w, hw, hch⟩ := hholds.2 l v hv
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; exact ⟨w, hw, .inl hch⟩
    · have ⟨_, hallf, _⟩ := hloc_info l hlt hk
      exact ⟨w, hw, .inr ⟨(.allFields, .any), .head _, hallf, trivial⟩⟩
  · intro l u hlu ⟨r', hr', hkind⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hlu).1
    obtain ⟨w, hw, hch⟩ := hholds.2 l u hlu
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; rw [hw, hch]
    · have ⟨_, _, hnk⟩ := hloc_info l hlt hk
      have ⟨hns, hne⟩ := hnk r' hr'
      rcases hkind with h1 | h2
      · exact absurd h1 hns
      · exact absurd h2 hne

omit [DecidableEq ι] in
private theorem inertClause_meaning_any {G : NormalGraph ι} {c : PositiveNormalization.Clause (List ι)}
    {n₁ n₂ : Nat} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {v : Val}
    (hc : LocalConfinement.inertClause c = true) (hv : clauseSem G c n₁ W₁ v) :
    clauseSem G c n₂ W₂ v := by
  cases c <;> simp only [LocalConfinement.inertClause, reduceCtorEq] at hc
  all_goals
    refine ⟨hv.1, ?_⟩
    cases hb : G.builtins <;> simp [builtinInvariant, PositiveNormalization.Clause.carriesInvariant, hb]

private theorem inertTy_meaning_any {G : NormalGraph ι} {A : Ty ι}
    {n₁ n₂ : Nat} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {v : Val}
    (hi : LocalConfinement.inertTy G A = true) (hv : meaning G A n₁ W₁ v) :
    meaning G A n₂ W₂ v := by
  simp only [LocalConfinement.inertTy, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨hplain, hall⟩ := hi
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hplain n₁ W₁ v).mp hv
  exact (expand_sem G A hplain n₂ W₂ v).mpr ⟨c, hcm, inertClause_meaning_any (hall c hcm) hsem⟩

private theorem stepCheck_freshClosure_sound {G : NormalGraph ι}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι}
    {owned : List Nat} {freshCodes : List (CodeEntry ι)} {idx : Nat} {capSlots : List (Option Nat)}
    {n₀ : Nat} {W₀ : WorldT n₀}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {h' : Heap} {v : Val} {k : Nat}
    (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hfc_at : FreshClosuresAt G freshCodes tbl W₀ ε.heap.length l ρ)
    (hsW : freshCodes ≠ [] → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (hm : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression = some (idx, capSlots))
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let pre := tbl.at l
    let sh := pre.shift
    let keptFF := (pre.freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
    PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    } := by
  dsimp only
  cases hex : node.expression with
  | invoke fn recv args =>
    cases fn with
    | var fi =>
      rw [hex] at hm hsteps hsafe
      simp only [matchFreshClosureCall] at hm
      split at hm
      · cases hm
      rename_i hne_fi
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne_fi
      obtain ⟨rfl, hfi_lt⟩ := hne_fi
      obtain ⟨⟨j, idx', cs'⟩, hfc_mem, hfind⟩ := List.exists_of_findSome?_eq_some hm
      split at hfind
      · rename_i hjeq
        have hj : j = fi := beq_iff_eq.mp hjeq; subst j
        cases hce_get : freshCodes[idx']? with
        | none => rw [hce_get] at hfind; cases hfind
        | some ce =>
          rw [hce_get] at hfind
          dsimp only at hfind
          split at hfind
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hfind
            obtain ⟨hidx_eq, hcs_eq⟩ := hfind
            subst idx'; subst cs'
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
              List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, harity⟩, hpre⟩, hcs_len⟩, hcs_ty⟩, hargs_eq⟩, hrecv_pv⟩, hargs_pv⟩, hrecv_ty⟩, hargs_ty⟩ := hcond
            have hfc_ne : freshCodes ≠ [] := fun h => by rw [h] at hce_get; cases hce_get
            obtain ⟨hs_le, hW0_ext⟩ := hsW hfc_ne
            obtain ⟨fs_fi, oid, comp, caps, hfi_eq, hcaps_len, hopt_len, hcaps_val_all, hcaps_bind, hcaps_mut_fresh⟩ :=
              hfc_at (fi, idx, capSlots) hfc_mem ce hce_get
            have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
              (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
            have hrecv_val : isVal (instantiate 0 ρ recv) = true := isPureValArg_isVal hval_lt hrecv_pv
            have hargs_vals : CallArguments.Values (instantiateArgs 0 ρ args) :=
              instantiateArgs_values hval_lt hargs_pv
            have hself_val : isVal (ρ fi) = true := hval_lt fi hfi_lt
            have hself_sc : Scoped 0 (ρ fi) :=
              (meaning_value (he.2 fi (c.context[fi]'hfi_lt) (List.getElem?_eq_getElem hfi_lt))).2
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps hsafe
            dsimp only at hfi_eq hcaps_len hopt_len hcaps_val_all hcaps_bind hcaps_mut_fresh
            cases hsteps with
            | refl => simp [isVal] at hval
            | next hst1 hrest_steps =>
              rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
              cases sn with
              | zero => omega
              | succ n₁ =>
                obtain ⟨_, hstep_safe⟩ := hsafe
                rcases hstep_safe with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, hst1', hok₁, hs₁⟩
                · simp [isVal] at hv0
                · exact absurd hst1 hth.no_step
                · obtain ⟨rfl, rfl⟩ := Step_det hst1 hst1'
                  rw [hfi_eq] at hst1
                  cases hst1 with
                  | callL hs' => exact absurd hs' (value_no_step (by rw [← hfi_eq]; exact hself_val))
                  | callRecv _ hs' => exact absurd hs' (value_no_step hrecv_val)
                  | callArg _ _ hmem_a _ hs' =>
                    exact absurd hs' (value_no_step (hargs_vals _ (List.mem_of_getElem? hmem_a)))
                  | callSpread _ _ hsp_eq _ =>
                    have hno_sp : ∀ {ls : List (Option Nat)} {pre post : List Tm},
                        instantiateArgs 0 ρ args = pre ++ (Tm.arr ls).spread :: post → False := fun h => by
                      have hv_sp := hargs_vals _ (h ▸ List.mem_append_right _ (.head _))
                      simp [isVal] at hv_sp
                    exact (hno_sp hsp_eq).elim
                  | callGraph =>
                  have hsound_ce := hfc_sound ce (List.mem_of_getElem? hce_get)
                  have he₁ : EnvOk G c.context ρ n₁ W₁ :=
                    he.transfer n₁ (Nat.le_succ n₁) W₁ hW₁
                  have hW0_1 : ∃ hle1 : n₁ ≤ n₀, WExt (trunc n₁ hle1 W₀) W₁ := by
                    have hle1 : n₁ ≤ n₀ := Nat.le_trans (Nat.le_succ n₁) hs_le
                    refine ⟨hle1, WExt_trans ?_ hW₁⟩
                    simpa [trunc_trunc] using WExt_trunc (Nat.le_succ n₁) hW0_ext
                  have hcaps_ty₁ : ∀ i (hi : i < caps.length), meaning G (ce.captures.getD i []) n₁ W₁ caps[i] := by
                    intro i hi
                    have hi_cs : i < capSlots.length := by omega
                    have hi_ce : i < ce.captures.length := by omega
                    have hbind_i := hcaps_bind i hi
                    cases hou : capSlots[i]? with
                    | none => rw [hou] at hbind_i; exact False.elim hbind_i
                    | some ou =>
                      rw [hou] at hbind_i
                      cases ou with
                      | none =>
                        obtain ⟨hle1, hW1⟩ := hW0_1
                        exact hbind_i n₁ hle1 W₁ hW1
                      | some u =>
                        have hmem_zip : (some u, ce.captures[i]) ∈ capSlots.zip ce.captures := by
                          have hlt_z : i < (capSlots.zip ce.captures).length := by simp only [List.length_zip]; omega
                          have h1 : (capSlots.zip ce.captures)[i]? = some (some u, ce.captures[i]) := by
                            rw [List.getElem?_eq_getElem hlt_z, List.getElem_zip]
                            have hcu : capSlots[i] = some u := by
                              have := List.getElem?_eq_getElem hi_cs
                              rw [hou] at this; exact Option.some.inj this.symm
                            rw [hcu]
                          exact List.mem_of_getElem? h1
                        have hpair_eq := List.all_eq_true.mp hcs_ty (some u, ce.captures[i]) hmem_zip
                        simp only [beq_iff_eq] at hpair_eq
                        have hme := he₁.2 u ce.captures[i] hpair_eq
                        have hgetD : ce.captures.getD i [] = ce.captures[i] := by
                          simp [List.getD, List.getElem?_eq_getElem hi_ce]
                        rw [hgetD, hbind_i]
                        exact hme
                  have hsp_run := hsound_ce.2.2.2 n₁ W₁ sh (instantiate 0 ρ recv) (instantiateArgs 0 ρ args) caps (ρ fi) comp
                    hadm₁ hok₁ hrecv_val hargs_vals hcaps_val_all hself_val hself_sc
                    (by rw [hfi_eq]; exact hs₁.refs) (argMatchesTy_sound he₁ hrecv_ty) (argsShort_of_zip he₁ hargs_eq hargs_ty)
                    hcaps_len hcaps_ty₁
                  rw [hfi_eq] at hsp_run
                  have hcap_holds := GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExcV.post hsp_run)
                    _ h' v (Nat.lt_of_succ_lt_succ hkn) hrest_steps hval
                  have hcaps_refs : ∀ c' ∈ caps, RefsOk W₁ c' := by
                    intro c' hc'
                    have href_fi : RefsOk W₁ (ρ fi) := RefsOk_mono hW₁ (RefsOk_trunc (Nat.le_succ n₁) (hρ fi))
                    rw [hfi_eq] at href_fi
                    intro r hr
                    exact href_fi r (by
                      simp only [refs, List.mem_append]
                      refine .inr (.inr ?_)
                      have haux : ∀ (xs : List Tm), c' ∈ xs → r ∈ refs c' → r ∈ refsArgs xs := by
                        intro xs; induction xs with
                        | nil => intro hm; cases hm
                        | cons x xs' ih =>
                          intro hm hr'
                          rcases List.mem_cons.mp hm with rfl | hm'
                          · exact List.mem_append_left _ hr'
                          · exact List.mem_append_right _ (ih hm' hr')
                      exact haux caps hc' hr)
                  have hmut_lt : ∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
                      ci < caps.length := fun ci hci => hcaps_len ▸ mutatedCapIndices_lt hci
                  obtain ⟨hold_eq, hpost_af, hkeep_nf⟩ := captureFieldsSpec_keeps (ρ := ρ) hok₁ hsat.len hmut_lt hcaps_refs
                    hcaps_mut_fresh hcap_holds
                  have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hpost_af.1
                  have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
                    refine ⟨hlen', fun m v0 hv0 => ?_⟩
                    have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hv0).1
                    obtain ⟨u0, hu0, hch⟩ := hsat.holds.2 m v0 hv0
                    exact ⟨u0, by rw [hold_eq m hmlt, hu0], hch⟩
                  have hse_af : stepSpinesExtend [(.allFields, .any)] = true := rfl
                  have hsw_af : stepSpinesWithin [(.allFields, .any)] [] = true := rfl
                  have hρ₁ : RootsOk W₁ ρ := fun j => RefsOk_mono hW₁ (RefsOk_trunc (Nat.le_succ n₁) (hρ j))
                  refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                    shift_freshArr_of_post hse_af hsat.len hok₁ hρ₁ hpost_af hsat.freshArr,
                    shift_freshArrNull_of_post hse_af hsat.len hok₁ hρ₁ hpost_af hsat.freshArrNull,
                    shift_freshObj_ok hsat.freshObj,
                    shift_freshObjExact_ok hsat.freshObjExact,
                    (fun _ h => by cases h),
                    (fun j hj => by
                      obtain ⟨j₀, hm_fa, rfl⟩ := List.mem_map.mp hj
                      exact freshObjArrAt_of_keep_nonfield hok₁ (hρ₁ j₀) hkeep_nf (hsat.freshObjArr j₀ hm_fa)),
                    shift_freshView_nil_of_ext hmU hWext sok hokU hρ hsat.freshView,
                    shift_freshViewCells_nil_of_within hsw_af hsat.len hok₁ hρ₁ hρ₁ hpost_af (fun _ h => by cases h) hsat.freshViewCells,
                    shift_orFresh_of_post hse_af hsat.len hok₁ hρ₁ hρ₁ hpost_af hsat.orFresh,
                    ?_, shift_modOwned_ok hsat.modOwned,
                    ?_, shift_modOwnedView_of_ext hsat.len hmU hWext sok hokU hρ hsat.modOwnedView,
                    shift_modNested_ok hsat.modNested, (fun _ h => by cases h),
                    shift_modClosure_ok hsat.modClosure, shift_modGetFn_ok hsat.modGetFn,
                    ?_, ?_, shift_linkOrInert_ok hsat.linkOrInert,
                    (fun p hp => by
                      obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
                      obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
                      exact hff_kept (j₀, f₀) hm hk)⟩
                  · intro p hp
                    obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                    obtain ⟨hm_ofc, hown⟩ := List.mem_filter.mp hfm
                    obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm_ofc
                    have hget' : h'[loc]? = some u :=
                      howned j₀ (List.contains_iff_mem.mp hown) loc u hlk hget
                    have hru : RefsOk W₁ u := by
                      cases hrj : ρ j₀ with
                      | objAt fs cd oid =>
                        rw [hrj] at hlk
                        have hsr : SlotRole cellKey (roleAt W₁ loc) := (hρ₁ j₀) (.slot cellKey loc)
                          (by rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                        cases hrl : roleAt W₁ loc with
                        | none => rw [hrl] at hsr; cases hsr
                        | some role =>
                          obtain ⟨w, hw, -, hrw⟩ := hok₁.2 loc role hrl
                          rw [hget] at hw; cases hw; exact hrw
                      | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk
                    exact ⟨hfo, loc, u, hlk, hget', orFreshPath_of_stepSpinesExtend hse_af hsat.len hok₁ hρ₁ hru hpost_af hof⟩
                  · intro j hj
                    obtain ⟨j₀, hm_ma, rfl⟩ := List.mem_map.mp hj
                    have hma0 := hsat.modOwnedArr j₀ hm_ma
                    exact confinedOrFreshArr_of_stepSpinesExtend hse_af hsat.len hok₁ hρ₁ (hρ₁ j₀) hpost_af hma0
                  · intro hpp loc hlt role hrl hk
                    rw [hold_eq loc hlt, hsat.purePrefix hpp loc hlt role hrl hk]
                  · intro hsep loc hlt hisp
                    exact isSpineCell_of_stepSpinesExtend hse_af hok₁ hρ₁ hpost_af (hsat.spinesExtendPrefix hsep loc hlt hisp)
          · cases hfind
      · cases hfind
    | _ => rw [hex] at hm; simp [matchFreshClosureCall] at hm
  | _ => rw [hex] at hm; simp [matchFreshClosureCall] at hm

private theorem steps_makeGraph_eq {k : Nat} {h h' : Heap} {ar st : Nat}
    {E : List Tm} {K : List (Continuation × Option Target)} {caps : List Tm}
    {kind : Invoke} {rest : Bool} {comp : ComponentTag}
    {ns : List PropKey} {inits : List Tm} {v : Val}
    (hv : isVal v = true)
    (hsteps : Steps k h (.makeAt (.graph ar E K st caps kind rest comp) ns inits) h' v) :
    ∃ fs oid, v = .objAt fs (.graph ar E K st caps kind rest comp) oid := by
  induction k generalizing h inits with
  | zero => cases hsteps; simp [isVal] at hv
  | succ k' ih =>
    cases hsteps with
    | next hs hrest =>
      cases hs with
      | makeArg _ _ _ => exact ih hrest
      | makeFields _ _ =>
        have heq := (steps_val_eq rfl hrest).2
        exact ⟨_, _, heq⟩

private theorem mapM_capSlots_eq {width : Nat} {ρ : Env} :
    ∀ {caps : List Tm} {cs : List Nat},
    caps.mapM (fun ct => match ct with
      | .var u => if u < width then some u else none
      | _ => none) = some cs →
    instantiateArgs 0 ρ caps = cs.map ρ ∧
    ∀ u ∈ cs, u < width
  | [], cs, h => by simp at h; subst h; exact ⟨rfl, fun _ h => by cases h⟩
  | ct :: rest, cs, h => by
    simp only [List.mapM_cons] at h
    cases ct with
    | var j =>
      by_cases hc : j < width
      · simp only [hc, ↓reduceIte, Bind.bind, Option.bind_some] at h
        cases hrest : rest.mapM (fun ct => match ct with
          | .var u => if u < width then some u else none
          | _ => none) with
        | none => rw [hrest] at h; cases h
        | some cs' =>
          rw [hrest] at h
          simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
          subst h
          obtain ⟨heq, hall⟩ := mapM_capSlots_eq (ρ := ρ) hrest
          refine ⟨by rw [instantiateArgs_eq_map, List.map_cons, ← instantiateArgs_eq_map, heq]; rfl, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hall x hx
      · simp only [hc, ↓reduceIte, Bind.bind, Option.bind_none] at h
        cases h
    | _ =>
      simp only [Bind.bind, Option.bind_none] at h
      cases h

omit [DecidableEq ι] in
private theorem freshClosures_shift_ok {G : NormalGraph ι} {fcs : List (CodeEntry ι)} {tbl : Table}
    {n₀ : Nat} {W₀ : WorldT n₀} {m₀ l : Nat} {ρ : Env} {v : Val}
    (hfc : FreshClosuresAt G fcs tbl W₀ m₀ l ρ) :
    ∀ p ∈ (tbl.at l).shift.freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
        caps.length = ce.captures.length ∧
        p.2.2.length = ce.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none)) := by
  intro p hp ce hce
  obtain ⟨⟨j₀, idx, cs⟩, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ := hfc (j₀, idx, cs) hm ce hce
  refine ⟨fs, oid, comp, caps, by simpa [push] using heq, hclen, by simpa using hopt_len, hvals, ?_, hfr⟩
  intro ci hci
  have hb := hbind ci hci
  simp only [List.getElem?_map]
  cases hci_cs : cs[ci]? with
  | none => rw [hci_cs] at hb; exact False.elim hb
  | some ou =>
    rw [hci_cs] at hb
    cases ou with
    | none => simpa using hb
    | some u => simpa [push] using hb

omit [DecidableEq ι] in
private theorem freshClosures_edge_ok {G : NormalGraph ι} {fcs : List (CodeEntry ι)} {spec : CallEffects.EffectSpec}
    {tbl : Table} {n₀ : Nat} {W₀ : WorldT n₀} {post : SpecNode} {isInert : Nat → Bool} {pushed : Bool} {m : Mapping} {t m₀ : Nat} {ρ : Env} {v : Val}
    (he : edgeOk spec post isInert pushed m (tbl.at t) = true)
    (hpost : ∀ p ∈ post.freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
        caps.length = ce.captures.length ∧
        p.2.2.length = ce.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))) :
    FreshClosuresAt G fcs tbl W₀ m₀ t (mapEnv m (if pushed then push v ρ else ρ)) := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hfcE := he.1.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro p hp ce hce
  have hm := hfcE p hp
  obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ := hpost _ hm ce hce
  refine ⟨fs, oid, comp, caps, by simpa [mapEnv, hpush] using heq, hclen, by simpa using hopt_len, hvals, ?_, hfr⟩
  intro ci hci
  have hb := hbind ci hci
  simp only [List.getElem?_map] at hb
  cases hci_cs : p.2.2[ci]? with
  | none => rw [hci_cs] at hb; exact False.elim hb
  | some ou =>
    rw [hci_cs] at hb
    cases ou with
    | none => simpa using hb
    | some u => simpa [mapEnv, hpush] using hb

private theorem stepCheck_freshClosures_ok {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat} {freshCodes : List (CodeEntry ι)} {inTys : List (Ty ι)} {usePlainFresh : Bool}
    {extraInert : Nat → Bool}
    {post : SpecNode}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys usePlainFresh extraInert = some post)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hfc_at : FreshClosuresAt G freshCodes tbl W₀ ε.heap.length l ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    ∀ p ∈ post.freshClosures, ∀ ce', freshCodes[p.2.1]? = some ce' →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce'.arity ce'.exprs ce'.conts ce'.start caps .call false comp) oid ∧
        caps.length = ce'.captures.length ∧
        p.2.2.length = ce'.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce'.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce'.arity ce'.exprs ce'.conts ce'.start ce'.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt ε.heap.length caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none)) := by
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
  have hfc_sh := freshClosures_shift_ok (v := v) hfc_at
  unfold stepCheck at hsc
  dsimp only at hsc
  by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
  · rw [ite_eq_left h1] at hsc; cases hsc
    simp only [Bool.and_eq_true] at h1
    intro p hp ce' hce'
    rcases List.mem_append.mp hp with hp | hp
    · cases hex : node.expression with
      | var j =>
        rw [hex] at hp hsteps h1
        obtain ⟨⟨j', idx, cs⟩, hfm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hm_fc, hjeq⟩ := List.mem_filter.mp hfm
        have hj : j' = j := beq_iff_eq.mp hjeq; subst j'
        have hjlt : j < c.context.length := by simpa [ProgramCertificates.checkScope] using h1.2
        simp only [instantiate] at hsteps
        have hveq : v = ρ j := (steps_val_eq (hval_lt j hjlt) hsteps).2
        obtain ⟨fs, oid, comp, caps, heq', hclen', hopt_len', hvals', hbind', hfr'⟩ := hfc_at (j, idx, cs) hm_fc ce' hce'
        refine ⟨fs, oid, comp, caps, by simpa [push, hveq] using heq', hclen', by simpa using hopt_len', hvals', ?_, hfr'⟩
        intro ci hci
        have hb := hbind' ci hci
        simp only [List.getElem?_map]
        cases hci_cs : cs[ci]? with
        | none => rw [hci_cs] at hb; exact False.elim hb
        | some ou =>
          rw [hci_cs] at hb
          cases ou with
          | none => simpa using hb
          | some u => simpa [push] using hb
      | makeAt cd ks es =>
        rw [hex] at hp hsteps
        cases cd with
        | graph ar E K st caps kind rest comp =>
          cases kind with
          | call =>
            cases rest with
            | false =>
              cases hmc : matchFreshCode G inTys c.context (tbl.at l) (isInertSlot G c.context stepK extraInert) freshCodes (.makeAt (.graph ar E K st caps .call false comp) ks es) with
              | none => rw [hmc] at hp; cases hp
              | some pair =>
                obtain ⟨idx, cs0⟩ := pair
                rw [hmc] at hp; simp only [List.mem_singleton] at hp; subst hp
                dsimp only [matchFreshCode] at hmc
                split at hmc
                · cases hmc
                · rename_i cs' hmapM
                  obtain ⟨⟨ce0, idx'⟩, hmem_zip, hfind⟩ := List.exists_of_findSome?_eq_some hmc
                  dsimp only at hfind
                  split at hfind
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hfind
                    obtain ⟨hidx_eq, hcs_eq⟩ := hfind
                    subst idx'; subst cs0
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, List.all_eq_true] at hcond
                    obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcs_len⟩, hmut_ok⟩ := hcond
                    have hce_get : freshCodes[idx]? = some ce0 := by
                      have haux : ∀ (xs : List (CodeEntry ι)) (k : Nat),
                          (ce0, idx) ∈ xs.zipIdx k → k ≤ idx ∧ xs[idx - k]? = some ce0 := by
                        intro xs; induction xs with
                        | nil => intro k hm; cases hm
                        | cons x xs' ih =>
                          intro k hm
                          rcases List.mem_cons.mp hm with heq | hm'
                          · injection heq with hx hk; subst hx; subst hk
                            simp
                          · obtain ⟨hle, hget⟩ := ih (k + 1) hm'
                            refine ⟨by omega, ?_⟩
                            cases hd : idx - k with
                            | zero => omega
                            | succ d =>
                              have hd' : idx - (k + 1) = d := by omega
                              simpa [hd'] using hget
                      simpa using (haux freshCodes 0 hmem_zip).2
                    rw [hce_get] at hce'; cases hce'
                    have hfc_ne : freshCodes ≠ [] := fun h => by rw [h] at hce_get; cases hce_get
                    have he0 := he₀ hfc_ne
                    obtain ⟨hinst_eq, hcs_all⟩ := mapM_capSlots_eq (ρ := ρ) hmapM
                    simp only [instantiate] at hsteps
                    rw [hinst_eq] at hsteps
                    obtain ⟨fs, oid, hv_eq⟩ := steps_makeGraph_eq hval hsteps
                    refine ⟨fs, oid, comp, cs'.map ρ, ?_, by simpa using hcs_len,
                      by simp [List.length_zip, hcs_len], ?_, ?_, ?_⟩
                    · exact hv_eq
                    · intro c' hc'
                      obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hc'
                      exact hval_lt u₀ (hcs_all u₀ hu₀)
                    · intro ci hci
                      have hci_cs : ci < cs'.length := by simpa using hci
                      have hci_ce : ci < ce'.captures.length := by omega
                      have hgetD : ce'.captures.getD ci [] = ce'.captures[ci] := by
                        simp [List.getD, List.getElem?_eq_getElem hci_ce]
                      have hzip : (cs'.zip ce'.captures)[ci]? = some (cs'[ci], ce'.captures[ci]) := by
                        rw [List.getElem?_eq_getElem (by simp only [List.length_zip]; omega), List.getElem_zip]
                      simp only [List.getElem?_map, hzip, Option.map_some]
                      by_cases hdrop :
                          (((tbl.at l).links.any fun x => x.1 == cs'[ci] && x.2.2.isEmpty && inTys[x.2.1]? == some ce'.captures[ci]) ||
                           (LocalConfinement.inertTy G ce'.captures[ci] && c.context[cs'[ci]]? == some ce'.captures[ci])) = true
                      · simp only [hdrop, ↓reduceIte, Option.map_none]
                        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at hdrop
                        intro m hm V hV
                        rw [hgetD]
                        rcases hdrop with ⟨⟨j', x, q⟩, hlm, ⟨rfl, rfl⟩, hin_eq⟩ | ⟨hinert, hctx_eq⟩
                        · have hlink := hsat.links (cs'[ci], x, []) hlm
                          simp only [HeapKnowledge.readPath, Option.some.injEq] at hlink
                          have hme0 : meaning G ce'.captures[ci] n₀ W₀ (ε.env x) := he0.2 x ce'.captures[ci] hin_eq
                          have htr := (meaning_adm G ce'.captures[ci]).mono m _ V hV _
                            ((meaning_adm G ce'.captures[ci]).down_le n₀ m hm W₀ _ hme0)
                          simpa [hlink] using htr
                        · have hme_s : meaning G ce'.captures[ci] s.n s.W (ρ cs'[ci]) := he.2 cs'[ci] ce'.captures[ci] hctx_eq
                          simpa using inertTy_meaning_any hinert hme_s
                      · simp only [ite_eq_right hdrop, Option.map_some, List.getElem_map, push]
                    · intro ci hci hci_lt
                      have hci_cs : ci < cs'.length := by simpa using hci_lt
                      have hu₀ : cs'[ci]? = some cs'[ci] := List.getElem?_eq_getElem hci_cs
                      have hm_ci := hmut_ok ci hci
                      rw [hu₀] at hm_ci
                      simp only [Bool.or_eq_true, List.contains_iff_mem] at hm_ci
                      rcases hm_ci with hfo | hin
                      · simpa [FreshObjOrInert] using hsat.freshObj cs'[ci] hfo
                      · exact .inr (by simpa using hρm_inert cs'[ci] hin)
                  · cases hfind
            | true => simp [matchFreshCode] at hp
          | _ => simp [matchFreshCode] at hp
        | _ => simp [matchFreshCode] at hp
      | _ => rw [hex] at hp; simp [matchFreshCode] at hp
    · exact hfc_sh p hp ce' hce'
  · rw [ite_eq_right h1] at hsc
    by_cases h1b : isPureThrow c.context.length node.expression = true
    · rw [ite_eq_left h1b] at hsc; cases hsc; exact hfc_sh
    · rw [ite_eq_right h1b] at hsc
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · rw [ite_eq_left h2] at hsc; cases hsc; exact hfc_sh
      · rw [ite_eq_right h2] at hsc
        cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
        | some _ => rw [h3] at hsc; dsimp only at hsc; split at hsc <;> (try cases hsc); exact hfc_sh
        | none =>
          rw [h3] at hsc; dsimp only at hsc
          cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
          | some _ =>
            rw [h4] at hsc; dsimp only at hsc
            cases hsw : ExpressionEffects.scalarWrite G c.context node.expression <;>
              (simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hsc; split at hsc <;> (try cases hsc); exact hfc_sh)
          | none =>
            rw [h4] at hsc; dsimp only at hsc
            cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
            | some _ => rw [h5] at hsc; dsimp only at hsc; split at hsc <;> (try cases hsc); exact hfc_sh
            | none =>
              rw [h5] at hsc; dsimp only at hsc
              by_cases h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true
              · rw [ite_eq_left h5b] at hsc; cases hsc; exact hfc_sh
              · rw [ite_eq_right h5b] at hsc
                cases h5c : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression with
                | some _ =>
                  simp only [h5c, Option.isSome_some, ↓reduceIte] at hsc
                  cases hsc; exact hfc_sh
                | none =>
                  simp only [h5c, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsc
                  cases hd : deriv with
                  | none => rw [hd] at hsc; cases hsc
                  | some d =>
                    rw [hd] at hsc; dsimp only at hsc
                    split at hsc
                    · rename_i hdc_ops
                      cases heff : ExpressionEffects.selectedEffect d with
                      | none => rw [heff] at hsc; cases hsc
                      | some eff =>
                        rw [heff] at hsc; dsimp only at hsc
                        split at hsc
                        · cases hsc
                          by_cases hrr : eff.schema.normal.returnsReceiver = true
                          · simp only [hrr, ↓reduceIte]
                            cases hrc : callPosSlot node.expression 0 with
                            | none => exact hfc_sh
                            | some r =>
                              simp only [Bool.and_eq_true] at hdc_ops
                              have hsp_call := call_deriv_safePost hdc_ops.1.1 hdc_ops.1.2 heff hcodes hsums he hkS href
                              have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn hsteps hval
                              have hvr : v = ρ r := by
                                have h1' := CallEffects.Effect.callPost_returnsReceiver hrr hcp
                                have h2' := callPosSlot_sound (ρ := ρ) hrc
                                simp only [CallEffects.callEnv, ↓reduceIte] at h2'
                                exact h1'.trans h2'
                              intro p hp ce' hce'
                              rcases List.mem_append.mp hp with hp | hp
                              · obtain ⟨⟨j', idx, cs⟩, hfm, rfl⟩ := List.mem_map.mp hp
                                obtain ⟨hm_sh, hjeq⟩ := List.mem_filter.mp hfm
                                have hj : j' = r + 1 := beq_iff_eq.mp hjeq; subst j'
                                simpa [push, hvr] using hfc_sh (r + 1, idx, cs) hm_sh ce' hce'
                              · exact hfc_sh p hp ce' hce'
                          · simp only [hrr, Bool.false_eq_true, ↓reduceIte]; exact hfc_sh
                        · cases hsc
                    · cases hsc

omit [DecidableEq ι] in
private theorem stepCheck_modClosure_sound {G : NormalGraph ι} {spec : CallEffects.EffectSpec}
    {needExc : Bool} {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    (hok₀ : HeapOk n₀ W₀ ε.heap)
    (hρ : RootsOk s.W ρ)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hlen' : ε.heap.length ≤ h'.length)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let sh := (tbl.at l).shift
    let keptFF := ((tbl.at l).freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
    PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshArrFields := sh.freshArrFields
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := []
      orFresh := []
      orFreshCell := []
      modOwned := 0 :: sh.modOwned
      modOwnedArr := []
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    } := by
  cases hex : node.expression with
  | invoke fn recv args =>
    cases fn with
    | var fi =>
      rw [hex] at h5b hsteps
      simp only [isModClosureCall, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.contains_iff_mem] at h5b
      obtain ⟨⟨⟨⟨⟨_, _⟩, hmc_fi⟩, _⟩, _⟩, hmod_any⟩ := h5b
      obtain ⟨-, hclos_call⟩ := hsat.modClosure fi hmc_fi
      simp only [instantiate] at hsteps
      obtain ⟨hv_cf, hkeep_pub⟩ := hclos_call k s.h h' (instantiate 0 ρ recv) (instantiateArgs 0 ρ args) v hsat.len hsteps hval
      have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
        refine ⟨hlen', fun m v0 hv0 => ?_⟩
        have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hv0).1
        obtain ⟨u0, hu0, hch1⟩ := hsat.holds.2 m v0 hv0
        by_cases hconf : isConfined W₀ m = true
        · simp only [specAllowsModState, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmod_any
          obtain ⟨⟨R, c0⟩, hmemE, rfl, hle⟩ := hmod_any
          have hbnd := effectSpec_bnd_ge_of_modState (wp := WorldPreds.ofWorld W₀) (entry := ε.env) (initial := ε.heap) hmemE hle hconf
          have hm_lt' : m < h'.length := Nat.lt_of_lt_of_le hmlt hlen'
          have hne_none : h'[m]? = some (h'[m]'hm_lt') := List.getElem?_eq_getElem hm_lt'
          have hch_any : Change.Holds .any ε.heap.length v0 (h'[m]'hm_lt') := trivial
          exact ⟨h'[m]'hm_lt', hne_none, hch_any.mono hbnd⟩
        · have hnc : isConfined W₀ m = false := Bool.eq_false_iff.mpr hconf
          have heq := hkeep_pub m (Nat.lt_of_lt_of_le hmlt hsat.len) hnc
          exact ⟨u0, by rw [heq, hu0], hch1⟩
      have hkeep_fresh : ∀ loc, ε.heap.length ≤ loc → loc < s.h.length → h'[loc]? = s.h[loc]? := by
        intro loc hge hlt_s
        have hnc : isConfined W₀ loc = false := by
          have hlenW : ε.heap.length = (entries W₀).length := by simpa using hok₀.1.1
          have hnone : roleAt W₀ loc = none := by
            simp only [roleAt, List.getElem?_eq_none_iff]
            simp [roles]; omega
          simp [isConfined, hnone]
        exact hkeep_pub loc hlt_s hnc
      have hfr_keep : ∀ u, FreshRegionAt ε.heap.length s.h u → FreshRegionAt ε.heap.length h' u := by
        intro u ⟨⟨sp, ls, hsp, hge, hls, hcs⟩, hcl⟩
        have hlt_s : sp < s.h.length := (List.getElem?_eq_some_iff.mp hls).1
        exact ⟨⟨sp, ls, hsp, hge, by rw [hkeep_fresh sp hge hlt_s]; exact hls, hcs⟩, hcl⟩
      refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
        (fun j hj => by
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact hfr_keep _ (hsat.freshArr j₀ hm)),
        (fun j hj => by
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact (hsat.freshArrNull j₀ hm).imp (hfr_keep _) id),
        shift_freshObj_ok hsat.freshObj,
        shift_freshObjExact_ok hsat.freshObjExact,
        (fun j hj => by
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          have hfaf0 := hsat.freshArrFields j₀ hm
          refine freshArrFieldsAt_of_field_kept (fun k0 loc hlk => ?_) hfr_keep hfaf0
          have hge : ε.heap.length ≤ loc := hfaf0.1.2 loc (by
            simp only [ownOf, List.mem_map]
            exact ⟨(k0, loc), mem_of_lookup_some hlk, rfl⟩)
          have hlt_s : loc < s.h.length := by
            have hρ' := hρ j₀
            simp only [push] at hlk
            cases hrx : ρ j₀ with
            | objAt fs cd oid =>
              rw [hrx] at hlk hρ'; simp only [fieldsOf] at hlk
              have hsr : SlotRole k0 (roleAt s.W loc) :=
                hρ' _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              cases hrl : roleAt s.W loc with
              | none => rw [hrl] at hsr; cases hsr
              | some role =>
                have := roleAt_lt hrl
                have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
                omega
            | _ => rw [hrx] at hlk; simp [fieldsOf] at hlk
          exact hkeep_fresh loc hge hlt_s),
        (fun j hj => by
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact freshObjArrAt_of_keep_ge s.ok (hρ j₀) hkeep_fresh (hsat.freshObjArr j₀ hm)),
        shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView,
        (fun _ h => by cases h),
        (fun _ h => by cases h),
        (fun _ h => by cases h),
        ?_, (fun _ h => by cases h),
        shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
        shift_modNested_ok hsat.modNested,
        (fun _ h => by cases h),
        shift_modClosure_ok hsat.modClosure,
        shift_modGetFn_ok hsat.modGetFn,
        (fun h => by cases h), (fun h => by cases h),
        shift_linkOrInert_ok hsat.linkOrInert,
        (fun p hp => by
          obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
          exact hff_kept (j₀, f₀) hm hk)⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hv_cf
        · exact shift_modOwned_ok hsat.modOwned j hj
    | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b
  | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b

private theorem stepCheck_pure_makeAt_freshArrFields {spec : CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {tbl : Table} {ε : HeapKnowledge.EntryState} {l width k : Nat}
    {isInert : Nat → Bool}
    {ρ : Env} {h h' : Heap} {ks : List PropKey} {es : List Tm} {v : Val}
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ h)
    (hin : ∀ j, isInert j = true → fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hall : es.all (fun e => isInertLit e || match e with
      | .var u => u < width && ((tbl.at l).freshArr.contains u || (tbl.at l).freshArrNull.contains u || isInert u)
      | _ => false) = true)
    (hsteps : Steps k h (.makeAt .absent ks (instantiateArgs 0 ρ es)) h' v)
    (hval : isVal v = true) :
    FreshArrFieldsAt ε.heap.length h' v := by
  have hall' := List.all_eq_true.mp hall
  have hvals_a : ∀ a ∈ instantiateArgs 0 ρ es, isVal a = true := by
    intro a ha
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp (by simpa [instantiateArgs_eq_map] using ha)
    have he_ok := hall' e hem
    cases e with
    | var u =>
      simp only [isInertLit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at he_ok
      simpa [instantiate] using hval_lt u he_ok.1
    | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ => rfl
    | _ => simp [isInertLit] at he_ok
  have hfa_a : ∀ a ∈ instantiateArgs 0 ρ es,
      FreshRegionAt ε.heap.length h a ∨ (fieldsOf a = [] ∧ HeapKnowledge.descriptorSpine a = none) := by
    intro a ha
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp (by simpa [instantiateArgs_eq_map] using ha)
    have he_ok := hall' e hem
    cases e with
    | var u =>
      simp only [isInertLit, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, List.contains_iff_mem] at he_ok
      simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      rcases he_ok.2 with (hfa_u | hfan_u) | hin_u
      · exact .inl (hsat.freshArr u hfa_u)
      · exact hsat.freshArrNull u hfan_u
      · exact .inr (hin u hin_u)
    | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ => exact .inr ⟨rfl, rfl⟩
    | _ => simp [isInertLit] at he_ok
  exact steps_makeAt_freshArrFields hsat.len hvals_a hfa_a hsteps hval

private theorem stepCheck_elemWrite_sound {G : NormalGraph ι} {spec : CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {tbl : Table} {l i : Nat} {δ : Change}
    {node : Node} {c : PointClaim ι}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState} {ρ ρm : Env}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {T : Fam}
    (hwf : spec.wf = true)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hinst_eq : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hrm_i : ρm i = ρ i)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (h5 : ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ))
    (hfit : stepFrameFitsSpecMod spec (mkRebaseEv spec pub inWidth (tbl.at l) some) some (tbl.at l) (ExpressionEffects.elemWriteFrame i δ) = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let pre := tbl.at l
    let sh := pre.shift
    let frame := ExpressionEffects.elemWriteFrame i δ
    let extOk := stepSpinesExtend frame
    let withinOk := stepSpinesWithin frame
    let keepsF := stepKeepsFields frame
    let keptFF := (pre.freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
    PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if withinOk then sh.freshArr else []
      freshArrNull := if withinOk then sh.freshArrNull else []
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshArrFields := if withinOk then sh.freshArrFields else []
      freshObjArr := []
      freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
      freshViewCells := if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
      orFresh := if withinOk then sh.orFresh else []
      orFreshCell := if extOk then sh.orFreshCell else []
      modOwned := sh.modOwned
      modOwnedArr := if withinOk then sh.modOwnedArr else []
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := if withinOk then sh.modLazy else []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      spinesExtendPrefix := pre.spinesExtendPrefix && extOk
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    } := by
  have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_eq.symm ▸ hsafe)
  have hpost_m : Post (ExpressionEffects.elemWriteFrame i δ) ρm s.h h' :=
    (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval).1
  have hpost : Post (ExpressionEffects.elemWriteFrame i δ) ρ s.h h' := by
    refine ⟨hpost_m.1, fun loc u hu => ?_⟩
    obtain ⟨w, hw, hch⟩ := hpost_m.2 loc u hu
    refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ'⟩, hm, hrm, hcw⟩ => ⟨(R, δ'), hm, ?_, hcw⟩⟩
    simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Region.mem, hrm_i] using hrm
    · simpa [Region.mem, hrm_i] using hrm
  have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
  have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
    (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
    (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
    hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
  have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i δ) = true := by
    cases δ <;> rfl
  refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, shift_freshObj_ok hsat.freshObj, shift_freshObjExact_ok hsat.freshObjExact, ?_, (fun _ h => by cases h), ?_, ?_, ?_, ?_,
    shift_modOwned_ok hsat.modOwned, ?_, shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
    shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
    shift_modGetFn_ok hsat.modGetFn, (fun h => by cases h),
    (fun hsep loc hlt hisp => by
      simp only [Bool.and_eq_true] at hsep
      exact isSpineCell_of_stepSpinesExtend hsep.2 s.ok hρ hpost (hsat.spinesExtendPrefix hsep.1 loc hlt hisp)),
    shift_linkOrInert_ok hsat.linkOrInert,
    (fun p hp => by
      obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
      exact hff_kept (j₀, f₀) hm hk)⟩
  · intro j hj
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hj
      exact shift_freshArr_of_post_within hsw_ok hsat.len s.ok hρ hpost (fun _ h => by cases h) hsat.freshArr j hj
    · simp only [hsw_ok] at hj; cases hj
  · intro j hj
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hj
      exact shift_freshArrNull_of_post_within hsw_ok hsat.len s.ok hρ hpost (fun _ h => by cases h) hsat.freshArrNull j hj
    · simp only [hsw_ok] at hj; cases hj
  · intro j hj
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hj
      obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
      have hnoF : (ExpressionEffects.elemWriteFrame i δ).all
          (fun (r, δ') => δ' == .keep || (!r.bound.field && !r.bound.cell)) = true := by
        cases δ <;> rfl
      exact freshArrFieldsAt_of_within_noFields hsw_ok hnoF hsat.len s.ok hρ (hρ j₀) hpost
        (hsat.freshArrFields j₀ hm)
    · simp only [hsw_ok] at hj; cases hj
  · intro p hp u hu
    by_cases hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hkf, ↓reduceIte] at hp
      exact shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView p hp u hu
    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
      exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
  · intro p hp u hu
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hp
      by_cases hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i δ) = true
      · simp only [hkf, ↓reduceIte] at hp
        exact shift_freshViewCells_of_within_keepsFields hsw_ok hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
      · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
        exact shift_freshViewCells_nil_of_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
    · simp only [hsw_ok] at hp; cases hp
  · intro p hp
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hp
      exact shift_orFresh_of_post_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.orFresh p hp
    · simp only [hsw_ok] at hp; cases hp
  · intro p hp
    by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hse, ↓reduceIte] at hp
      exact shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
    · simp only [hse] at hp; cases hp
  · intro j hj
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hj
      exact shift_modOwnedArr_of_post_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.modOwnedArr j hj
    · simp only [hsw_ok] at hj; cases hj
  · intro j hj
    by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
    · simp only [hsw_ok, ↓reduceIte] at hj
      exact shift_modLazy_of_post_within hsw_ok hkc hsat.len hmU hWext s.ok hokU hρ hρ hpost (fun _ h => by cases h) hsat.modLazy j hj
    · simp only [hsw_ok] at hj; cases hj

private theorem stepCheck_denseWrite_sound {G : NormalGraph ι} {spec : CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {tbl : Table} {l i : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState} {ρ ρm : Env}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {T : Fam}
    (hwf : spec.wf = true)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hinst_eq : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hrm_i : ρm i = ρ i)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i)
    (hfit : stepFrameFitsSpecMod spec (mkRebaseEv spec pub inWidth (tbl.at l) some) some (tbl.at l) (ExpressionEffects.elemWriteFrame i .keep) = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    PostHolds spec W₀ ε.env ρ v ε.heap h' { (tbl.at l).shift with
      freshObjArr := [], purePrefix := false,
      freshFields := ((tbl.at l).freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f) } := by
  have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_eq.symm ▸ hsafe)
  have hpost_m : Post (ExpressionEffects.elemWriteFrame i .keep) ρm s.h h' :=
    GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval
  have hpost : Post (ExpressionEffects.elemWriteFrame i .keep) ρ s.h h' := by
    refine ⟨hpost_m.1, fun loc u hu => ?_⟩
    obtain ⟨w, hw, hch⟩ := hpost_m.2 loc u hu
    refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ⟩, hm, hrm, hcw⟩ => ⟨(R, δ), hm, ?_, hcw⟩⟩
    simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Region.mem, hrm_i] using hrm
    · simpa [Region.mem, hrm_i] using hrm
  have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
  have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
    (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
    (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
    hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
  have hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
  have hsw : stepSpinesWithin (ExpressionEffects.elemWriteFrame i .keep) [] = true := rfl
  have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
  have hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
  exact ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
    shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr,
    shift_freshArrNull_of_post hse hsat.len s.ok hρ hpost hsat.freshArrNull,
    shift_freshObj_ok hsat.freshObj,
    shift_freshObjExact_ok hsat.freshObjExact,
    (fun j hj => by
      obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
      exact freshArrFieldsAt_of_field_kept
        (fun _ _ hlk => field_kept_of_stepKeepsFields hkf s.ok hρ (hρ j₀) hpost hlk)
        (fun _ hfr => freshRegionAt_of_stepSpinesExtend hse hsat.len s.ok hρ hpost hfr)
        (hsat.freshArrFields j₀ hm)),
    (fun _ h => by cases h),
    shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView,
    shift_freshViewCells_of_within_keepsFields hsw hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells,
    shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh,
    shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell,
    shift_modOwned_ok hsat.modOwned,
    shift_modOwnedArr_of_post hse hsat.len s.ok hρ hρ hpost hsat.modOwnedArr,
    shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
    shift_modNested_ok hsat.modNested,
    shift_modLazy_of_post hse hkc hsat.len hmU hWext s.ok hokU hρ hρ hpost hsat.modLazy,
    shift_modClosure_ok hsat.modClosure,
    shift_modGetFn_ok hsat.modGetFn,
    (fun h => by cases h),
    (fun hsep loc hlt hisp => isSpineCell_of_stepSpinesExtend hse s.ok hρ hpost (hsat.spinesExtendPrefix hsep loc hlt hisp)),
    shift_linkOrInert_ok hsat.linkOrInert,
    (fun p hp => by
      obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
      exact hff_kept (j₀, f₀) hm hk)⟩

private theorem stepCheck_fieldWrite_sound {G : NormalGraph ι} {spec : CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat} {tbl : Table} {l i : Nat} {f : PropKey}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge} {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState} {ρ ρm : Env}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {T : Fam}
    (hwf : spec.wf = true)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ j < c.context.length, isVal (ρ j) = true)
    (hinst_eq : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hrm_i : ρm i = ρ i)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (h4 : ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f))
    (hfit : stepFrameFitsSpecMod spec (mkRebaseEv spec pub inWidth (tbl.at l) some) some (tbl.at l)
      (if ExpressionEffects.scalarWrite G c.context node.expression then [(.field i f, .scalar)] else ExpressionEffects.fieldWriteFrame i f) = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let frame : Footprints.Footprint :=
      if ExpressionEffects.scalarWrite G c.context node.expression then [(.field i f, .scalar)]
      else ExpressionEffects.fieldWriteFrame i f
    let sh := (tbl.at l).shift
    let extOk := stepSpinesExtend frame
    let keepsC := extOk && stepKeepsCellKey frame
    let keepsF := stepKeepsFields frame
    let keepsFAF := extOk && (keepsF || match node.expression with
      | .writeAt _ (.var _) (.var u) => u < c.context.length && ((tbl.at l).freshArr.contains u || (tbl.at l).freshArrNull.contains u || isInertSlot G c.context stepK extraInert u)
      | .writeAt _ (.var _) rhs => isInertLit rhs
      | _ => false)
    let keepsLazy := keepsC || (extOk && match node.expression with
      | .writeAt k (.var _) (.var u) => k == cellKey && u < c.context.length && (tbl.at l).modOwnedArr.contains u && (tbl.at l).modOwnedView.contains u
      | _ => false)
    let keptFF := ((tbl.at l).freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f)
    PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if extOk then sh.freshArr else []
      freshArrNull := if extOk then sh.freshArrNull else []
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshArrFields := if keepsFAF then sh.freshArrFields else []
      freshObjArr := if extOk then sh.freshObjArr else []
      freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
      freshViewCells := if extOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if keepsC then sh.orFreshCell else []
      modOwned := sh.modOwned
      modOwnedArr := if extOk then sh.modOwnedArr else []
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := if keepsLazy then sh.modLazy else []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      freshClosures := sh.freshClosures
      spinesExtendPrefix := (tbl.at l).spinesExtendPrefix && extOk
      linkOrInert := sh.linkOrInert
      freshFields := keptFF
    } := by
  let frame : Footprints.Footprint :=
    if ExpressionEffects.scalarWrite G c.context node.expression then [(.field i f, .scalar)]
    else ExpressionEffects.fieldWriteFrame i f
  have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_eq.symm ▸ hsafe)
  have hfw_m := GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval
  have hpost_fw : Post (ExpressionEffects.fieldWriteFrame i f) ρ s.h h' := by
    refine ⟨hfw_m.1.1, fun loc u hu => ?_⟩
    obtain ⟨w, hw, hch⟩ := hfw_m.1.2 loc u hu
    refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ⟩, hm, hrm, hcw⟩ => ⟨(R, δ), hm, ?_, hcw⟩⟩
    simp only [ExpressionEffects.fieldWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simpa [Region.mem, hrm_i] using hrm
  have hpost : Post frame ρ s.h h' := by
    by_cases hsw : ExpressionEffects.scalarWrite G c.context node.expression = true
    · simp only [frame, hsw, ↓reduceIte]
      have hspe_s := ExpressionEffects.scalarWrite_sound h4 hsw he s.ok (hinst_eq.symm ▸ hsafe)
      have hp_s := GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe_s) k h' v hkn (hinst_eq.symm ▸ hsteps) hval
      refine ⟨hp_s.1, fun loc u hu => ?_⟩
      obtain ⟨w, hw, hch⟩ := hp_s.2 loc u hu
      refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ⟩, hm, hrm, hcw⟩ => ⟨(R, δ), hm, ?_, hcw⟩⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simpa [Region.mem, hrm_i] using hrm
    · simp only [frame, hsw, Bool.false_eq_true, ↓reduceIte]
      exact hpost_fw
  have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
  have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
    (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
    (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
    hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
  refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, shift_freshObj_ok hsat.freshObj, shift_freshObjExact_ok hsat.freshObjExact, ?_, ?_, ?_, ?_, ?_, ?_,
    shift_modOwned_ok hsat.modOwned, ?_, shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
    shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
    shift_modGetFn_ok hsat.modGetFn, (fun h => by cases h),
    (fun hsep loc hlt hisp => by
      simp only [Bool.and_eq_true] at hsep
      exact isSpineCell_of_stepSpinesExtend hsep.2 s.ok hρ hpost (hsat.spinesExtendPrefix hsep.1 loc hlt hisp)),
    shift_linkOrInert_ok hsat.linkOrInert,
    (fun p hp => by
      obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
      exact hff_kept (j₀, f₀) hm hk)⟩
  · intro j hj
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hj
      exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
    · simp only [frame] at hse; simp only [hse] at hj; cases hj
  · intro j hj
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hj
      exact shift_freshArrNull_of_post hse hsat.len s.ok hρ hpost hsat.freshArrNull j hj
    · simp only [frame] at hse; simp only [hse] at hj; cases hj
  · intro j hj
    simp only [List.mem_ite_nil_right] at hj
    obtain ⟨hkfaf, hj⟩ := hj
    obtain ⟨hse, hkf_or⟩ := Bool.and_eq_true_iff.mp hkfaf
    obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
    rcases Bool.or_eq_true_iff.mp hkf_or with hkf | hrhs
    · exact freshArrFieldsAt_of_field_kept
        (fun _ _ hlk => field_kept_of_stepKeepsFields hkf s.ok hρ (hρ j₀) hpost hlk)
        (fun _ hfr => freshRegionAt_of_stepSpinesExtend hse hsat.len s.ok hρ hpost hfr)
        (hsat.freshArrFields j₀ hm)
    · have hfaf0 := hsat.freshArrFields j₀ hm
      refine ⟨hfaf0.1, fun k0 loc u hlk hu' => ?_⟩
      simp only [push] at hlk
      have hlt_s : loc < s.h.length := by
        have hρ' := hρ j₀
        cases hrx : ρ j₀ with
        | objAt fs cd oid =>
          rw [hrx] at hlk hρ'; simp only [fieldsOf] at hlk
          have hsr : SlotRole k0 (roleAt s.W loc) :=
            hρ' _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          cases hrl : roleAt s.W loc with
          | none => rw [hrl] at hsr; cases hsr
          | some role =>
            have := roleAt_lt hrl
            have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
            omega
        | _ => rw [hrx] at hlk; simp [fieldsOf] at hlk
      have hu_s : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
      obtain ⟨w', hw', hch⟩ := hpost_fw.2 loc _ hu_s
      rw [hu'] at hw'; cases hw'
      rcases hch with rfl | ⟨e, he_m, hrm, _⟩
      · exact FreshArrOrInert.of_stepSpinesExtend hse hsat.len s.ok hρ hpost (hfaf0.2 k0 loc _ hlk hu_s)
      · simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he_m; subst he_m
        have hrm_m : (Footprints.Region.field i f).mem ρm s.h loc = true := by simpa [Footprints.Region.mem, hrm_i] using hrm
        have hwr := hfw_m.2.2 loc hrm_m
        rw [hwr] at hu'; cases hu'
        cases hex : node.expression with
        | writeAt kw obj0 val0 =>
          rw [hex] at hrhs hinst_eq
          have hinst_v : instantiate 0 ρm (ExpressionEffects.writtenValueOf (.writeAt kw obj0 val0)) = instantiate 0 ρ val0 := by
            simp only [instantiate, Tm.writeAt.injEq] at hinst_eq
            exact hinst_eq.2.2
          rw [hinst_v]
          cases obj0 with
          | var oi =>
            cases val0 with
            | var u' =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at hrhs
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
              rcases hrhs.2 with (h1 | h2) | h3
              · exact .inl (freshRegionAt_of_stepSpinesExtend hse hsat.len s.ok hρ hpost (hsat.freshArr u' h1))
              · exact (hsat.freshArrNull u' h2).of_stepSpinesExtend hse hsat.len s.ok hρ hpost
              · exact .inr (hρm_inert u' h3)
            | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ =>
              exact .inr ⟨rfl, rfl⟩
            | _ => simp [isInertLit] at hrhs
          | _ => simp at hrhs
        | _ => rw [hex] at hrhs; simp at hrhs
  · intro j hj
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hj
      obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
      by_cases hsw : ExpressionEffects.scalarWrite G c.context node.expression = true
      · simp only [frame, hsw, ↓reduceIte] at hpost
        obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hsat.freshObjArr j₀ hm
        have hls' : h'[sp]? = some (.arr ls) := by
          obtain ⟨w, hw, hch⟩ := hpost.2 sp (.arr ls) hls
          rcases hch with rfl | ⟨e, he_m, _, hcw⟩
          · exact hw
          · simp only [List.mem_singleton] at he_m; subst he_m
            rcases hcw with rfl | ⟨_, ha, _⟩
            · exact hw
            · simp [Footprints.isArr] at ha
        have hsr_sp : SlotRole arraySpineKey (roleAt s.W sp) := by
          cases hrx : ρ j₀ with
          | objAt fs cd oid =>
            rw [hrx] at hsp; simp only [spineOf, fieldsOf] at hsp
            exact (hρ j₀) (.slot arraySpineKey sp) (by rw [hrx]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
          | _ => rw [hrx] at hsp; simp [spineOf, fieldsOf] at hsp
        cases hrsp : roleAt s.W sp with
        | none => rw [hrsp] at hsr_sp; cases hsr_sp
        | some rsp =>
          obtain ⟨w, hw, -, hrw⟩ := s.ok.2 sp rsp hrsp
          rw [hls] at hw; cases hw
          refine ⟨sp, ls, hsp, hge, hls', fun c0 hc0 => ⟨(hcs c0 hc0).1, fun u hu => ?_⟩⟩
          obtain ⟨o, hrc_r⟩ := hrw (.elem c0) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c0, hc0, rfl⟩)
          obtain ⟨u0, hu0, -, -⟩ := s.ok.2 c0 ⟨.elem, o⟩ hrc_r
          obtain ⟨w', hw', hch'⟩ := hpost.2 c0 u0 hu0
          have hu0' : h'[c0]? = some u0 := by
            rcases hch' with rfl | ⟨e, he_m, hrm, _⟩
            · exact hw'
            · simp only [List.mem_singleton] at he_m; subst he_m
              have hlk : (fieldsOf (ρ i)).lookup f = some c0 := by simpa [Region.mem, beq_iff_eq] using hrm
              have hsr_c : SlotRole f (roleAt s.W c0) := by
                cases hri : ρ i with
                | objAt fs cd oid =>
                  rw [hri] at hlk; simp only [fieldsOf] at hlk
                  exact (hρ i) (.slot f c0) (by rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
              rw [hrc_r] at hsr_c; simp [SlotRole] at hsr_c
          rw [hu0'] at hu; cases hu
          exact (hcs c0 hc0).2 u hu0
      · simp only [frame, hsw, Bool.false_eq_true, ↓reduceIte] at hpost hse
        refine freshObjArrAt_of_fields_only s.ok hρ (hρ j₀) (fun e he => ?_) hpost (hsat.freshObjArr j₀ hm)
        simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he; subst he
        refine .inr (fun hfeq => ?_)
        subst hfeq
        simp [stepSpinesExtend, ExpressionEffects.fieldWriteFrame, Region.cats, arraySpineKey, keyClass, Change.le, Change.rank] at hse
    · simp only [frame] at hse; simp only [hse] at hj; cases hj
  · intro p hp u hu
    by_cases hkf : stepKeepsFields frame = true
    · simp only [frame] at hkf; simp only [hkf, ↓reduceIte] at hp
      exact shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView p hp u hu
    · simp only [frame] at hkf; simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
      exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
  · intro p hp u hu
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hp
      have hsw := stepSpinesWithin_of_extend (posts := []) hse
      by_cases hkf : stepKeepsFields frame = true
      · simp only [frame] at hkf; simp only [hkf, ↓reduceIte] at hp
        exact shift_freshViewCells_of_within_keepsFields hsw hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
      · simp only [frame] at hkf; simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
        exact shift_freshViewCells_nil_of_within hsw hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
    · simp only [frame] at hse; simp only [hse] at hp; cases hp
  · intro p hp
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hp
      exact shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh p hp
    · simp only [frame] at hse; simp only [hse] at hp; cases hp
  · intro p hp
    by_cases hkc : (stepSpinesExtend frame && stepKeepsCellKey frame) = true
    · simp only [frame] at hkc; simp only [hkc, ↓reduceIte] at hp
      simp only [Bool.and_eq_true] at hkc
      exact shift_orFreshCell_of_post hkc.1 hkc.2 hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
    · simp only [frame] at hkc; simp only [hkc] at hp; cases hp
  · intro j hj
    by_cases hse : stepSpinesExtend frame = true
    · simp only [frame] at hse; simp only [hse, ↓reduceIte] at hj
      exact shift_modOwnedArr_of_post hse hsat.len s.ok hρ hρ hpost hsat.modOwnedArr j hj
    · simp only [frame] at hse; simp only [hse] at hj; cases hj
  · intro j hj
    simp only [List.mem_ite_nil_right] at hj
    obtain ⟨hkl, hj⟩ := hj
    rcases Bool.or_eq_true_iff.mp hkl with hkc | hwa
    · simp only [Bool.and_eq_true] at hkc
      exact shift_modLazy_of_post hkc.1 hkc.2 hsat.len hmU hWext s.ok hokU hρ hρ hpost hsat.modLazy j hj
    · simp only [Bool.and_eq_true] at hwa
      obtain ⟨hse, hmatch⟩ := hwa
      cases hex : node.expression with
      | writeAt kw obj0 val0 =>
        rw [hex] at hmatch hsteps h4
        cases obj0 with
        | var oi =>
          cases val0 with
          | var u =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hmatch
            obtain ⟨⟨⟨rfl, hult⟩, humem⟩, hmvmem⟩ := hmatch
            have hoilt : oi < c.context.length := by
              simp only [ExpressionEffects.fieldWriteStep, HeapExpressionRules.writeSlots] at h4
              cases hoig : c.context[oi]? with
              | none => simp [hoig] at h4
              | some _ => exact (List.getElem?_eq_some_iff.mp hoig).1
            simp only [instantiate] at hsteps
            exact shift_modLazy_of_writeArr hse hsat.len hmU hWext s.ok hokU hρ (hval_lt oi hoilt) (hval_lt u hult)
              (hρ u) hval hpost hsteps (hsat.modOwnedArr u humem) (hsat.modOwnedView u hmvmem) hsat.modLazy j hj
          | _ => simp at hmatch
        | _ => simp at hmatch
      | _ => rw [hex] at hmatch; simp at hmatch

omit [DecidableEq ι] in
private theorem stepCheck_freshCellWrite_sound {G : NormalGraph ι} {spec : CallEffects.EffectSpec}
    {tbl : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    (hwf : spec.wf = true)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hρ : RootsOk s.W ρ)
    (hval_lt : ∀ j < c.context.length, isVal (ρ j) = true)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true)
    (hff_kept : ∀ p ∈ (tbl.at l).freshFields,
      (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
      FieldFresh ε.heap.length h' (ρ p.1) p.2) :
    let sh := (tbl.at l).shift
    PostHolds spec W₀ ε.env ρ v ε.heap h' { sh with
      freshArrFields := [], freshView := sh.freshView.filter (·.2.isEmpty),
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty),
      modLazy := [], purePrefix := false,
      freshFields := ((tbl.at l).freshFields.filter fun p => HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1).map fun (j, f) => (j + 1, f) } := by
  cases hex : node.expression with
  | writeAt k0 e1 e2 =>
    cases e1 with
    | var ci =>
      cases e2 with
      | var ui =>
        rw [hex] at h2
        simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.any_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h2
        obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, hall_u⟩ := h2
        subst hcieq
        obtain ⟨hfo_c, loc, w0, hlk_c, hget_c, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
        rw [hex] at hsteps; simp only [instantiate] at hsteps
        obtain ⟨hh', rfl⟩ := steps_writeCell (hval_lt ci' hclt) (hval_lt ui hult) hlk_c hval hsteps
        have hloc_ge : ε.heap.length ≤ loc := hfo_c.2 loc (by
          cases hrc : ρ ci' with
          | objAt fs cd oid =>
            rw [hrc] at hlk_c
            simp only [fieldsOf] at hlk_c
            simp only [ownOf, List.mem_map]
            exact ⟨(cellKey, loc), mem_of_lookup_some hlk_c, rfl⟩
          | _ => rw [hrc] at hlk_c; simp [fieldsOf] at hlk_c)
        have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
          refine ⟨by rw [hh']; simpa using hsat.len, fun m mv hmv => ?_⟩
          have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hmv).1
          have hne : loc ≠ m := by omega
          obtain ⟨u0, hu0, hch⟩ := hsat.holds.2 m mv hmv
          exact ⟨u0, by rw [hh', List.getElem?_set_ne hne]; exact hu0, hch⟩
        have hpost_cell : Post [(.field ci' cellKey, .any)] ρ s.h h' := by
          refine ⟨by rw [hh']; simp, fun m mv hmv => ?_⟩
          by_cases hmeq : loc = m
          · subst hmeq
            have hltm : loc < s.h.length := (List.getElem?_eq_some_iff.mp hmv).1
            refine ⟨ρ ui, by rw [hh', List.getElem?_set_self hltm], .inr ⟨(.field ci' cellKey, .any),
              .head _, by simpa [Region.mem] using hlk_c, trivial⟩⟩
          · exact ⟨mv, by rw [hh', List.getElem?_set_ne hmeq]; exact hmv, .inl rfl⟩
        have hse_cell : stepSpinesExtend [(.field ci' cellKey, .any)] = true := rfl
        have hsw_cell : stepSpinesWithin [(.field ci' cellKey, .any)] [] = true := rfl
        refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
          shift_freshArr_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArr,
          shift_freshArrNull_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArrNull,
          shift_freshObj_ok hsat.freshObj,
          shift_freshObjExact_ok hsat.freshObjExact,
          (fun _ h => by cases h),
          (fun j hj => by
            obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
            exact freshObjArrAt_of_fields_only s.ok hρ (hρ j₀)
              (fun e he => by simp only [List.mem_singleton] at he; subst he; exact .inr (by simp [cellKey, arraySpineKey]))
              hpost_cell (hsat.freshObjArr j₀ hm)),
          shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView,
          shift_freshViewCells_nil_of_within hsw_cell hsat.len s.ok hρ hρ hpost_cell (fun _ h => by cases h) hsat.freshViewCells,
          shift_orFresh_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.orFresh, ?_,
          shift_modOwned_ok hsat.modOwned,
          shift_modOwnedArr_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.modOwnedArr,
          shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
          shift_modNested_ok hsat.modNested,
          (fun _ h => by cases h),
          shift_modClosure_ok hsat.modClosure,
          shift_modGetFn_ok hsat.modGetFn,
          (fun h => by cases h),
          (fun hsep loc' hlt' hisp => isSpineCell_of_stepSpinesExtend hse_cell s.ok hρ hpost_cell (hsat.spinesExtendPrefix hsep loc' hlt' hisp)),
          shift_linkOrInert_ok hsat.linkOrInert,
          (fun p hp => by
            obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
            exact hff_kept (j₀, f₀) hm hk)⟩
        intro p hp
        obtain ⟨⟨j₀, x', q'⟩, hmem', rfl⟩ := List.mem_map.mp hp
        obtain ⟨hfo', loc', w', hlk', hget', hof'⟩ := hsat.orFreshCell (j₀, x', q') hmem'
        by_cases hleq : loc = loc'
        · subst hleq
          have hltl : loc < s.h.length := (List.getElem?_eq_some_iff.mp hget').1
          refine ⟨hfo', loc, ρ ui, hlk', by rw [hh', List.getElem?_set_self hltl], ?_⟩
          rcases hall_u (j₀, x', q') hmem' with (hfu | hofu) | ⟨hsg, hlu⟩
          · have hfr := freshRegionAt_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hpost_cell
              (hsat.freshArr ui hfu)
            have hfr' := hsat.freshArr ui hfu
            exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr'.noDescriptorSpine (hρ ui))⟩
          · exact orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ (hρ ui) hpost_cell
              (hsat.orFresh (ui, x', q') hofu)
          · have hrp := hsat.links (ui, x', q') hlu
            exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
              (readPath_refsOk_local hok₀ (hρ₀ x') hrp)⟩
        · have hw'_refs : RefsOk s.W w' := by
            cases hrj : ρ j₀ with
            | objAt fs cd oid =>
              rw [hrj] at hlk'; simp only [fieldsOf] at hlk'
              have hsr : SlotRole cellKey (roleAt s.W loc') := (hρ j₀) (.slot cellKey loc') (by
                rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk'))
              cases hrl : roleAt s.W loc' with
              | none => rw [hrl] at hsr; cases hsr
              | some role =>
                obtain ⟨w1, hw1, -, hwr⟩ := s.ok.2 loc' role hrl
                rw [hget'] at hw1; cases hw1; exact hwr
            | _ => rw [hrj] at hlk'; simp [fieldsOf] at hlk'
          refine ⟨hfo', loc', w', hlk', by rw [hh', List.getElem?_set_ne hleq]; exact hget',
            orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hw'_refs hpost_cell hof'⟩
      | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
    | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
  | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2

private theorem steps_throw_not_val :
    ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact steps_throw_not_val hrest hv

private theorem slots_lookup_of_nodup_node : ∀ (ks : List PropKey) (base idx : Nat) (k : PropKey),
    noDupKeys ks = true → ks[idx]? = some k → (slots base ks).lookup k = some (base + idx)
  | [], _, _, _, _, h => by simp at h
  | k0 :: rest, base, idx, k, hnd, hget => by
    simp only [noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [slots]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      have hne : k0 ≠ k := fun heq => by
        have hm : k0 ∈ rest := heq ▸ List.mem_of_getElem? hget
        rw [List.contains_iff_mem.mpr hm] at hnd
        exact Bool.noConfusion hnd.1
      have hbeq : (k == k0) = false := beq_eq_false_iff_ne.mpr hne.symm
      have ih := slots_lookup_of_nodup_node rest (base + 1) idx' k hnd.2 hget
      simp only [slots, List.lookup, hbeq]
      simpa [Nat.add_assoc, Nat.add_comm 1 idx'] using ih

private theorem steps_makeObj_field_read_val {k : Nat} {h h' : Heap} {ρ : Env} {ks : List PropKey}
    {es : List Tm} {v : Val} {width : Nat}
    (hlen_eq : ks.length = es.length)
    (hnd : noDupKeys ks = true)
    (hargs : es.all (isPureValArg width) = true)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent ks (instantiateArgs 0 ρ es)) h' v) :
    ∀ {f : String} {e : Tm}, (.str f, e) ∈ ks.zip es →
      HeapKnowledge.readPath h' v [f] = some (instantiate 0 ρ e) := by
  have hvals : ∀ a ∈ instantiateArgs 0 ρ es, isVal a = true := by
    intro a ha
    have : a ∈ es.map (instantiate 0 ρ) := by simpa [instantiateArgs_eq_map] using ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
    exact isPureValArg_isVal hval_lt (List.all_eq_true.mp hargs e he)
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | makeArg ha _ hs1 =>
      intro _ _ _
      exact False.elim (value_no_step (hvals _ (List.mem_of_getElem? ha)) hs1)
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length ks) .absent (h.length + (instantiateArgs 0 ρ es).length)) = true := rfl
      cases hrest with
      | refl =>
        intro f e hmem
        obtain ⟨idx, hidx, hpair⟩ := List.mem_iff_getElem.mp hmem
        have hidx_ks : idx < ks.length := by rw [List.length_zip] at hidx; omega
        have hidx_es : idx < es.length := by omega
        have hks_get : ks[idx]? = some (.str f) := by
          rw [List.getElem?_eq_getElem hidx_ks]
          have := congrArg Prod.fst hpair; simpa [List.getElem_zip] using this
        have hes_get : es[idx]? = some e := by
          rw [List.getElem?_eq_getElem hidx_es]
          have := congrArg Prod.snd hpair; simpa [List.getElem_zip] using this
        have hlk := slots_lookup_of_nodup_node ks h.length idx (.str f) hnd hks_get
        have hget : ((h ++ instantiateArgs 0 ρ es) ++ [.nul])[h.length + idx]? = some (instantiate 0 ρ e) := by
          have hlen_inst : (instantiateArgs 0 ρ es).length = es.length := by
            simp [instantiateArgs_eq_map]
          have hlt1 : h.length + idx < (h ++ instantiateArgs 0 ρ es).length := by
            rw [List.length_append, hlen_inst]; omega
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, instantiateArgs_eq_map, List.getElem?_map, hes_get, Option.map_some]
        simp only [HeapKnowledge.readPath, hlk, hget]
      | next hs2 _ => intro _ _ _; exact False.elim (value_no_step hv0 hs2)

set_option maxHeartbeats 400000 in
/-- **Single-node soundness on normal return / normal exit (full, generalized for masked typing)**:
supports `ConfinedEntry.HoldsAlways`, local `owned` cells, verified `freshCodes` closures,
`throwOnly` dead-to-return tracking (`SpecAtFull`), and masked typing `ρm` / `T`. -/
theorem checkNode_sound_normal_full_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hpf : useThrowOnly = true → PlainFreshAt s.W tbl l ρ s.h)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hρm_full : freshCodes ≠ [] → ρm = ρ)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    ((useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    (node.continuation = .ret → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
      (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v) ∧
      (freshArrFields = true → FreshArrFieldsAt ε.heap.length h' v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label
        (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  unfold checkNode at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead hchk
    cases hex : node.expression with
    | throw a =>
      rw [hex] at hsteps
      simp only [instantiate] at hsteps
      exact False.elim (steps_throw_not_val hsteps hval)
    | _ =>
      rw [hex] at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      refine ⟨.inl ⟨hdead.1.1, hdead.1.2, hdead.2⟩,
        fun hret => by exfalso; rw [hret] at hchk; simp at hchk,
        fun t pushed hmem => .inl ⟨hdead.1.1, hdead.1.2, hchk.1.2 (t, pushed) hmem⟩⟩
  rw [ite_eq_right hdead] at hchk
  rcases hsatFull with ⟨huse, hot_f, hto_t⟩ | ⟨hsat, hfc_at⟩
  · exfalso; simp [huse, hot_f, hto_t] at hdead
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  split at hchk
  · cases hchk
  · rename_i post hsc'
    have hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys useThrowOnly extraInert = some post := by
      cases node.handler <;> exact hsc'
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
    have hlen_step : s.h.length ≤ h'.length := steps_len_le hsteps
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hlen_step
    obtain ⟨mU, hmU, U, hWext, hadmU, hokU, hvref, hT⟩ := safe_steps_val hkn s.adm s.ok hsteps hsafe hval
    have hff_kept : ∀ p ∈ (tbl.at l).freshFields,
        (HeapExpressionRules.stableFirst G c.context p.1 p.2 || ArgumentRegionFresh.nullishSlot G c.context p.1) = true →
        FieldFresh ε.heap.length h' (ρ p.1) p.2 :=
      fun p hp hk => keptFF_of_steps he hsafe hsteps hkn (hff_eq p.1 p.2 hk) (hsat.freshFields p hp) hk
    have hpost_core : PostHolds spec W₀ ε.env ρ v ε.heap h' post := by
      unfold stepCheck at hsc
      dsimp only at hsc
      -- Branch 1: Pure / allocating
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · rw [ite_eq_left h1] at hsc; cases hsc
        simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          LocalConfinement.inspect_instantiate_vals (d := 0) h1.1 (by simpa using h1.2) hval_lt
        have hpref : s.h.IsPrefix h' := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
        have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' :=
          EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm)
        have hse_nil : stepSpinesExtend [] = true := rfl
        have hsw_nil : stepSpinesWithin [] [] = true := rfl
        have hkc_nil : stepKeepsCellKey [] = true := rfl
        have hkf_nil : stepKeepsFields [] = true := rfl
        have hsh_l := shift_links_ok (v := v) hsat.links
        have hsh_fs := shift_freshSpines_ok (v := v) hsat.freshSpines
        have hsh_fa := shift_freshArr_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArr
        have hsh_fan := shift_freshArrNull_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArrNull
        have hsh_fo := shift_freshObj_ok (v := v) hsat.freshObj
        have hsh_foe := shift_freshObjExact_ok (v := v) hsat.freshObjExact
        have hsh_faf : ∀ j ∈ (tbl.at l).shift.freshArrFields, FreshArrFieldsAt ε.heap.length h' (push v ρ j) := by
          intro j hj
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact freshArrFieldsAt_of_field_kept
            (fun _ _ hlk => field_kept_of_stepKeepsFields hkf_nil s.ok hρ (hρ j₀) hpost_nil hlk)
            (fun _ hfr => freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil hfr)
            (hsat.freshArrFields j₀ hm)
        have hkeep_pure : ∀ loc < s.h.length, h'[loc]? = s.h[loc]? := by
          intro loc hlt_s
          have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
          obtain ⟨w, hw, hch⟩ := hpost_nil.2 loc _ hu
          rcases hch with rfl | ⟨_, hm, -⟩
          · rw [hw, ← hu]
          · cases hm
        have hsh_foa : ∀ j ∈ (tbl.at l).shift.freshObjArr, FreshObjArrAt ε.heap.length h' (push v ρ j) := by
          intro j hj
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact freshObjArrAt_of_keep_all s.ok (hρ j₀) hkeep_pure (hsat.freshObjArr j₀ hm)
        have hsh_fv := shift_freshView_of_keepsFields (v := v) hkf_nil hmU hWext s.ok hokU hρ hρ hpost_nil hsat.freshView
        have hsh_fvc := shift_freshViewCells_of_within_keepsFields (v := v) hsw_nil hkf_nil hsat.len s.ok hρ hρ hpost_nil (fun _ h => by cases h) hsat.freshViewCells
        have hsh_of := shift_orFresh_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFresh
        have hsh_ofc := shift_orFreshCell_of_post (v := v) hse_nil hkc_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFreshCell
        have hsh_mo := shift_modOwned_ok (v := v) hsat.modOwned
        have hsh_ma := shift_modOwnedArr_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.modOwnedArr
        have hsh_mv := shift_modOwnedView_of_ext (v := v) hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView
        have hsh_mn := shift_modNested_ok (v := v) hsat.modNested
        have hsh_ml := shift_modLazy_of_post (v := v) hse_nil hkc_nil hsat.len hmU hWext s.ok hokU hρ hρ hpost_nil hsat.modLazy
        have hsh_mc := shift_modClosure_ok (v := v) hsat.modClosure
        have hsh_mg := shift_modGetFn_ok (v := v) hsat.modGetFn
        have hsh_li := shift_linkOrInert_ok (v := v) hsat.linkOrInert
        have hvar_eq : ∀ j, node.expression = .var j → v = ρ j := by
          intro j heq
          have hjlt : j < c.context.length := by
            have := h1.2; rw [heq] at this; simpa [ProgramCertificates.checkScope] using this
          rw [heq] at hsteps; simp only [instantiate] at hsteps
          exact (steps_val_eq (hval_lt j hjlt) hsteps).2
        refine ⟨hholds', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              simpa [push, hvar_eq j' hex] using hsat.links (j', x, q) hmem
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                      obtain ⟨hmem, hcond⟩ := List.mem_filter.mp hfm
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨rfl, hkb⟩ := hcond
                      simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                      have hrm_eq := hreadField f j' hex
                      rw [← hrm_eq] at hsteps
                      obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                        steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                      rw [hrm_eq] at hobj
                      have hrp0 := hsat.links (j', x, q) hmem
                      have hrv0 : RefsOk W₀ (ρ j') := readPath_refsOk_local hok₀ (hρ₀ x) hrp0
                      have hsr : SlotRole (.str f) (roleAt W₀ loc) := by
                        rw [hobj] at hrv0
                        exact hrv0 (.slot (.str f) loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                      have hlt₀ : loc < ε.heap.length := by
                        cases hrl : roleAt W₀ loc with
                        | none => rw [hrl] at hsr; cases hsr
                        | some _ =>
                          have := roleAt_lt hrl
                          have hlenW : ε.heap.length = (entries W₀).length := by simpa using hok₀.1.1
                          omega
                      have hrm : (Region.path x q (.str f)).mem ε.env ε.heap loc = true := by
                        simp [Region.mem, hrp0, hobj, fieldsOf, hlk]
                      have heq0 : s.h[loc]? = ε.heap[loc]? := by
                        rcases Bool.or_eq_true_iff.mp hkb with hkb1 | hsf
                        · rcases Bool.or_eq_true_iff.mp hkb1 with hpp | hkb'
                          · simp only [Bool.and_eq_true, bne_iff_ne] at hpp
                            cases hrl : roleAt W₀ loc with
                            | none => rw [hrl] at hsr; cases hsr
                            | some role =>
                              rw [hrl] at hsr
                              have hk : role.kind = .field ∨ role.kind = .cell := by
                                cases role with
                                | mk base o =>
                                  cases base with
                                  | field _ => exact .inl rfl
                                  | cell _ => exact .inr rfl
                                  | spine sf =>
                                    cases sf with
                                    | array => exact absurd hsr hpp.2
                                    | view _ _ _ => cases hsr
                                  | elem | identity => cases hsr
                              exact hsat.purePrefix hpp.1 loc hlt₀ role hrl hk
                          · exact specKeepsBaseRegion_sound hok₀ hρ₀ hpub hwf hsat.holds hkb' hlt₀ hrm
                        · unfold HeapExpressionRules.stableFirst at hsf
                          rw [hA] at hsf
                          obtain hv0 | hv0 | ⟨flds, oid', hv0, hst⟩ :=
                            HeapExpressionRules.stableFieldPresent_at hsf (he.2 j' A hA)
                          · rw [hrm_eq, hobj] at hv0; cases hv0
                          · rw [hrm_eq, hobj] at hv0; cases hv0
                          · rw [hrm_eq, hobj] at hv0; cases hv0
                            obtain ⟨c_s, val_s, hl_s, hc_s⟩ := hst.present hlk
                            obtain ⟨hle_n, hwext⟩ := hsW
                            have h1 := s.ok.stable_value (Nat.zero_lt_of_lt hkn) hl_s hc_s
                            have h2 := stable_eq_entry_of_wext hle_n hwext (Nat.zero_lt_of_lt hkn) hok₀ hlt₀ hl_s hc_s
                            rw [h1, h2]
                      have hget0 : ε.heap[loc]? = some v := by rw [← heq0, hget]
                      simp [Footprints.readPath_append, hrp0, hobj, HeapKnowledge.readPath, hlk, hget0, push]
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_l p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshSpines.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshSpines i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | arrLit args =>
              rw [hex] at hj hsteps
              simp only [List.mem_singleton] at hj; subst hj
              simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh hsteps hval
              exact ⟨ls, rfl, fun c' hc' => Nat.le_trans hsat.len (hls c' hc').1⟩
            | _ => rw [hex] at hj; cases hj
          · exact hsh_fs j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfr := freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil
                  (hsat.freshArr i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hfr
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.makeAt pr ks es) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases pr with
                | absent =>
                  cases ks with
                  | cons k1 ks1 =>
                    cases ks1 with
                    | cons k2 ks2 =>
                      cases ks2 with
                      | nil =>
                        cases es with
                        | cons e1 es1 =>
                          cases es1 with
                          | cons e2 es2 =>
                            cases es2 with
                            | nil =>
                              cases e1 with
                              | var si =>
                                cases e2 with
                                | var pi =>
                                  simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq,
                                    decide_eq_true_eq, List.contains_iff_mem] at hfa
                                  obtain ⟨⟨⟨rfl, rfl⟩, hsmem⟩, hpi⟩ := hfa
                                  obtain ⟨ls, hls_eq, hls_ge⟩ := hsat.freshSpines si hsmem
                                  have hst' : Steps k s.h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, ρ pi]) h' v := by
                                    simpa [instantiate, hls_eq] using hsteps
                                  exact steps_makeArrObj_freshRegion hsat.len hls_ge (hval_lt pi hpi) hval hst'
                                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | letE a b =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.letE a b) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases a with
                | arrLit args =>
                  cases b with
                  | makeAt pr ks es =>
                    cases pr with
                    | absent =>
                      cases ks with
                      | cons k1 ks1 =>
                        cases ks1 with
                        | cons k2 ks2 =>
                          cases ks2 with
                          | nil =>
                            cases es with
                            | cons e1 es1 =>
                              cases es1 with
                              | cons e2 es2 =>
                                cases es2 with
                                | nil =>
                                  cases e1 with
                                  | var z =>
                                    cases z with
                                    | zero =>
                                      cases e2 with
                                      | var pi =>
                                        cases pi with
                                        | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                        | succ pi =>
                                          simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                            beq_iff_eq, decide_eq_true_eq] at hfa
                                          obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                                          have hpi' : pi < c.context.length := by simpa using hpi
                                          have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                                          have hst' : Steps k s.h
                                              (.letE (.arrLit (instantiateArgs 0 ρ args))
                                                (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                            simpa [instantiate, Nat.add_comm] using hsteps
                                          exact steps_letArrObj_freshRegion hsat.len (hval_lt pi hpi') hsc_pi hval hst'
                                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                    | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | _ => rw [hex] at hj; simp [LocalConfinement.isFreshArrObjTerm] at hj
          · exact hsh_fa j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArrNull.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfn := (hsat.freshArrNull i (List.contains_iff_mem.mp hc)).of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil
                simpa [push, hvar_eq i hex] using hfn
              · simp only [hc] at hj; cases hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j' =>
                  by_cases hcond : (j' < c.context.length && (tbl.at l).freshArrFields.contains j') = true
                  · simp only [hcond, ↓reduceIte] at hj
                    cases hA : c.context[j']? with
                    | none => simp [hA] at hj
                    | some A =>
                      simp only [hA] at hj
                      cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                      | false => simp [hfo] at hj
                      | true =>
                        simp only [hfo, ↓reduceIte, List.mem_singleton] at hj; subst hj
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcond hfo
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        have hrm_eq := hreadField f j' hex
                        rw [← hrm_eq] at hsteps
                        obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                          steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                        rw [hrm_eq] at hobj
                        subst hh_eq
                        have hlk' : (fieldsOf (ρ j')).lookup (.str f) = some loc := by simpa [hobj, fieldsOf] using hlk
                        exact (hsat.freshArrFields j' hcond.2).2 (.str f) loc v hlk' hget
                  · simp only [hcond] at hj; cases hj
                | _ => cases hj
              | _ => cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_fan j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObj.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshObj i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact .inl (steps_makeAt_freshObject hsat.len hsteps hval)
              | _ => simp [LocalConfinement.isFreshArrObjTerm, isFreshObjElemRead] at hj
            | _ =>
              by_cases hfa : (LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression ||
                  isFreshObjElemRead c.context.length (tbl.at l).freshObjArr node.expression) = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                rcases Bool.or_eq_true_iff.mp hfa with hfa1 | hfe
                · exact .inl (steps_freshArrObj_freshObject hscoped hsat.len hfa1 hval hsteps).1
                · exact steps_elemAt_freshObjArr s.ok hρ (Confinement.heapVals_of_indexed s) hval_lt hsat.freshObjArr hfe (hex ▸ h1.1) (hex ▸ h1.2) hsteps hval
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_fo j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObjExact.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshObjExact i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact steps_makeAt_freshObject hsat.len hsteps hval
              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact (steps_freshArrObj_freshObject hscoped hsat.len hfa hval hsteps).1
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_foe j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArrFields.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfaf := freshArrFieldsAt_of_field_kept
                  (fun _ _ hlk => field_kept_of_stepKeepsFields hkf_nil s.ok hρ (hρ i) hpost_nil hlk)
                  (fun _ hfr => freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil hfr)
                  (hsat.freshArrFields i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hfaf
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                dsimp only at hj
                split at hj
                · rename_i hall
                  simp only [List.mem_singleton] at hj; subst hj
                  simp only [instantiate] at hsteps
                  exact stepCheck_pure_makeAt_freshArrFields hsat hρm_inert hval_lt hall hsteps hval
                · cases hj
              | _ => cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_faf j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObjArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using
                  freshObjArrAt_of_keep_all s.ok (hρ i) hkeep_pure (hsat.freshObjArr i (List.contains_iff_mem.mp hc))
              · simp only [hc] at hj; cases hj
            | _ =>
              by_cases hfa : isFreshObjArrLitTerm c.context.length (tbl.at l).freshObj (isInertSlot G c.context stepK extraInert) node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact steps_freshObjArrLit hsat.len hval_lt hscoped hsat.freshObj hρm_inert hfa hsteps hval
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_foa j hj
        · intro p hp u hu
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨j', q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              rw [push, hvar_eq j' hex] at hu
              exact hsh_fv (j' + 1, q) (List.mem_map.mpr ⟨(j', q), hmem, rfl⟩) u hu
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                dsimp only at hp
                unfold extractFreshObjPaths at hp
                split at hp
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                  obtain ⟨⟨hlen_eq, hnd⟩, hvars_b⟩ := hcond
                  have hvars : ∀ e ∈ es, ∃ u', e = .var u' ∧ u' < c.context.length := by
                    intro e he_m
                    have hvb := hvars_b e he_m
                    cases e with
                    | var u' => exact ⟨u', rfl, of_decide_eq_true hvb⟩
                    | _ => cases hvb
                  obtain ⟨⟨k0, e0⟩, hzip, hp2⟩ := List.mem_flatMap.mp hp
                  cases k0 with
                  | str f =>
                    cases e0 with
                    | var u0 =>
                      obtain ⟨⟨u', q⟩, hfm, rfl⟩ := List.mem_map.mp hp2
                      obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                      simp only [beq_iff_eq] at hueq; subst hueq
                      simp only [instantiate] at hsteps
                      have hfr1 := steps_makeObj_field_read hlen_eq hnd hvars hval_lt hval hsteps hzip
                      have hu_eq : HeapKnowledge.readPath h' (ρ u') q = some u := by
                        simp only [push] at hu
                        have : HeapKnowledge.readPath h' v (f :: q) =
                            (HeapKnowledge.readPath h' v [f]).bind (fun w => HeapKnowledge.readPath h' w q) := by
                          simpa using (Footprints.readPath_append h' v [f] q)
                        rw [this, hfr1, Option.bind_some] at hu; exact hu
                      exact hsh_fv (u' + 1, q) (List.mem_map.mpr ⟨(u', q), hmem, rfl⟩) u hu_eq
                    | _ => simp at hp2
                  | _ => simp at hp2
                · cases hp
              | _ => cases hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', q0⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
                      cases hj' : (j' == j) with
                      | false => simp [hj'] at hfm
                      | true =>
                        have : j' = j := beq_iff_eq.mp hj'; subst this
                        simp only [hj', ↓reduceIte] at hfm
                        cases q0 with
                        | nil => simp at hfm
                        | cons f' rest =>
                          simp only [] at hfm
                          cases hf' : (f' == f) with
                          | false => simp [hf'] at hfm
                          | true =>
                            have : f' = f := beq_iff_eq.mp hf'; subst this
                            simp only [hf', ↓reduceIte, Option.some.injEq] at hfm; subst hfm
                            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                            have hrm_eq := hreadField f' j' hex
                            rw [← hrm_eq] at hsteps
                            obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                              steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                            rw [hrm_eq] at hobj
                            subst hh_eq
                            have hrp_j : HeapKnowledge.readPath s.h (ρ j') (f' :: rest) = some u := by
                              simpa [HeapKnowledge.readPath, hobj, hlk, hget, push] using hu
                            exact hsat.freshView (j', f' :: rest) hmem u hrp_j
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_fv p hp u hu
        · intro p hp u hu
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨j', q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              rw [push, hvar_eq j' hex] at hu
              exact hsh_fvc (j' + 1, q) (List.mem_map.mpr ⟨(j', q), hmem, rfl⟩) u hu
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                dsimp only at hp
                unfold extractFreshObjPaths at hp
                split at hp
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                  obtain ⟨⟨hlen_eq, hnd⟩, hvars_b⟩ := hcond
                  have hvars : ∀ e ∈ es, ∃ u', e = .var u' ∧ u' < c.context.length := by
                    intro e he_m
                    have hvb := hvars_b e he_m
                    cases e with
                    | var u' => exact ⟨u', rfl, of_decide_eq_true hvb⟩
                    | _ => cases hvb
                  obtain ⟨⟨k0, e0⟩, hzip, hp2⟩ := List.mem_flatMap.mp hp
                  cases k0 with
                  | str f =>
                    cases e0 with
                    | var u0 =>
                      obtain ⟨⟨u', q⟩, hfm, rfl⟩ := List.mem_map.mp hp2
                      obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                      simp only [beq_iff_eq] at hueq; subst hueq
                      simp only [instantiate] at hsteps
                      have hfr1 := steps_makeObj_field_read hlen_eq hnd hvars hval_lt hval hsteps hzip
                      have hu_eq : HeapKnowledge.readPath h' (ρ u') q = some u := by
                        simp only [push] at hu
                        have : HeapKnowledge.readPath h' v (f :: q) =
                            (HeapKnowledge.readPath h' v [f]).bind (fun w => HeapKnowledge.readPath h' w q) := by
                          simpa using (Footprints.readPath_append h' v [f] q)
                        rw [this, hfr1, Option.bind_some] at hu; exact hu
                      exact hsh_fvc (u' + 1, q) (List.mem_map.mpr ⟨(u', q), hmem, rfl⟩) u hu_eq
                    | _ => simp at hp2
                  | _ => simp at hp2
                · cases hp
              | _ => cases hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', q0⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
                      cases hj' : (j' == j) with
                      | false => simp [hj'] at hfm
                      | true =>
                        have : j' = j := beq_iff_eq.mp hj'; subst this
                        simp only [hj', ↓reduceIte] at hfm
                        cases q0 with
                        | nil => simp at hfm
                        | cons f' rest =>
                          simp only [] at hfm
                          cases hf' : (f' == f) with
                          | false => simp [hf'] at hfm
                          | true =>
                            have : f' = f := beq_iff_eq.mp hf'; subst this
                            simp only [hf', ↓reduceIte, Option.some.injEq] at hfm; subst hfm
                            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                            have hrm_eq := hreadField f' j' hex
                            rw [← hrm_eq] at hsteps
                            obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                              steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                            rw [hrm_eq] at hobj
                            subst hh_eq
                            have hrp_j : HeapKnowledge.readPath s.h (ρ j') (f' :: rest) = some u := by
                              simpa [HeapKnowledge.readPath, hobj, hlk, hget, push] using hu
                            exact hsat.freshViewCells (j', f' :: rest) hmem u hrp_j
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_fvc p hp u hu
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              simp only [List.mem_append] at hp
              rcases hp with hp | hp
              · obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                simp only [beq_iff_eq] at hieq; subst hieq
                have hof' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ i') hpost_nil
                  (hsat.orFresh (i', x, q) hmem)
                simpa [push, hvar_eq i' hex] using hof'
              · by_cases hsg : specSpinesGrow spec = true
                · simp only [hsg, ↓reduceIte] at hp
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  have hrp := hsat.links (i', x, q) hmem
                  have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                    (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                  rw [push, hvar_eq i' hex]
                  exact .inl ⟨hrp, hcf'⟩
                · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length)) = true
                · simp only [hc, ↓reduceIte] at hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  obtain ⟨rfl, hilt⟩ := hc
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  obtain ⟨-, loc, u, hlk, hget, hofu⟩ := hsat.orFreshCell (i', x, q) hmem
                  simp only [instantiate] at hsteps
                  obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s) (hval_lt i' hilt)
                    hlk hget hval hsteps
                  rw [hh_eq]; exact hofu
                · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_of p hp
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hieq; subst hieq
              have hsh1 := hsh_ofc (i' + 1, x, q) (List.mem_map.mpr ⟨(i', x, q), hmem, rfl⟩)
              simpa [push, hvar_eq i' hex] using hsh1
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                cases ks with
                | cons k0 ks0 =>
                  cases ks0 with
                  | nil =>
                    cases es with
                    | cons e0 es0 =>
                      cases es0 with
                      | nil =>
                        cases e0 with
                        | var u =>
                          by_cases hc : (k0 == cellKey && decide (u < c.context.length)) = true
                          · simp only [hc, ↓reduceIte] at hp
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                            obtain ⟨rfl, hult⟩ := hc
                            simp only [instantiate] at hsteps
                            obtain ⟨hfo, loc, hlk, hget⟩ := steps_makeCell_fresh hsat.len (hval_lt u hult) hval hsteps
                            simp only [List.mem_append] at hp
                            rcases hp with hp | hp
                            · obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                              obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                              simp only [beq_iff_eq] at hueq; subst hueq
                              have hofu' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ u') hpost_nil
                                (hsat.orFresh (u', x, q) hmem)
                              exact ⟨hfo, loc, ρ u', hlk, hget, hofu'⟩
                            · by_cases hsg : specSpinesGrow spec = true
                              · simp only [hsg, ↓reduceIte] at hp
                                obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                                obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                                simp only [beq_iff_eq] at hueq; subst hueq
                                have hrp := hsat.links (u', x, q) hmem
                                have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                                  (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                                exact ⟨hfo, loc, ρ u', hlk, hget, .inl ⟨hrp, hcf'⟩⟩
                              · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
                          · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
                        | _ => simp at hp
                      | cons _ _ => simp at hp
                    | nil => simp at hp
                  | cons _ _ => simp at hp
                | nil => simp at hp
              | _ => simp at hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_ofc p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwned.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modOwned i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact steps_makeAt_confinedOrFresh hsat.len hsteps hval
              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    exact (hcell v hget).1.1
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact (steps_freshArrObj_confinedOrFreshArr hval_lt hscoped hsat.len hsat.freshSpines hfa hval hsteps).1
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_mo j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwnedArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hma' := confinedOrFreshArr_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ i) hpost_nil
                  (hsat.modOwnedArr i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hma'
              · simp only [hc] at hj; cases hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    rw [hh_eq]; exact (hcell v hget).1
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact steps_freshArrObj_confinedOrFreshArr hval_lt hscoped hsat.len hsat.freshSpines hfa hval hsteps
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_ma j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwnedView.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hmv' := ConfinedOrFreshBuffer.of_ext hsat.len hmU hWext s.ok hokU (hρ i)
                  (hsat.modOwnedView i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hmv'
              · simp only [hc] at hj; cases hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    rw [hh_eq]; exact (hcell v hget).2
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hnd := (steps_freshArrObj_freshObject hscoped hsat.len hfa hval hsteps).2
                simp only [push]
                intro b hbuf; simp [HeapKnowledge.viewBufferOf, hnd] at hbuf
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_mv j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modNested.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modNested i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_mn j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modLazy.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hml1 := hsh_ml (i + 1) (List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hc, rfl⟩)
                simpa [push, hvar_eq i hex] using hml1
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_ml j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modClosure.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modClosure i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_mc j hj
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨i', r⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hieq; subst hieq
              simpa [push, hvar_eq i' hex] using hsat.modGetFn (i', r) hmem
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases a0 with
              | var r =>
                by_cases hc : (k0 == .str "get" && decide (r < c.context.length) && (tbl.at l).modNested.contains r) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hp; subst hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, -⟩, hmnm⟩ := hc
                  obtain ⟨-, hget_fn⟩ := hsat.modNested r hmnm
                  simp only [instantiate] at hsteps
                  exact hget_fn k s.h h' v hsat.len hsteps hval
                · simp only [hc] at hp; cases hp
              | _ => cases hp
            | letE a b =>
              rw [hex] at hp hsteps
              cases a with
              | readAt k0 a0 =>
                cases a0 with
                | var r =>
                  cases b with
                  | makeAt cd ks es =>
                    cases cd with
                    | bound fn0 rv0 pre0 =>
                      cases fn0 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases rv0 with
                          | var r' =>
                            cases pre0 with
                            | nil =>
                              cases ks with
                              | nil =>
                                cases es with
                                | nil =>
                                  by_cases hc : (k0 == .str "get" && r' == r + 1 && decide (r < c.context.length) && (tbl.at l).modNested.contains r) = true
                                  · simp only [hc, ↓reduceIte, List.mem_singleton] at hp; subst hp
                                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                                    obtain ⟨⟨⟨rfl, rfl⟩, hrlt⟩, hmnm⟩ := hc
                                    have hsc_r : Scoped 0 (ρ r) := hscoped r
                                    have hst' : Steps k s.h (.letE (.readAt (.str "get") (ρ r)) (.makeAt (.bound (.var 0) (ρ r) []) [] [])) h' v := by
                                      simpa [instantiate, Nat.add_comm] using hsteps
                                    exact steps_letE_boundMember_confinedGetPair hsat.len (hval_lt r hrlt) hsc_r (hsat.modNested r hmnm) hval hst'
                                  · simp only [hc] at hp; cases hp
                                | cons _ _ => simp at hp
                              | cons _ _ => simp at hp
                            | cons _ _ => simp at hp
                          | _ => simp at hp
                        | succ _ => simp at hp
                      | _ => simp at hp
                    | _ => simp at hp
                  | _ => simp at hp
                | _ => simp at hp
              | _ => simp at hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_mg p hp
        · intro hpp loc hlt role hrl hk
          have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt hsat.len
          have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
          obtain ⟨w, hw, hch⟩ := hpost_nil.2 loc _ hu
          rcases hch with rfl | ⟨_, hm, -⟩
          · rw [hw, ← hu, hsat.purePrefix hpp loc hlt role hrl hk]
          · cases hm
        · intro hsep loc hlt hisp
          exact isSpineCell_of_stepSpinesExtend hse_nil s.ok hρ hpost_nil (hsat.spinesExtendPrefix hsep loc hlt hisp)
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', x⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              simpa [push, hvar_eq j' hex] using hsat.linkOrInert (j', x) hmem
            | _ => rw [hex] at hp; cases hp
          · exact hsh_li p hp
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', f'⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              intro u hu
              rw [push, hvar_eq j' hex] at hu
              have hrp_eq := readPath_eq_of_stepKeepsFields hkf_nil s.ok hρ hpost_nil (hρ j') (q := [f'])
              rw [hrp_eq] at hu
              exact hsat.freshFields (j', f') hmem u hu
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                dsimp only at hp
                unfold extractFreshFields at hp
                split at hp
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨⟨hlen_eq, hnd⟩, hargs⟩ := hcond
                  obtain ⟨⟨k0, e0⟩, hzip, hfm⟩ := List.mem_filterMap.mp hp
                  cases k0 with
                  | str f0 =>
                    dsimp only at hfm
                    have hfm' : (if (isInertLit e0 || (fun e => match e with
                      | .var u => u < c.context.length && ((tbl.at l).freshArr.contains u || (tbl.at l).freshArrNull.contains u || isInertSlot G c.context stepK extraInert u)
                      | _ => false) e0) = true then some (0, f0) else none) = some p := hfm
                    by_cases he_ok : (isInertLit e0 || (fun e => match e with
                      | .var u => u < c.context.length && ((tbl.at l).freshArr.contains u || (tbl.at l).freshArrNull.contains u || isInertSlot G c.context stepK extraInert u)
                      | _ => false) e0) = true
                    · rw [ite_eq_left he_ok] at hfm'
                      cases hfm'
                      simp only [instantiate] at hsteps
                      have hfr := steps_makeObj_field_read_val hlen_eq hnd hargs hval_lt hval hsteps hzip
                      intro u hu
                      simp only [push] at hu
                      rw [hfr, Option.some.injEq] at hu; subst hu
                      cases e0 with
                      | var u0 =>
                        simp only [isInertLit, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
                          Bool.or_eq_true, List.contains_iff_mem] at he_ok
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
                        rcases he_ok.2 with (hfa | hfan) | hin
                        · exact (hsat.freshArr u0 hfa).freshAt.ifSpine
                        · exact (hsat.freshArrNull u0 hfan).freshIfSpine
                        · exact FreshArrOrInert.freshIfSpine (h := s.h) (Or.inr (hρm_inert u0 hin))
                      | nul | undef | num _ | str _ | tru | fls | bigint _ | sym _ =>
                        exact FreshArrOrInert.freshIfSpine (h := s.h) (Or.inr ⟨rfl, rfl⟩)
                      | _ => simp [isInertLit] at he_ok
                    · rw [ite_eq_right he_ok] at hfm'; cases hfm'
                  | _ => cases hfm
                · cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · obtain ⟨⟨j₀, f₀⟩, hmem, rfl⟩ := List.mem_map.mp hp
            intro u hu
            simp only [push] at hu
            have hrp_eq := readPath_eq_of_stepKeepsFields hkf_nil s.ok hρ hpost_nil (hρ j₀) (q := [f₀])
            rw [hrp_eq] at hu
            exact hsat.freshFields (j₀, f₀) hmem u hu
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 1b: Pure throw (unreachable on normal return)
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          exact absurd hval (fun hv => throw_no_val hsteps hv)
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 2: Fresh local cell write `c.value = u`
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · simp only [h2, ↓reduceIte] at hsc; cases hsc
        exact stepCheck_freshCellWrite_sound hwf hok₀ hρ₀ hρ hval_lt hsat hval hsteps hWext hokU h2 hff_kept
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 3: Dense in-bounds array element write
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        rw [h3] at hsc; dsimp only at hsc
        split at hsc
        · rename_i hfit
          cases hsc
          obtain ⟨hinst_eq, hdw_eq, _, _⟩ := hnonPure h1f
          exact stepCheck_denseWrite_sound hwf hok₀ hρ₀ hroles hpub he hρ hkS hinst_eq (hdw_eq i h3) hsat hsafe hval hsteps hkn hWext hokU h3 hfit hff_kept
        · cases hsc
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        -- Branch 4: Direct field write
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          obtain ⟨i, f⟩ := ifp
          rw [h4] at hsc; dsimp only at hsc
          by_cases hfit : stepFrameFitsSpecMod spec (mkRebaseEv spec pub inWidth (tbl.at l) some) some (tbl.at l)
              (if ExpressionEffects.scalarWrite G c.context node.expression then [(.field i f, .scalar)] else ExpressionEffects.fieldWriteFrame i f) = true
          · rw [ite_eq_left hfit] at hsc; cases hsc
            obtain ⟨hinst_eq, _, hfw_eq, _⟩ := hnonPure h1f
            exact stepCheck_fieldWrite_sound hwf hok₀ hρ₀ hroles hpub he hρ hρm_inert hval_lt hinst_eq (hfw_eq i f h4) hsat hsafe hval hsteps hkn hWext hokU h4 hfit hff_kept
          · rw [ite_eq_right hfit] at hsc; cases hsc
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          -- Branch 5: General element write
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            obtain ⟨i, δ⟩ := idp
            rw [h5] at hsc; dsimp only at hsc
            split at hsc
            · rename_i hfit
              cases hsc
              obtain ⟨hinst_eq, _, _, hew_eq⟩ := hnonPure h1f
              exact stepCheck_elemWrite_sound hwf hok₀ hρ₀ hroles hpub he hρ hinst_eq (hew_eq i δ h5) hsat hsafe hval hsteps hkn hWext hokU h5 hfit hff_kept
            · cases hsc
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            -- Branch 5b: Direct call to a `ConfinedClosure` factory
            by_cases h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true
            · simp only [h5b, ↓reduceIte] at hsc; cases hsc
              exact stepCheck_modClosure_sound hok₀ hρ hsat hlen' hval hsteps hWext hokU h5b hff_kept
            have h5bf : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = false :=
              Bool.eq_false_iff.mpr h5b
            simp only [h5bf, Bool.false_eq_true, ↓reduceIte] at hsc
            -- Branch 5c: Direct call to a verified fresh-capture local closure
            cases h5c : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression with
            | some pair =>
              obtain ⟨idx, capSlots⟩ := pair
              rw [h5c] at hsc; simp only [Option.isSome_some, ↓reduceIte] at hsc; cases hsc
              have hfc_ne : freshCodes ≠ [] := by
                intro hemp; subst hemp
                cases hx : node.expression with
                | invoke fn _ _ =>
                  rw [hx] at h5c
                  cases fn with
                  | var _ =>
                    simp only [matchFreshClosureCall] at h5c
                    split at h5c
                    · cases h5c
                    · obtain ⟨⟨_, _, _⟩, _, hfind⟩ := List.exists_of_findSome?_eq_some h5c
                      split at hfind <;> simp at hfind
                  | _ => simp [matchFreshClosureCall] at h5c
                | _ => rw [hx] at h5c; simp [matchFreshClosureCall] at h5c
              have hρm_eq := hρm_full hfc_ne
              exact stepCheck_freshClosure_sound hfc_sound hfc_at (fun _ => hsW) howned (hρm_eq ▸ he) hρ hsat hsafe hval hsteps hkn hWext hokU h5c hff_kept
            | none =>
              rw [h5c] at hsc; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsc
              -- Branch 6: Call with checked derivation `deriv`
              cases hd : deriv with
              | none => rw [hd] at hsc; cases hsc
              | some d =>
                rw [hd] at hsc; dsimp only at hsc
                cases hdc_ops : (LocalConfinement.derivChecked G images codes sums c node stepK d &&
                    ExpressionEffects.selectedOperands d && (ProgramCertificates.claim d).type == c.type) with
                | false => rw [ite_eq_right (by simp [hdc_ops])] at hsc; cases hsc
                | true =>
                  rw [ite_eq_left hdc_ops] at hsc
                  simp only [Bool.and_eq_true] at hdc_ops
                  cases heff : ExpressionEffects.selectedEffect d with
                  | none => rw [heff] at hsc; cases hsc
                  | some eff =>
                    rw [heff] at hsc; dsimp only at hsc
                    cases hcf : callFitsSpec spec pub inWidth needExc (tbl.at l) (isInertSlot G c.context stepK extraInert) node.expression eff with
                    | false => rw [ite_eq_right (by simp [hcf])] at hsc; cases hsc
                    | true =>
                      rw [ite_eq_left hcf] at hsc
                      cases hsc
                      exact stepCheck_call_sound hwf hcodes hsums hok₀ hρ₀ hroles hpub hce (fun _ => hsW) howned hpf he hρ hkS hρm_inert (hnonPure h1f).1 hsat
                        href hval hsteps hkn hWext hadmU hokU hdc_ops.1.1 hdc_ops.1.2 heff hcf hff_kept
    refine ⟨.inr hpost_core.holds, fun hret => ⟨hpost_core.holds, fun hfr => ?_, fun hfo => ?_, fun hfaf => ?_⟩, fun t pushed hmem => ?_⟩
    · rw [hret] at hretOk
      simp only [Bool.and_eq_true, hfr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hpost_core.freshArr 0 hretOk.1.1
    · rw [hret] at hretOk
      simp only [Bool.and_eq_true, hfo, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hpost_core.freshObjExact 0 hretOk.1.2
    · rw [hret] at hretOk
      simp only [Bool.and_eq_true, hfaf, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hpost_core.freshArrFields 0 hretOk.2
    · have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
      have hroots : RootsOk U (push v ρ) := fun j => match j with
        | 0 => hvref
        | j + 1 => RefsOk_mono hWext (RefsOk_trunc hmU (hρ j))
      refine .inr ⟨specAt_edge hedge hwf hok₀ hρ₀ hroots hpost_core.holds hlen'
        hpost_core.links hpost_core.freshSpines hpost_core.freshArr hpost_core.freshArrNull hpost_core.freshObj
        hpost_core.freshObjExact hpost_core.freshArrFields hpost_core.freshObjArr
        hpost_core.freshView hpost_core.freshViewCells
        hpost_core.orFresh hpost_core.orFreshCell
        hpost_core.modOwned hpost_core.modOwnedArr hpost_core.modOwnedView
        hpost_core.modNested hpost_core.modLazy hpost_core.modClosure
        hpost_core.modGetFn (isInertPost_sound hρm_inert hval_lt (fun hin => hT_inert hT hin) hsteps)
        hpost_core.purePrefix hpost_core.spinesExtendPrefix
        hpost_core.linkOrInert hpost_core.freshFields, ?_⟩
      by_cases hfc_e : freshCodes = []
      · subst hfc_e; exact freshClosuresAt_empty G _ W₀ _ _ _
      · have hρm_eq := hρm_full hfc_e
        exact freshClosures_edge_ok hedge
          (stepCheck_freshClosures_ok hsc hcodes hsums he₀ (hρm_eq ▸ he) (hρm_eq ▸ hkS) hρm_inert hsat hfc_at href hval hsteps hkn)

/-- **Single-node soundness on normal return / normal exit (full)**: supports
`ConfinedEntry.HoldsAlways`, local `owned` cells, verified `freshCodes` closures,
and `throwOnly` dead-to-return tracking (`SpecAtFull`). -/
theorem checkNode_sound_normal_full {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hpf : useThrowOnly = true → PlainFreshAt s.W tbl l ρ s.h)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ j, j < c.context.length → extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none) :
    ((useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    (node.continuation = .ret → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
      (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v) ∧
      (freshArrFields = true → FreshArrFieldsAt ε.heap.length h' v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label
        (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' :=
  checkNode_sound_normal_full_gen hchk hwf hcodes hfc_sound hsums hok₀ hρ₀ hroles hpub hce hsW he₀ howned hpf
    he hρ hkS (isInertSlot_sound he hkS hextra)
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) hsatFull
    (fun hT hin => inert_fields_view (LocalConfinement.inertTy_sound hin hT))
    hsafe href hval hsteps hkn

/-- **Single-node soundness on normal return / normal exit (generalized for masked typing)**. -/
theorem checkNode_sound_normal_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v) ∧
      (freshArrFields = true → FreshArrFieldsAt ε.heap.length h' v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨hh, hret, hexits⟩ := checkNode_sound_normal_full_gen (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert)
    hchk hwf hcodes (fun _ h => by cases h) hsums hok₀ hρ₀ hroles trivial
    (ConfinedEntry.holdsAlways_empty _ _ _) hsW (fun h => absurd rfl h) (fun _ h => by cases h) (fun h => by cases h)
    he hρ hkS hρm_inert hval_lt hscoped hnonPure hreadField (fun h => absurd rfl h) hff_eq
    (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hT_inert hsafe href hval hsteps hkn
  refine ⟨hh.resolve_left (fun h => by cases h.1), fun hr => ⟨(hret hr).2.1, (hret hr).2.2.1, (hret hr).2.2.2⟩, fun t pushed hm => ?_⟩
  exact ((hexits t pushed hm).resolve_left (fun h => by cases h.1)).1

/-- **Single-node soundness on normal return / normal exit** (standard wrapper
for callers with default `ce = {}`, `owned = []`, `freshCodes = []`, `useThrowOnly = false`). -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨hh, hret, hexits⟩ := checkNode_sound_normal_full (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (freshObj := false)
    hchk hwf hcodes (fun _ h => by cases h) hsums hok₀ hρ₀ hroles hpub
    (ConfinedEntry.holdsAlways_empty _ _ _) hsW (fun h => absurd rfl h) (fun _ h => by cases h) (fun h => by cases h)
    he hρ hkS (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hsafe href hval hsteps hkn (fun _ _ h => by cases h)
  refine ⟨hh.resolve_left (fun h => by cases h.1), fun hr hf => (hret hr).2.1 hf, fun t pushed hm => ?_⟩
  exact ((hexits t pushed hm).resolve_left (fun h => by cases h.1)).1

private theorem mapM_handler_slots_eq {m : Mapping} {e : Tm} {ρ : Env} :
    ∀ {cs cs' : List (Option Nat)},
    cs.mapM (fun ou => match ou with
      | none => some none
      | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) = some cs' →
    cs.length = cs'.length ∧
    ∀ (ci : Nat),
      match cs[ci]?, cs'[ci]? with
      | some (some u), some (some u') => mapEnv m (push e ρ) u = ρ u'
      | some none, some none => True
      | none, none => True
      | _, _ => False
  | [], cs', h => by simp at h; subst h; exact ⟨rfl, fun ci => by simp⟩
  | ou :: rest, cs', h => by
    simp only [List.mapM_cons] at h
    cases ou with
    | none =>
      simp only [Bind.bind, Option.bind_some] at h
      cases hrest : rest.mapM (fun ou => match ou with
        | none => some none
        | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) with
      | none => rw [hrest] at h; cases h
      | some rest' =>
        rw [hrest] at h
        simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hci⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hrest
        refine ⟨by simp [hlen], fun ci => ?_⟩
        cases ci with
        | zero => trivial
        | succ ci' => simpa using hci ci'
    | some u =>
      cases hs : PointClaims.slot m u with
      | zero => simp [hs] at h
      | succ k =>
        simp only [hs, Bind.bind, Option.bind_some] at h
        cases hrest : rest.mapM (fun ou => match ou with
          | none => some none
          | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) with
        | none => rw [hrest] at h; cases h
        | some rest' =>
          rw [hrest] at h
          simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hci⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hrest
          refine ⟨by simp [hlen], fun ci => ?_⟩
          cases ci with
          | zero => simp [mapEnv, hs, push]
          | succ ci' => simpa using hci ci'

/-- **Single-node soundness on exceptional exit (full, generalized for masked typing)**:
supports `throwOnly` dead-to-return handlers, `FreshClosuresAt` propagation, and masked typing `ρm` / `T`. -/
theorem checkNode_sound_handler_full_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ (node.handler.isSome = true ∧ !(useThrowOnly && !onThrow && match node.handler with | some t => (tbl.at t.label).throwOnly | none => false))) →
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  unfold checkNode at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead hchk
    obtain ⟨⟨huse, hot_f⟩, _⟩ := hdead
    refine ⟨fun h => ?_, fun t ht => ?_⟩
    · rcases h with hot_t | ⟨hsome, hnd⟩
      · rw [hot_f] at hot_t; cases hot_t
      · cases hh : node.handler with
        | none => rw [hh] at hsome; cases hsome
        | some t =>
          rw [hh] at hchk hnd
          simp [huse, hot_f, hchk.2] at hnd
    · rw [ht] at hchk
      exact .inl ⟨huse, hot_f, hchk.2⟩
  rw [ite_eq_right hdead] at hchk
  rcases hsatFull with ⟨huse, hot_f, hto_t⟩ | ⟨hsat, hfc_at⟩
  · exfalso; simp [huse, hot_f, hto_t] at hdead
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  split at hchk
  · cases hchk
  · rename_i post hsc'
    have hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys useThrowOnly extraInert = some post := by
      cases node.handler <;> exact hsc'
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, _⟩, hhandOk⟩ := hchk
    let excSpinesOk : Bool :=
      ((Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) ||
       isPureThrow c.context.length node.expression ||
       isFreshCellWrite c.context.length spec (tbl.at l) node.expression ||
       (ExpressionEffects.denseWriteSlot G c.context stepK node.expression).isSome ||
       (ExpressionEffects.fieldWriteStep G c.context node.expression).isSome ||
       (ExpressionEffects.elemWriteStep G c.context node.expression).isSome ||
       (!isModClosureCall c.context.length spec needExc (tbl.at l) node.expression &&
        (matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression).isNone &&
        (fun dr => match dr with
        | some d =>
          match ExpressionEffects.selectedEffect d with
          | some eff => stepSpinesWithin eff.schema.exceptional.frame []
          | none => false
        | none => false) deriv))
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
    obtain ⟨mU, hmU, U, hWext, _, hokU, _⟩ := safe_steps_world hkn s.adm s.ok hsteps hsafe
    have hholds_exc : needExc = true →
        spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
        (excSpinesOk = true →
          (∀ j ∈ (tbl.at l).freshArr, FreshRegionAt ε.heap.length h' (ρ j)) ∧
          (∀ j ∈ (tbl.at l).freshArrNull, FreshArrOrInert ε.heap.length h' (ρ j))) := by
      intro hneed
      unfold stepCheck at hsc
      dsimp only at hsc
      have hse_nil : stepSpinesExtend [] = true := rfl
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          LocalConfinement.inspect_instantiate_vals (d := 0) h1.1 (by simpa using h1.2) hval_lt
        have hpref := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
        exact ⟨EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm), fun _ =>
          ⟨fun j hj => freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil (hsat.freshArr j hj),
           fun j hj => (hsat.freshArrNull j hj).of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil⟩⟩
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at h1b hsteps
          simp only [isPureThrow, Bool.and_eq_true] at h1b
          simp only [instantiate] at hsteps
          have hinst : Purity.inspectTerm (instantiate 0 ρ a) = true :=
            LocalConfinement.inspect_instantiate_vals (d := 0) h1b.1 (by simpa using h1b.2) hval_lt
          have hpref := throw_inspect_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
          have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
          exact ⟨EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm), fun _ =>
            ⟨fun j hj => freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil (hsat.freshArr j hj),
             fun j hj => (hsat.freshArrNull j hj).of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil⟩⟩
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · cases hex : node.expression with
        | writeAt k0 e1 e2 =>
          cases e1 with
          | var ci =>
            cases e2 with
            | var ui =>
              rw [hex] at h2 hsteps
              simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.any_eq_true] at h2
              obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, _⟩ := h2
              subst hcieq
              obtain ⟨-, loc, _, hlk, -, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
              simp only [instantiate] at hsteps
              exact False.elim (writeCell_no_raises (hval_lt ci' hclt) (hval_lt ui hult) hlk hsteps hraise)
            | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
          | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
        | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      have hinst_eq := hnonPure h1f h1bf
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_eq.symm ▸ hsafe)
        have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
        rw [heq]; exact ⟨hsat.holds, fun _ => ⟨hsat.freshArr, hsat.freshArrNull⟩⟩
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_eq.symm ▸ hsafe)
          have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
          rw [heq]; exact ⟨hsat.holds, fun _ => ⟨hsat.freshArr, hsat.freshArrNull⟩⟩
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_eq.symm ▸ hsafe)
            have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
            rw [heq]; exact ⟨hsat.holds, fun _ => ⟨hsat.freshArr, hsat.freshArrNull⟩⟩
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            have h5bf : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = false := by
              rw [hneed]
              cases node.expression with
              | invoke fn _ _ => cases fn with | var _ => simp [isModClosureCall] | _ => rfl
              | _ => rfl
            simp only [h5bf, Bool.false_eq_true, ↓reduceIte] at hsc
            have h5cf : (matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression).isSome = false := by
              rw [hneed]
              cases node.expression with
              | invoke fn _ _ => cases fn with | var _ => simp [matchFreshClosureCall] | _ => rfl
              | _ => rfl
            simp only [h5cf, Bool.false_eq_true, ↓reduceIte] at hsc
            cases hd : deriv with
            | none => rw [hd] at hsc; cases hsc
            | some d =>
              rw [hd] at hsc; dsimp only at hsc
              split at hsc
              · rename_i hdc_ops
                simp only [Bool.and_eq_true] at hdc_ops
                cases heff : ExpressionEffects.selectedEffect d with
                | none => rw [heff] at hsc; cases hsc
                | some eff =>
                  rw [heff] at hsc; dsimp only at hsc
                  split at hsc
                  · rename_i hcf
                    have hspe := call_deriv_safePostExc hdc_ops.1.1 hdc_ops.1.2 heff hcodes hsums he hkS (hinst_eq.symm ▸ href)
                    rw [hinst_eq] at hspe
                    have hce := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.exceptional.frame σ s.h h' :=
                      CallEffects.Effect.callExc_exitFrame hce
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true, hneed, Bool.not_true,
                      Bool.false_or] at hcf
                    have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hroles hpub hwf hsat
                      (fun p sl hsl => callPosSlot_sound hsl)
                    refine ⟨stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
                      (fun p sl hsl => callPosSlot_sound hsl) hsat.freshObj
                      (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
                      hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hcf.2, fun hexsp => ?_⟩
                    have hsw : stepSpinesWithin eff.schema.exceptional.frame [] = true := by
                      simpa only [excSpinesOk, h1f, h1bf, h2f, h3, h4, h5, h5bf, Option.isSome_eq_false_iff.mp h5cf,
                        hd, heff, Option.isSome_none, Option.isNone_none, Bool.false_or, Bool.not_false, Bool.true_and] using hexsp
                    exact ⟨fun j hj => freshRegionAt_of_stepSpinesWithin hsw hsat.len s.ok hσ_ok hpost (fun _ h => by cases h) (hsat.freshArr j hj),
                      fun j hj => (hsat.freshArrNull j hj).of_stepSpinesWithin hsw hsat.len s.ok hσ_ok hpost (fun _ h => by cases h)⟩
                  · cases hsc
              · cases hsc
    refine ⟨fun h => (hholds_exc (by
      rcases h with hot | ⟨hs, hnd⟩
      · simp [needExc, hot]
      · simp [needExc, handDead, hs, hnd])).1, fun t ht => ?_⟩
    by_cases hhd : handDead = true
    · simp only [handDead, ht, Bool.and_eq_true, Bool.not_eq_true'] at hhd
      exact .inl ⟨hhd.1.1, hhd.1.2, hhd.2⟩
    have hhdf : handDead = false := Bool.eq_false_iff.mpr hhd
    have hexc_pair := hholds_exc (by simp [needExc, ht, hhdf])
    have hh' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := hexc_pair.1
    have hhdf' : ¬((useThrowOnly = true ∧ (!onThrow) = true) ∧ (tbl.at t.label).throwOnly = true) := by
      simpa [handDead, ht, Bool.and_eq_true] using hhd
    rw [ht] at hhandOk
    dsimp only at hhandOk
    rw [ite_eq_right hhdf'] at hhandOk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hhandOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfs, hfa_fan⟩, hfaf⟩, hfoa⟩, hfvc⟩, hof⟩, hofc⟩, hma⟩, hml⟩, hlinks⟩, hfo⟩, hfoe⟩, hfv⟩, hmo⟩, hmv⟩, hmn⟩, hmc⟩, hmg⟩, hfc⟩, hpp⟩, hsep⟩, hli⟩, hff⟩ := hhandOk
    have hfa_fan' : (∀ j ∈ (tbl.at t.label).freshArr, FreshRegionAt ε.heap.length h' (mapEnv t.mapping (push e ρ) j)) ∧
        (∀ j ∈ (tbl.at t.label).freshArrNull, FreshArrOrInert ε.heap.length h' (mapEnv t.mapping (push e ρ) j)) := by
      have hsplit : ∀ {P : Prop} [Decidable P] {a b : Bool}, (if P then a else b) = true → (P ∧ a = true) ∨ (¬P ∧ b = true) := by
        intro P _ a b h; by_cases hp : P
        · rw [ite_eq_left hp] at h; exact .inl ⟨hp, h⟩
        · rw [ite_eq_right hp] at h; exact .inr ⟨hp, h⟩
      rcases hsplit hfa_fan with ⟨hp, hfa_t⟩ | ⟨_, hfa_f⟩
      · have hexsp : excSpinesOk = true := by
          have hp2 := hp.2
          dsimp only [excSpinesOk, needExc, handDead]
          rw [ht]
          exact hp2
        obtain ⟨hfa_pre, hfan_pre⟩ := hexc_pair.2 hexsp
        simp only [Bool.and_eq_true, List.all_eq_true] at hfa_t
        obtain ⟨hfa_h, hfan_h⟩ := hfa_t
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have h1 := hfa_h j hj
          cases hs : PointClaims.slot t.mapping j with
          | zero => rw [hs] at h1; cases h1
          | succ j₀ =>
            rw [hs] at h1
            simpa [mapEnv, hs, push] using hfa_pre j₀ (List.contains_iff_mem.mp h1)
        · have h1 := hfan_h j hj
          cases hs : PointClaims.slot t.mapping j with
          | zero => rw [hs] at h1; cases h1
          | succ j₀ =>
            rw [hs] at h1
            rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
            · simpa [mapEnv, hs, push] using hfan_pre j₀ (List.contains_iff_mem.mp h1a)
            · exact .inl (by simpa [mapEnv, hs, push] using hfa_pre j₀ (List.contains_iff_mem.mp h1b))
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at hfa_f
        exact ⟨(fun j hj => by rw [hfa_f.1] at hj; cases hj), (fun j hj => by rw [hfa_f.2] at hj; cases hj)⟩
    refine .inr ⟨⟨hh', hlen', ?_, (fun j hj => by rw [hfs] at hj; cases hj),
      hfa_fan'.1, hfa_fan'.2, ?_, ?_,
      (fun j hj => by rw [hfaf] at hj; cases hj),
      (fun j hj => by rw [hfoa] at hj; cases hj), ?_,
      (fun p hp => by rw [hfvc] at hp; cases hp),
      (fun p hp => by rw [hof] at hp; cases hp),
      (fun p hp => by rw [hofc] at hp; cases hp),
      ?_, (fun j hj => by rw [hma] at hj; cases hj), ?_, ?_,
      (fun j hj => by rw [hml] at hj; cases hj), ?_, ?_,
      (fun h => by simp [h] at hpp), (fun h => by simp [h] at hsep), ?_, ?_⟩, ?_⟩
    · intro p hp
      have h1 := hlinks p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j =>
        rw [hs] at h1
        have hmem := List.contains_iff_mem.mp h1
        simpa [mapEnv, hs, push] using hsat.links (j, p.2) hmem
    · intro j hj
      have h1 := hfo j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        rcases Bool.or_eq_true_iff.mp h1 with hfom | hinm
        · simpa [mapEnv, hs, push] using hsat.freshObj j₀ (List.contains_iff_mem.mp hfom)
        · exact .inr (by simpa [mapEnv, hs, push] using hρm_inert j₀ hinm)
    · intro j hj
      have h1 := hfoe j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.freshObjExact j₀ (List.contains_iff_mem.mp h1)
    · intro p hp u hu
      obtain ⟨hpnil, h1'⟩ := hfv p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1'; cases h1'
      | succ j =>
        rw [hs] at h1'
        simp only [hpnil, HeapKnowledge.readPath, Option.some.injEq, mapEnv, hs, push] at hu
        subst hu
        rcases Bool.or_eq_true_iff.mp h1' with hfvm | hinm
        · exact (hsat.freshView (j, []) (List.contains_iff_mem.mp hfvm) (ρ j) rfl).of_ext hmU hWext s.ok hokU (hρ j)
        · exact .inr (hρm_inert j hinm)
    · intro j hj
      have h1 := hmo j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modOwned j₀ (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hmv j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using (hsat.modOwnedView j₀ (List.contains_iff_mem.mp h1)).of_ext hsat.len hmU hWext s.ok hokU (hρ j₀)
    · intro j hj
      have h1 := hmn j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modNested j₀ (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hmc j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modClosure j₀ (List.contains_iff_mem.mp h1)
    · intro p hp
      have h1 := hmg p hp
      cases hs1 : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs1] at h1; cases h1
      | succ k₁ =>
        cases hs2 : PointClaims.slot t.mapping p.2 with
        | zero => rw [hs1, hs2] at h1; cases h1
        | succ k₂ =>
          rw [hs1, hs2] at h1
          simpa [mapEnv, hs1, hs2, push] using hsat.modGetFn (k₁, k₂) (List.contains_iff_mem.mp h1)
    · intro p hp
      have h1 := hli p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
        simp only [mapEnv, hs, push]
        rcases h1 with (h1a | h1b) | h1c
        · exact hsat.linkOrInert (j₀, p.2) h1a
        · have hrp := hsat.links (j₀, p.2, []) h1b
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
          exact .inl hrp.symm
        · exact .inr (hρm_inert j₀ h1c)
    · intro p hp
      have h1 := hff p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simp only [mapEnv, hs, push]
        rcases Bool.or_eq_true_iff.mp h1 with hff_k | hinm
        · obtain ⟨hm_ff, hk_ff⟩ := Bool.and_eq_true_iff.mp hff_k
          exact keptFF_of_steps he hsafe hsteps hkn (hff_eq j₀ p.2 hk_ff)
            (hsat.freshFields (j₀, p.2) (List.contains_iff_mem.mp hm_ff)) hk_ff
        · exact fieldFresh_of_fields (hρm_inert j₀ hinm).1
    · intro p hp ce' hce'
      have h1 := hfc p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        dsimp only at h1
        split at h1
        · rename_i cs' hm_cs'
          have hm_cs : p.2.2.mapM (fun ou => match ou with
            | none => some none
            | some u => match PointClaims.slot t.mapping u with | 0 => none | u' + 1 => some (some u')) = some cs' :=
            Eq.trans (congrArg (p.2.2.mapM ·) (funext fun ou => by
              cases ou with
              | none => rfl
              | some u => cases PointClaims.slot t.mapping u <;> rfl)) hm_cs'
          obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ :=
            hfc_at (j₀, p.2.1, cs') (List.contains_iff_mem.mp h1) ce' hce'
          obtain ⟨hlen_cs, hci_eq⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hm_cs
          refine ⟨fs, oid, comp, caps, by simpa [mapEnv, hs, push] using heq, hclen, hlen_cs.trans hopt_len, hvals, ?_, hfr⟩
          intro ci hci
          have hb := hbind ci hci
          have hpair := hci_eq ci
          cases hp1 : p.2.2[ci]? with
          | none =>
            rw [hp1] at hpair
            cases hp2 : cs'[ci]? with
            | none => rw [hp2] at hb; exact False.elim hb
            | some _ => rw [hp2] at hpair; exact False.elim hpair
          | some ou =>
            rw [hp1] at hpair
            cases hp2 : cs'[ci]? with
            | none => rw [hp2] at hb; exact False.elim hb
            | some ou' =>
              rw [hp2] at hb hpair
              cases ou <;> cases ou'
              · exact hb
              · exact False.elim hpair
              · exact False.elim hpair
              · simp only at hb hpair ⊢; rw [hpair]; exact hb
        · cases h1

/-- **Single-node soundness on exceptional exit (full)**: supports `throwOnly`
dead-to-return handlers and `FreshClosuresAt` propagation. -/
theorem checkNode_sound_handler_full {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys freshObj freshArrFields extraInert = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n)
    (hextra : ∀ j, j < c.context.length → extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none) :
    ((onThrow = true ∨ (node.handler.isSome = true ∧ !(useThrowOnly && !onThrow && match node.handler with | some t => (tbl.at t.label).throwOnly | none => false))) →
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_full_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles hpub he hρ hkS
    (isInertSlot_sound he hkS hextra)
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ => rfl) (fun _ _ _ => rfl) hsatFull hsafe href hraise hsteps hkn

/-- **Single-node soundness on exceptional exit (generalized for masked typing)**. -/
theorem checkNode_sound_handler_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  obtain ⟨hh, hhand⟩ := checkNode_sound_handler_full_gen (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert)
    hchk hwf hcodes hsums hok₀ hρ₀ hroles trivial he hρ hkS hρm_inert hval_lt hnonPure hff_eq
    (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hsafe href hraise hsteps hkn
  refine ⟨fun h => hh (h.imp id fun hs => ⟨hs, rfl⟩), fun t ht => ?_⟩
  exact ((hhand t ht).resolve_left (fun h => by cases h.1)).1

/-- **Single-node soundness on exceptional exit** (standard wrapper for callers
with default `ce = {}`, `owned = []`, `freshCodes = []`, `useThrowOnly = false`). -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  obtain ⟨hh, hhand⟩ := checkNode_sound_handler_full (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (freshObj := false)
    hchk hwf hcodes hsums hok₀ hρ₀ hroles hpub he hρ hkS (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩)
    hsafe href hraise hsteps hkn (fun _ _ h => by cases h)
  refine ⟨fun h => hh (h.imp id fun hs => ⟨hs, rfl⟩), fun t ht => ?_⟩
  exact ((hhand t ht).resolve_left (fun h => by cases h.1)).1

/-- Soundness of `checkNode` on normal return / normal exit with an optional
externally verified caller-slot `extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_normal_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : extraSpec = none →
      (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : extraSpec = none → ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (WorldPreds.ofWorld s.W) ρ s.h h') :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v) ∧
      (freshArrFields = true → FreshArrFieldsAt ε.heap.length h' v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_normal_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles hsW he hρ hkS hρm_inert
      hval_lt hscoped (hnonPure hes) (hreadField hes) hff_eq hsat hT_inert hsafe href hval hsteps hkn
  | some csp =>
    rw [hes] at hchk
    have hc_holds := hextra csp hes
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec none 0 (onThrow || node.handler.isSome) (tbl.at l) (isInertSlot G c.context stepK extraInert) csp with
    | false => simp [hfits] at hchk
    | true =>
      simp only [hfits, ↓reduceIte, Bool.and_eq_true] at hchk
      obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
      simp only [extraFitsSpec, Bool.and_eq_true, Bool.not_eq_true'] at hfits
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hwfR⟩, hcov⟩, hkeeps⟩ := hfits
      have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hc_holds.1
      have hsub : ∀ p x, slotSub (tbl.at l) some p = some x → ε.env x = ρ p := by
        intro p x hs
        simp only [slotSub, Option.bind_some, Option.map_eq_some_iff] at hs
        obtain ⟨⟨s', x', q'⟩, hfind, rfl⟩ := hs
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
        obtain ⟨rfl, rfl⟩ := hpred
        have hrp := hsat.links (s', x', []) (List.mem_of_find?_eq_some hfind)
        simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
        exact hrp
      have hmod := rolesPreserved_isConfined hok₀ hroles
      have hfld := rolesPreserved_isFieldLoc hok₀ hroles
      have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
        refine spec_compose_spec (wp₂ := WorldPreds.ofWorld s.W) (pub := none) (inWidth := 0) (purePref := false) hok₀ hρ₀ s.ok hroles trivial (fun m hm => ⟨hmod m hm, hfld m hm⟩) hsat.spinesExtendPrefix (fun h => by cases h) hwf hwfR hcov hkeeps hsat.holds hc_holds.1 fun m hmlt u hu => ?_
        obtain ⟨w, hw, hch⟩ := hc_holds.2 m u hu
        have hle1 := rewriteSpecWith_bnd_le (slotOf := some) (isInertPos := isInertSlot G c.context stepK extraInert) (csp := csp) s.pos s.adm hok₀ s.ok hroles hmod hρ
          (fun _ _ hs => by cases hs; rfl) hρm_inert hsat.freshArr hsat.freshArrNull hsat.freshObj hsat.freshView hsat.freshViewCells
          hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hsat.freshFields hmlt
        have hle1w := widenNonSpineSpec_bnd_le (wp := WorldPreds.ofWorld s.W)
          (allowAllFields := fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
          (allowFields := specAllowsFields spec)
          (allowViews := specAllowsViews spec)
          (csp := rewriteSpecWith (tbl.at l) some csp (isInertSlot G c.context stepK extraInert)) s.ok hρ (fun _ => rfl) (Nat.lt_of_lt_of_le hmlt hsat.holds.1)
        have hle2 : ((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteSpecWith (tbl.at l) some csp (isInertSlot G c.context stepK extraInert))).bnd (WorldPreds.ofWorld s.W) ρ s.h m).le
            (((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteSpecWith (tbl.at l) some csp (isInertSlot G c.context stepK extraInert))).renameM
              (if csp.dflt == .keep then slotSubOrInert (tbl.at l) some else slotSub (tbl.at l) some)).bnd (WorldPreds.ofWorld s.W) ε.env s.h m) = true := by
          by_cases hd : csp.dflt == .keep
          · simp only [hd, ↓reduceIte]
            have hsub_oi : ∀ p x, slotSubOrInert (tbl.at l) some p = some x →
                ε.env x = ρ p ∨ (fieldsOf (ρ p) = [] ∧ HeapKnowledge.descriptorSpine (ρ p) = none) := by
              intro p x hs
              simp only [slotSubOrInert, Option.bind_some] at hs
              cases hf1 : (tbl.at l).links.find? (fun e => e.1 == p && e.2.2.isEmpty) with
              | some e =>
                simp only [hf1, Option.map_some, Option.orElse_some, Option.some.injEq] at hs
                subst hs
                have hpred := List.find?_some hf1
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
                obtain ⟨rfl, hnil⟩ := hpred
                have hrp := hsat.links e (List.mem_of_find?_eq_some hf1)
                rw [hnil] at hrp; simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
                exact .inl hrp
              | none =>
                simp only [hf1, Option.map_none, Option.orElse_none, Option.map_eq_some_iff] at hs
                obtain ⟨⟨sl', x'⟩, hf2, rfl⟩ := hs
                have hpred := List.find?_some hf2
                simp only [beq_iff_eq] at hpred; subst hpred
                rcases hsat.linkOrInert (sl', x') (List.mem_of_find?_eq_some hf2) with heq | hin
                · exact .inl heq.symm
                · exact .inr hin
            exact bnd_renameM_orInert_le
              (spec := widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
                (specAllowsFields spec) (specAllowsViews spec)
                (rewriteSpecWith (tbl.at l) some csp (isInertSlot G c.context stepK extraInert)))
              hsub_oi (beq_iff_eq.mp hd) s.h m
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact EffectSpec.bnd_renameM_le (wp := WorldPreds.ofWorld s.W) hsub _ s.h m
        exact ⟨w, hw, hch.mono (change_le_trans_local (change_le_trans_local hle1 hle1w) hle2)⟩
      refine ⟨hholds', fun hret => ⟨fun hfr => ?_, fun hfo => ?_, fun hfaf => ?_⟩, fun t pushed hmem => ?_⟩
      · rw [hret] at hretOk; simp [hfr] at hretOk
      · rw [hret] at hretOk; simp [hfo, SpecNode.shift] at hretOk
      · rw [hret] at hretOk; simp [hfaf] at hretOk
      · have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
        obtain ⟨mU, hmU, U, hWext, _, hokU, hvU, hT⟩ := safe_steps_val hkn s.adm s.ok hsteps hsafe hval
        have hroots' : RootsOk U (push v ρ) := fun i => by
          cases i with
          | zero => exact hvU
          | succ j => exact RefsOk_mono hWext (RefsOk_trunc hmU (hρ j))
        exact specAt_edge hedge hwf hok₀ hρ₀ hroots' hholds' hlen'
          (shift_links_ok hsat.links)
          (shift_freshSpines_ok hsat.freshSpines)
          (fun _ hj => by cases hj)
          (fun _ hj => by cases hj)
          (shift_freshObj_ok hsat.freshObj)
          (shift_freshObjExact_ok hsat.freshObjExact)
          (fun _ hj => by cases hj)
          (fun _ hj => by cases hj)
          (shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView)
          (fun _ hp => by cases hp)
          (fun _ hp => by cases hp)
          (fun _ hp => by cases hp)
          (shift_modOwned_ok hsat.modOwned)
          (fun _ hj => by cases hj)
          (shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView)
          (shift_modNested_ok hsat.modNested)
          (fun _ hj => by cases hj)
          (shift_modClosure_ok hsat.modClosure)
          (shift_modGetFn_ok hsat.modGetFn)
          (isInertPost_sound hρm_inert hval_lt (fun hin => hT_inert hT hin) hsteps)
          (fun h => by cases h)
          (fun h => by cases h)
          (shift_linkOrInert_ok hsat.linkOrInert)
          (fun p hp => by
            obtain ⟨⟨j₀, f₀⟩, hfm, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hm, hk⟩ := List.mem_filter.mp hfm
            simpa [push] using keptFF_of_steps he hsafe hsteps hkn (hff_eq j₀ f₀ hk) (hsat.freshFields (j₀, f₀) hm) hk)

/-- Soundness of `checkNode` on normal return / normal exit with an optional
externally verified caller-slot `extraSpec` (e.g. a polymorphic call site's
`resultSpec`). -/
theorem checkNode_sound_normal_extra {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hsW : ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (WorldPreds.ofWorld s.W) ρ s.h h') :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨h1, h2, h3⟩ := checkNode_sound_normal_extra_gen (freshObj := false) (freshArrFields := false) (extraInert := fun _ => false) hchk hwf hcodes hsums hok₀ hρ₀ hroles hsW he hρ hkS
    (isInertSlot_sound he hkS (fun _ _ h => by cases h))
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hsat
    (fun hT hin => inert_fields_view (LocalConfinement.inertTy_sound hin hT))
    hsafe href hval hsteps hkn hextra
  exact ⟨h1, fun hr hf => (h2 hr).1 hf, h3⟩

/-- Soundness of `checkNode` on throw / handler exit with an optional
`extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_handler_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj freshArrFields : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {extraInert : Nat → Bool}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec (freshObj := freshObj) (freshArrFields := freshArrFields) (extraInert := extraInert) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hρm_inert : ∀ j, isInertSlot G c.context stepK extraInert j = true →
      fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : extraSpec = none →
      (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hff_eq : ∀ j f, (HeapExpressionRules.stableFirst G c.context j f || ArgumentRegionFresh.nullishSlot G c.context j) = true → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_handler_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS hρm_inert
      hval_lt (hnonPure hes) hff_eq hsat hsafe href hraise hsteps hkn
  | some csp =>
    rw [hes] at hchk
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec none 0 (onThrow || node.handler.isSome) (tbl.at l) (isInertSlot G c.context stepK extraInert) csp with
    | false => simp [hfits] at hchk
    | true =>
      simp only [extraFitsSpec, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hfits
      obtain ⟨hon, hhn⟩ := hfits.1.1.1.1.1
      refine ⟨fun h => ?_, fun t ht => by simp [ht] at hhn⟩
      rcases h with h1 | h2
      · rw [h1] at hon; cases hon
      · rw [h2] at hhn; cases hhn

/-- Soundness of `checkNode` on throw / handler exit with an optional
`extraSpec`: when `extraSpec = some csp`, `extraFitsSpec` requires `!needExc`,
so neither `onThrow` nor a handler can be present. -/
theorem checkNode_sound_handler_extra {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_extra_gen (freshObj := false) (extraInert := fun _ => false) hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
    (isInertSlot_sound he hkS (fun _ _ h => by cases h))
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hsat hsafe href hraise hsteps hkn

end Check


end Verification.EffectSpecCheck
