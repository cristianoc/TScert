module

public import Verification.Verifier.Programs.HeapExpressionRules.WriteChanges

@[expose] public section

namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-! ## Type-disjoint array spine apartness

Two array objects whose spine contracts are incompatible cannot hold the same
spine location in a well-formed world at sufficient step-index budget: if one
side fixes an invariant (writable) spine contract `S₁` and the other requires
`S₂` (writable or readonly), then any depth-1 spine accepted by `S₁` must be
accepted by `S₂`. When `S₁` accepts a spine whose element contract at some
position is inhabited at depth 0 by a value excluded by `S₂`'s element type at
that position (or whose length exceeds `S₂`'s bound), the two spines differ. -/

/-- A concrete value witnessing that a primitive clause is inhabited at depth 0
in any world, requiring no heap locations. -/
def clauseWitness {α : Type} : PositiveNormalization.Clause α → Option Val
  | .nul => some .nul
  | .undef => some .undef
  | .bool => some .tru
  | .boolLit b => some (if b then .tru else .fls)
  | .num => some (.num 0)
  | .int => some (.num 0)
  | .numLit b => some (.num b)
  | .numIn (b :: _) => some (.num b)
  | .str => some (.str "")
  | .strLit s => some (.str s)
  | .strIn (s :: _) => some (.str s)
  | .bigint => some (.bigint 0)
  | .bigintLit z => some (.bigint z)
  | .symbol => some (.sym 0)
  | .symbolLit s => some (.sym s)
  | _ => none

private theorem clauseWitness_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {v : Val} (hw : clauseWitness c = some v) (W : WorldT 0) :
    clauseSem G c 0 W v := by
  have hinv : c.carriesInvariant = false → builtinInvariant G (builtinValues G) c 0 W v := by
    intro h; unfold builtinInvariant; cases G.builtins <;> simp [h]
  cases c with
  | nul => cases hw; exact ⟨rfl, hinv rfl⟩
  | undef => cases hw; exact ⟨rfl, hinv rfl⟩
  | bool => cases hw; exact ⟨Or.inl rfl, hinv rfl⟩
  | boolLit b => cases hw; exact ⟨rfl, hinv rfl⟩
  | num => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | int => cases hw; exact ⟨⟨0, rfl, by decide⟩, hinv rfl⟩
  | numLit b => cases hw; exact ⟨rfl, hinv rfl⟩
  | numIn bs =>
    cases bs with
    | nil => cases hw
    | cons b bs => cases hw; exact ⟨⟨b, List.mem_cons_self .., rfl⟩, hinv rfl⟩
  | str => cases hw; exact ⟨⟨"", rfl⟩, hinv rfl⟩
  | strLit s => cases hw; exact ⟨rfl, hinv rfl⟩
  | strIn ss =>
    cases ss with
    | nil => cases hw
    | cons s ss => cases hw; exact ⟨⟨s, List.mem_cons_self .., rfl⟩, hinv rfl⟩
  | bigint => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | bigintLit z => cases hw; exact ⟨rfl, hinv rfl⟩
  | symbol => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | symbolLit s => cases hw; exact ⟨rfl, hinv rfl⟩
  | _ => simp [clauseWitness] at hw

/-- Whether `E₁` has a depth-0 primitive witness whose clause has an empty meet
with every clause of `E₂`: then some value meets `E₁` at depth 0 and does not
meet `E₂` at depth 0. -/
@[nospecialize] def elemWitnessExcluded (G : NormalGraph ι) (E₁ E₂ : Ty ι) : Bool :=
  G.plainTy E₁ && G.plainTy E₂ &&
    let ds := expand G E₂
    (expand G E₁).any fun c => (clauseWitness c).isSome && BranchRefinement.meetsNone [c] ds

theorem elemWitnessExcluded_sound {G : NormalGraph ι} {E₁ E₂ : Ty ι}
    (h : elemWitnessExcluded G E₁ E₂ = true) (W : WorldT 0) :
    ∃ v : Val, meaning G E₁ 0 W v ∧ ¬ meaning G E₂ 0 W v := by
  simp only [elemWitnessExcluded, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hp1, hp2⟩, c, hc, hw, hnone⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hw
  refine ⟨v, (expand_sem G E₁ hp1 0 W v).mpr ⟨c, hc, clauseWitness_sound hv W⟩, fun h2 => ?_⟩
  obtain ⟨d, hd, hdv⟩ := (expand_sem G E₂ hp2 0 W v).mp h2
  have hm := (meetLists_row G _ _ _ [c] (expand G E₂) 0 W v).mpr
    ⟨⟨c, List.mem_singleton_self c, clauseWitness_sound hv W⟩, ⟨d, hd, hdv⟩⟩
  rw [BranchRefinement.meetsNone_iff.mp hnone] at hm
  obtain ⟨_, hm, _⟩ := hm
  cases hm

/-- Whether a tuple contract `t` rejects a dense spine of length `len` whose
position `idx < len` carries element contract `E₁` at depth 1. -/
@[nospecialize] def tupleRejectsAt (G : NormalGraph ι) (t : PositiveNormalization.Tuple (Ty ι))
    (idx len : Nat) (E₁ : Ty ι) : Bool :=
  decide (len < t.required.length) ||
    (t.rest.isNone && decide (t.required.length + t.optional.length < len)) ||
    match positionTy t idx with
    | some E₂ => elemWitnessExcluded G E₁ E₂
    | none => false

private theorem tupleRejectsAt_sound {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {idx len : Nat} {E₁ : Ty ι} {W' : WorldT 1} {ls : List (Option Nat)} {l : Nat}
    (hrej : tupleRejectsAt G t idx len E₁ = true) (hlen : ls.length = len)
    (hidx : ls[idx]? = some (some l)) (hl : lookup W' l = some (res (meaning G E₁)))
    (hlist : listT (tupleFams (meaning G) t) 1 W' (.arr ls)) : False := by
  obtain ⟨ls', heq, -, hmin, -, hmax, hreq, hopt, hrest, -⟩ := hlist
  cases heq
  simp only [tupleRejectsAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hrej
  rcases hrej with (hlt | ⟨hrn, hgt⟩) | hpos
  · simp [tupleFams] at hmin; omega
  · have := hmax (by simp [tupleFams, hrn]); simp [tupleFams] at this; omega
  · cases hpt : positionTy t idx with
    | none => rw [hpt] at hpos; cases hpos
    | some E₂ =>
      rw [hpt] at hpos
      have hag : ∀ (j : Nat) (hj : j < 1) (W₀ : WorldT j) (u : Val),
          SlotContract t.readonly (res (meaning G E₁) j hj W₀ u) (meaning G E₂ j W₀ u) := by
        unfold positionTy at hpt
        cases hr : t.required[idx]? with
        | some A =>
          rw [hr] at hpt; cases hpt
          obtain ⟨l', c', hl', hW', hag⟩ := hreq idx (meaning G E₂) (by simp [tupleFams, hr])
          rw [hidx] at hl'; cases hl'; rw [hl] at hW'; cases hW'
          exact hag
        | none =>
          rw [hr] at hpt
          have hge1 : t.required.length ≤ idx := by
            have := List.getElem?_eq_none_iff.mp hr; omega
          cases ho : t.optional[idx - t.required.length]? with
          | some A =>
            rw [ho] at hpt; cases hpt
            have hadd : t.required.length + (idx - t.required.length) = idx := by omega
            obtain ⟨c', hW', hag⟩ := hopt (idx - t.required.length) (meaning G E₂) l
              (by simp [tupleFams, ho]) (by simpa [tupleFams, hadd] using hidx)
            rw [hl] at hW'; cases hW'
            exact hag
          | none =>
            rw [ho] at hpt
            by_cases hge2 : t.required.length + t.optional.length ≤ idx
            · simp only [hge2, ite_true] at hpt
              obtain ⟨E, c', htr, hW', hag⟩ := hrest idx l (by simpa [tupleFams] using hge2) hidx
              simp only [tupleFams, hpt, Option.map_some, Option.some.injEq] at htr
              subst htr; rw [hl] at hW'; cases hW'
              exact hag
            · simp only [hge2, ite_false] at hpt
              cases hpt
      obtain ⟨v₀, hv1, hv2⟩ := elemWitnessExcluded_sound hpos (ofEntries [])
      exact hv2 ((hag 0 Nat.zero_lt_one (ofEntries []) v₀).1 hv1)

/-- Whether every clause of `S₂` rejects a dense spine of length `len` whose
position `idx` has contract `E₁`. -/
@[nospecialize] def spineClausesRejectAt (G : NormalGraph ι) (S₂ : Ty ι)
    (idx len : Nat) (E₁ : Ty ι) : Bool :=
  G.plainTy S₂ && (expand G S₂).all fun
    | .list t ts => (t :: ts).any fun u => tupleRejectsAt G u idx len E₁
    | _ => false

/-- Whether an invariant spine type `S₁` admits a depth-1 dense spine that `S₂`
rejects: then `S₁` cannot imply `S₂` at depth 1. -/
@[nospecialize] def spineRefutes (G : NormalGraph ι) (S₁ S₂ : Ty ι) : Bool :=
  G.plainTy S₁ && G.plainTy S₂ &&
    (expand G S₁).any fun
      | .list t [] =>
        let r := t.required.length
        let m := r + t.optional.length
        (match t.rest with
         | some E₁ => decide (m < maxArrayLength) && spineClausesRejectAt G S₂ m (m + 1) E₁
         | none => false) ||
        (decide (r ≤ maxArrayLength) &&
          (List.range r).any fun idx => match t.required[idx]? with
            | some E₁ => spineClausesRejectAt G S₂ idx r E₁
            | none => false)
      | _ => false

private theorem listT_of_entries {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {Ts : List (Ty ι)} (hmax : Ts.length ≤ maxArrayLength)
    (hreq_len : t.required.length ≤ Ts.length)
    (hrest_len : t.rest = none → Ts.length ≤ t.required.length + t.optional.length)
    (hreq_at : ∀ (i : Nat) (A : Ty ι), t.required[i]? = some A → Ts[i]? = some A)
    (hopt_at : ∀ (i : Nat) (A : Ty ι), t.optional[i]? = some A → i + t.required.length < Ts.length →
      Ts[t.required.length + i]? = some A)
    (hrest_at : ∀ (i : Nat), t.required.length + t.optional.length ≤ i → i < Ts.length →
      ∃ E, t.rest = some E ∧ Ts[i]? = some E) :
    let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
    listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) := by
  intro W'
  have hlu : ∀ (i : Nat) (A : Ty ι), Ts[i]? = some A → lookup W' i = some (res (meaning G A)) := by
    intro i A hi
    simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map, hi,
      Option.map_some, Function.comp_apply]
  have hnod : none ∉ elemSlots 0 Ts.length := by
    intro hmem
    obtain ⟨_, _, h⟩ := List.mem_map.mp hmem
    cases h
  refine ⟨elemSlots 0 Ts.length, rfl, fun j _ => SpinePresence.of_dense hnod j,
    by simpa [tupleFams, elemSlots] using hreq_len,
    by simpa [elemSlots] using hmax,
    fun hr => by
      have htn : t.rest = none := by
        cases htr : t.rest <;> simp [tupleFams, htr] at hr ⊢
      simpa [tupleFams, elemSlots] using hrest_len htn,
    ?_, ?_, ?_, elemSlots_distinct 0 Ts.length⟩
  · intro i A hA
    simp only [tupleFams, List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    have hi : i < Ts.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hA₀).1 hreq_len
    refine ⟨i, res (meaning G A₀), ?_, hlu i A₀ (hreq_at i A₀ hA₀),
      fun _ _ _ _ => SlotContract.refl _ _⟩
    simp [elemSlots_getElem?, hi]
  · intro i A l hA hl
    simp only [tupleFams, List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    simp only [tupleFams, List.length_map, elemSlots_getElem?] at hl
    split at hl
    · rename_i hlt
      simp only [Option.some.injEq, Nat.zero_add] at hl
      subst hl
      exact ⟨res (meaning G A₀), hlu _ A₀ (hopt_at i A₀ hA₀ (by omega)),
        fun _ _ _ _ => SlotContract.refl _ _⟩
    · cases hl
  · intro i l hge hl
    simp only [tupleFams, List.length_map] at hge
    simp only [elemSlots_getElem?] at hl
    split at hl
    · rename_i hlt
      simp only [Option.some.injEq, Nat.zero_add] at hl
      subst hl
      obtain ⟨E₀, htr, hTs⟩ := hrest_at i hge hlt
      exact ⟨meaning G E₀, res (meaning G E₀), by simp [tupleFams, htr], hlu i E₀ hTs,
        fun _ _ _ _ => SlotContract.refl _ _⟩
    · cases hl

private theorem spineClausesRejectAt_sound {G : NormalGraph ι} {S₂ : Ty ι}
    {idx len : Nat} {E₁ : Ty ι} {W' : WorldT 1} {ls : List (Option Nat)} {l : Nat}
    (hrej : spineClausesRejectAt G S₂ idx len E₁ = true) (hlen : ls.length = len)
    (hidx : ls[idx]? = some (some l)) (hl : lookup W' l = some (res (meaning G E₁)))
    (hS₂ : meaning G S₂ 1 W' (.arr ls)) : False := by
  simp only [spineClausesRejectAt, Bool.and_eq_true, List.all_eq_true] at hrej
  obtain ⟨c, hc, hcv, -⟩ := (expand_sem G S₂ hrej.1 1 W' (.arr ls)).mp hS₂
  have hcr := hrej.2 c hc
  cases c with
  | list t ts =>
    simp only [List.any_eq_true] at hcr
    obtain ⟨u, hu, htu⟩ := hcr
    rcases List.mem_cons.mp hu with rfl | hu
    · exact tupleRejectsAt_sound htu hlen hidx hl hcv.1
    · exact tupleRejectsAt_sound htu hlen hidx hl (hcv.2 u hu)
  | _ => simp at hcr

theorem spineRefutes_sound {G : NormalGraph ι} {S₁ S₂ : Ty ι}
    (href : spineRefutes G S₁ S₂ = true)
    (himp : ∀ (W' : WorldT 1) (v : Val), meaning G S₁ 1 W' v → meaning G S₂ 1 W' v) : False := by
  simp only [spineRefutes, Bool.and_eq_true, List.any_eq_true] at href
  obtain ⟨⟨hp1, -⟩, c, hc, hcase⟩ := href
  cases c with
  | list t ts =>
    cases ts with
    | cons _ _ => simp at hcase
    | nil =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcase
      have hinv : ∀ (W' : WorldT 1) (v : Val), builtinInvariant G (builtinValues G) (.list t []) 1 W' v := by
        intro _ _; unfold builtinInvariant; cases G.builtins <;> simp [Clause.carriesInvariant]
      rcases hcase with hrest_case | ⟨hrmax, hreq_case⟩
      · cases htr : t.rest with
        | none => rw [htr] at hrest_case; simp at hrest_case
        | some E₁ =>
          rw [htr] at hrest_case
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_case
          obtain ⟨hmlt, hrej⟩ := hrest_case
          let Ts := t.required ++ t.optional ++ [E₁]
          let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
          have hTslen : Ts.length = t.required.length + t.optional.length + 1 := by simp [Ts]; omega
          have hlist : listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) :=
            listT_of_entries (by omega) (by omega) (fun h => by rw [htr] at h; cases h)
              (fun i A hA => by
                have hi : i < t.required.length := (List.getElem?_eq_some_iff.mp hA).1
                simp only [Ts, List.append_assoc]
                rw [List.getElem?_append_left hi]; exact hA)
              (fun i A hA _ => by
                have hi : i < t.optional.length := (List.getElem?_eq_some_iff.mp hA).1
                simp only [Ts]
                rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (Nat.le_add_right ..)]
                simpa [Nat.add_sub_cancel_left] using hA)
              (fun i hge hlt => by
                have hi : i = t.required.length + t.optional.length := by omega
                subst hi
                refine ⟨E₁, htr, ?_⟩
                simp only [Ts]
                rw [List.getElem?_append_right (by simp)]
                simp)
          have hS₁ : meaning G S₁ 1 W' (.arr (elemSlots 0 Ts.length)) :=
            (expand_sem G S₁ hp1 1 W' _).mpr ⟨.list t [], hc, ⟨hlist, fun _ h => by cases h⟩, hinv W' _⟩
          have hS₂ := himp W' _ hS₁
          let m := t.required.length + t.optional.length
          have hidx : (elemSlots 0 Ts.length)[m]? = some (some m) := by
            rw [elemSlots_getElem?]; simp [hTslen, m]
          have hl : lookup W' m = some (res (meaning G E₁)) := by
            simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map, Ts]
            rw [List.getElem?_append_right (by simp [m])]
            simp [m]
          exact spineClausesRejectAt_sound hrej (by simp [elemSlots, hTslen]) hidx hl hS₂
      · obtain ⟨idx, hidx_mem, hrej_case⟩ := List.any_eq_true.mp hreq_case
        have hidx_lt : idx < t.required.length := List.mem_range.mp hidx_mem
        cases hA : t.required[idx]? with
        | none => rw [hA] at hrej_case; cases hrej_case
        | some E₁ =>
          rw [hA] at hrej_case
          let Ts := t.required
          let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
          have hlist : listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) :=
            listT_of_entries hrmax (Nat.le_refl _) (fun _ => Nat.le_add_right ..)
              (fun _ _ h => h) (fun _ _ _ h => by simp [Ts] at h; omega)
              (fun _ hge hlt => by simp [Ts] at hlt; omega)
          have hS₁ : meaning G S₁ 1 W' (.arr (elemSlots 0 Ts.length)) :=
            (expand_sem G S₁ hp1 1 W' _).mpr ⟨.list t [], hc, ⟨hlist, fun _ h => by cases h⟩, hinv W' _⟩
          have hS₂ := himp W' _ hS₁
          have hidx : (elemSlots 0 Ts.length)[idx]? = some (some idx) := by
            rw [elemSlots_getElem?]; simp [Ts, hidx_lt]
          have hl : lookup W' idx = some (res (meaning G E₁)) := by
            simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map,
              Function.comp_apply, Ts, hA, Option.map_some]
          exact spineClausesRejectAt_sound hrej_case (by simp [elemSlots, Ts]) hidx hl hS₂
  | _ => simp at hcase

/-- What a clause states of an object's array spine (`"[]"`): impossible (no
member holds an array spine), an invariant (writable) spine type, a readonly
view spine type, or unconstrained. -/
inductive SpineInfo (ι : Type) where
  | impossible
  | invariant (S : Ty ι)
  | readonly (S : Ty ι)
  | unknown

/-- Extract what a clause says of `arraySpineKey`. -/
def clauseSpineInfo : PositiveNormalization.Clause (Ty ι) → SpineInfo ι
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ | .view _ _ => .impossible
  | .refs a _ vs _ _ ks _ =>
    match (Stored.views a).lookup arraySpineKey with
    | some S => .invariant S
    | none => match vs.lookup arraySpineKey with
      | some S => .readonly S
      | none => if ks.any fun K => !K.admits arraySpineKey then .impossible else .unknown
  | _ => .unknown

private theorem clauseSpineInfo_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {k : Nat} {W : WorldT k} {u : Val} {s : Nat}
    (hsem : clauseSem G c k W u) (hr : RefsOk W u) (hs : Footprints.spineOf u = some s) :
    match clauseSpineInfo c with
    | .impossible => False
    | .invariant S => ∃ c_s : Ctr k, lookup W s = some c_s ∧
        ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (v : Val), c_s j hj W' v ↔ meaning G S j W' v
    | .readonly S => ∃ c_s : Ctr k, lookup W s = some c_s ∧
        ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (v : Val), c_s j hj W' v → meaning G S j W' v
    | .unknown => True := by
  have hobj_of_spine : ∀ {v : Val}, Footprints.spineOf v = some s →
      ∃ flds cd oid, v = .objAt flds cd oid ∧ flds.lookup arraySpineKey = some s := by
    intro v hv; cases v <;> simp_all [Footprints.spineOf, Footprints.fieldsOf]
  obtain ⟨flds, cd, oid, rfl, hfl⟩ := hobj_of_spine hs
  cases c with
  | nul | undef | numLit _ | strLit _ | bigintLit _ | symbolLit _ => cases hsem.1
  | boolLit b => cases b <;> cases hsem.1
  | bool => rcases hsem.1 with h | h <;> cases h
  | num | str | bigint | symbol => obtain ⟨_, h⟩ := hsem.1; cases h
  | numIn _ | strIn _ => obtain ⟨_, _, h⟩ := hsem.1; cases h
  | int => obtain ⟨_, h, -⟩ := hsem.1; cases h
  | list _ _ => obtain ⟨_, h, -⟩ := hsem.1.1; cases h
  | pack _ _ => exact hsem.1.elim
  | view _ _ =>
    obtain ⟨fs, oid', s', m', heq⟩ := hsem.1.1
    cases heq
    have hno := HeapKnowledge.RefsOk.view_noArraySpine hr
    rw [hno] at hfl; cases hfl
  | refs a bs vs os ms ks st =>
    simp only [clauseSpineInfo]
    cases ha : (Stored.views a).lookup arraySpineKey with
    | some S =>
      obtain ⟨r, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup ha)
      obtain ⟨flds', l', c_s, oid', heq, hfl', hW, hag⟩ :=
        recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hm, rfl⟩) hsem.1.1.1
      cases heq; rw [hfl] at hfl'; cases hfl'
      exact ⟨c_s, hW, hag⟩
    | none =>
      cases hv : vs.lookup arraySpineKey with
      | some S =>
        obtain ⟨flds', l', c_s, oid', heq, hfl', hW, hag⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hv, rfl⟩)
            (by decide) hsem.1.2.1
        cases heq; rw [hfl] at hfl'; cases hfl'
        exact ⟨c_s, hW, hag⟩
      | none =>
        simp only
        cases hex : ks.any fun K => !K.admits arraySpineKey with
        | true =>
          simp only [ite_true]
          obtain ⟨K, hKm, hna⟩ := List.any_eq_true.mp hex
          have hown := hsem.1.2.2.2.2.1 K hKm
          obtain ⟨flds', oid', heq, hadm⟩ := hown
          cases heq
          have := hadm (arraySpineKey, s) (PositiveRules.mem_of_lookup hfl)
          simp [this] at hna
        | false => simp only [Bool.false_eq_true, ite_false]
  | _ => simp [clauseSpineInfo]

/-- Whether two clauses cannot share an array spine at budget ≥ 2. -/
@[nospecialize] def clausesSpineApart (G : NormalGraph ι)
    (c d : PositiveNormalization.Clause (Ty ι)) : Bool :=
  match clauseSpineInfo c, clauseSpineInfo d with
  | .impossible, _ | _, .impossible => true
  | .invariant S₁, .invariant S₂ => spineRefutes G S₁ S₂ || spineRefutes G S₂ S₁
  | .invariant S₁, .readonly S₂ => spineRefutes G S₁ S₂
  | .readonly S₁, .invariant S₂ => spineRefutes G S₂ S₁
  | _, _ => false

/-- Whether no value of `A` and value of `B` can share an array spine at
budget ≥ 2 (`typesSpineApart_sound`). -/
@[nospecialize] def typesSpineApart (G : NormalGraph ι) (A B : Ty ι) : Bool :=
  G.plainTy A && G.plainTy B &&
    (expand G A).all fun c => (expand G B).all fun d => clausesSpineApart G c d

theorem typesSpineApart_sound {G : NormalGraph ι} {A B : Ty ι}
    {k₁ k₂ n : Nat} {W : WorldT n} (hk₁ : 2 ≤ k₁) (hk₁n : k₁ ≤ n) (hk₂ : 2 ≤ k₂) (hk₂n : k₂ ≤ n)
    {u w : Val} {s t : Nat}
    (hdis : typesSpineApart G A B = true)
    (hu : meaning G A k₁ (trunc k₁ hk₁n W) u)
    (hw : meaning G B k₂ (trunc k₂ hk₂n W) w)
    (hru : RefsOk W u) (hrw : RefsOk W w)
    (hsu : Footprints.spineOf u = some s)
    (hsw : Footprints.spineOf w = some t) : s ≠ t := by
  intro hst; subst hst
  simp only [typesSpineApart, Bool.and_eq_true, List.all_eq_true] at hdis
  obtain ⟨⟨hpA, hpB⟩, hall⟩ := hdis
  obtain ⟨c, hc, hcu⟩ := (expand_sem G A hpA k₁ _ u).mp hu
  obtain ⟨d, hd, hdw⟩ := (expand_sem G B hpB k₂ _ w).mp hw
  have hcd := hall c hc d hd
  have hi1 := clauseSpineInfo_sound hcu (RefsOk_trunc hk₁n hru) hsu
  have hi2 := clauseSpineInfo_sound hdw (RefsOk_trunc hk₂n hrw) hsw
  have sameCtr : ∀ {c₁ : Ctr k₁} {c₂ : Ctr k₂},
      lookup (trunc k₁ hk₁n W) s = some c₁ → lookup (trunc k₂ hk₂n W) s = some c₂ →
      ∀ (W' : WorldT 1) (v : Val), c₁ 1 (by omega) W' v ↔ c₂ 1 (by omega) W' v := by
    intro c₁ c₂ hl1 hl2 W' v
    obtain ⟨c0, h0, rfl⟩ := lookup_trunc_inv hk₁n W s c₁ hl1
    obtain ⟨c0', h0', rfl⟩ := lookup_trunc_inv hk₂n W s c₂ hl2
    rw [h0] at h0'; cases h0'; exact Iff.rfl
  unfold clausesSpineApart at hcd
  cases hc1 : clauseSpineInfo c <;> rw [hc1] at hi1 hcd <;>
  cases hd1 : clauseSpineInfo d <;> rw [hd1] at hi2 hcd <;>
  simp only [Bool.false_eq_true, Bool.or_eq_true] at hcd
  · exact hi1
  · exact hi1
  · exact hi1
  · exact hi1
  · exact hi2
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    rcases hcd with h12 | h21
    · exact spineRefutes_sound h12 fun W' v hv =>
        (hag2 1 (by omega) W' v).mp ((sameCtr hl1 hl2 W' v).mp ((hag1 1 (by omega) W' v).mpr hv))
    · exact spineRefutes_sound h21 fun W' v hv =>
        (hag1 1 (by omega) W' v).mp ((sameCtr hl1 hl2 W' v).mpr ((hag2 1 (by omega) W' v).mpr hv))
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    exact spineRefutes_sound hcd fun W' v hv =>
      hag2 1 (by omega) W' v ((sameCtr hl1 hl2 W' v).mp ((hag1 1 (by omega) W' v).mpr hv))
  · exact hi2
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    exact spineRefutes_sound hcd fun W' v hv =>
      hag1 1 (by omega) W' v ((sameCtr hl1 hl2 W' v).mpr ((hag2 1 (by omega) W' v).mpr hv))
  · exact hi2

/-- The possible types of the value reached by reading field path `p` from a
value of one of the types `Ts`, stepping one field at a time via `fieldOperand`
and `fieldTys`. -/
@[nospecialize] def stepPathTys [DecidableEq ι] (G : NormalGraph ι) :
    List (Ty ι) → List String → Option (List (Ty ι))
  | Ts, [] => some Ts
  | Ts, f :: q =>
    if Ts.all fun A => fieldOperand (expand G A) (.str f) then
      stepPathTys G (Ts.flatMap fun A => fieldTys (expand G A) (.str f)) q
    else none

/-- The possible types of reading path `p` from slot `x` in `Γ`. -/
@[nospecialize] def pathTys [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Option (List (Ty ι)) :=
  match Γ[x]? with
  | some A => stepPathTys G [A] p
  | none => none

private theorem stepPathTys_sound [DecidableEq ι] {G : NormalGraph ι} {n : Nat} {W : WorldT n}
    {h : Heap} (hh : HeapOk n W h) :
    ∀ (p : List String) (k : Nat), p.length ≤ k → ∀ (hkn : k ≤ n) (Ts Us : List (Ty ι)) (v w : Val),
      stepPathTys G Ts p = some Us →
      (∃ A ∈ Ts, meaning G A k (trunc k hkn W) v) →
      HeapKnowledge.readPath h v p = some w →
      ∃ B ∈ Us, meaning G B (k - p.length) (trunc (k - p.length) (Nat.le_trans (Nat.sub_le k p.length) hkn) W) w
  | [], k, _, hkn, Ts, Us, v, w, hst, hv, hr => by
    simp only [stepPathTys, Option.some.injEq] at hst; subst hst
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; subst hr
    simpa using hv
  | f :: q, k, hk, hkn, Ts, Us, v, w, hst, ⟨A, hA, hvA⟩, hr => by
    simp only [stepPathTys] at hst
    split at hst
    · rename_i hall
      have hfo := List.all_eq_true.mp hall A hA
      cases k with
      | zero => simp at hk
      | succ k' =>
        obtain ⟨El, flds, code, oid, l, c, hv', hfd, hW, himp, hEl⟩ := fieldOperand_typed hfo hvA
        rw [hv'] at hr
        simp only [HeapKnowledge.readPath, hfd] at hr
        cases hlu : h[l]? with
        | none => rw [hlu] at hr; cases hr
        | some u =>
          rw [hlu] at hr
          obtain ⟨c0, hW0, rfl⟩ := lookup_trunc_inv hkn W l c hW
          obtain ⟨u', hu', hm⟩ := hh.1.2 l c0 hW0
          rw [hlu] at hu'; cases hu'
          have huEl : meaning G El k' (trunc k' (by omega) W) u :=
            himp k' (Nat.lt_succ_self k') (trunc k' (by omega) W) u (hm k' (by omega))
          have hih := stepPathTys_sound hh q k' (by simp at hk; omega) (by omega)
            (Ts.flatMap fun A => fieldTys (expand G A) (.str f)) Us u w hst
            ⟨El, List.mem_flatMap.mpr ⟨A, hA, hEl⟩, huEl⟩ hr
          have hcast : ∀ m (hm : m ≤ n), m = k' - q.length →
              ∃ B ∈ Us, meaning G B m (trunc m hm W) w := by rintro _ _ rfl; exact hih
          exact hcast _ _ (by simp)
    · cases hst

theorem pathTys_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h)
    {x : Nat} {p : List String} {Us : List (Ty ι)} {w : Val}
    (hp : p.length ≤ n) (ht : pathTys G Γ x p = some Us)
    (hr : HeapKnowledge.readPath h (ρ x) p = some w) :
    ∃ B ∈ Us, meaning G B (n - p.length) (trunc (n - p.length) (Nat.sub_le n p.length) W) w := by
  unfold pathTys at ht
  cases hΓ : Γ[x]? with
  | none => rw [hΓ] at ht; cases ht
  | some A =>
    rw [hΓ] at ht
    have hv : meaning G A n (trunc n (Nat.le_refl n) W) (ρ x) := by
      have := he.2 x A hΓ
      have hteq : trunc n (Nat.le_refl n) W = W := by
        unfold trunc
        rw [List.map_id'' (fun ⟨_, _⟩ => rfl)]
        exact ofEntries_entries W
      rwa [hteq]
    exact stepPathTys_sound hh p n hp (Nat.le_refl n) [A] Us (ρ x) w ht ⟨A, List.mem_singleton_self A, hv⟩ hr

/-- Whether reading path `p` (depth ≤ 1) from slot `x` in `Γ` always yields an
array spine (never a view spine) whenever `elementsOf` succeeds: every type
the read can have (`pathTys`) is an array or no object. -/
@[nospecialize] def arrayPathOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Bool :=
  decide (p.length ≤ 1) && match pathTys G Γ x p with
    | some Us => Us.all (tyArrayOrNonObj G)
    | none => false

theorem arrayPathOf_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) (hρ : RootsOk W ρ) :
    ∀ x p w st, arrayPathOf G Γ x p = true → HeapKnowledge.readPath h (ρ x) p = some w →
      HeapKnowledge.elementsOf w = some st →
      Footprints.spineOf w = some st ∧ ∀ ls, h[st]?.bind spineEntries = some ls → h[st]? = some (.arr ls) := by
  intro x p w st ha hr hel
  simp only [arrayPathOf, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hp, ha⟩ := ha
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at ha; cases ha
  | some Us =>
    rw [hT, List.all_eq_true] at ha
    obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hT hr
    have hsp := tyArrayOrNonObj_sound (ha B hB) hwB hel
    refine ⟨hsp, fun ls hls => ?_⟩
    have hsr := Footprints.slotRole_of_refs (Footprints.readPath_refs hh p (hρ x) hr)
      (k := arraySpineKey) (l := st) (by simpa [Footprints.spineOf] using hsp)
    have hrole : ∃ o, roleAt W st = some (.owned o (.spine .array)) := by
      cases hrt : roleAt W st with
      | none => rw [hrt] at hsr; cases hsr
      | some r =>
        rw [hrt] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine f => cases f with | array => exact ⟨o, rfl⟩ | view => simp [SlotRole] at hsr
          | _ => simp [SlotRole] at hsr
    obtain ⟨o, hrole⟩ := hrole
    obtain ⟨u, hu, hsh⟩ := hh.2 st _ hrole
    obtain ⟨ls', rfl⟩ := hsh.1
    rw [hu] at hls
    simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
    subst hls
    exact hu

/-- **The read context a framed step uses**: `stableContext` together with
`arrayPathOf` so parallel-cell and spine facts distinguish JavaScript array
spines (`arraySpineKey`, `.extend`) from typed-array view spines. -/
@[nospecialize] def framedReadContext [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Footprints.ReadContext :=
  { stableContext G Γ with arrayPath := arrayPathOf G Γ }

theorem framedReadContext_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} (he : EnvOk G Γ ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (ha : TolerantFrames.Admissible s s') :
    (framedReadContext G Γ).Holds ρ s.h s'.h := by
  refine ⟨(stableContext_holds he ha).1, ?_, fun _ _ _ _ _ _ _ _ _ h => by cases h⟩
  cases s with
  | mk n W h pos _ ok =>
    cases n with
    | zero => exact absurd pos (Nat.lt_irrefl 0)
    | succ k => exact arrayPathOf_sound he ok hρ

/-- Whether reading path `p` (depth ≤ 2) from slot `x` in `Γ` yields an object
whose key `k` is stated stable (`stableFieldPresent`). -/
@[nospecialize] def stableAtOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (k : String) : Bool :=
  decide (p.length ≤ 2) && match pathTys G Γ x p with
    | some Us => !Us.isEmpty && Us.all (fun U => stableFieldPresent G U (.str k))
    | none => false

/-- A transition keeps every nested field location `stableAt` states stable. -/
def PathKept (stableAt : Nat → List String → String → Bool) (ρ : Env) (h h' : Heap) : Prop :=
  ∀ x p k v fs cd o l u, stableAt x p k = true → HeapKnowledge.readPath h (ρ x) p = some v →
    v = .objAt fs cd o → fs.lookup (.str k) = some l → h[l]? = some u → h'[l]? = some u

/-- An admissible transition from `s` with `s.n ≥ 3` keeps every nested stable
field that `stableAtOf G Γ` names (`pathTys_sound`, `stableFieldPresent_at`). -/
theorem stableAtOf_admissible [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} (hn : 3 ≤ s.n)
    (he : EnvOk G Γ ρ s.n s.W) (ha : TolerantFrames.Admissible s s') :
    PathKept (stableAtOf G Γ) ρ s.h s'.h := by
  intro x p k v fs cd o l u hst hr hobj hl hu
  simp only [stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨hp, hst⟩ := hst
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hst; cases hst
  | some Us =>
    rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
    have hlt : p.length ≤ s.n := by omega
    obtain ⟨B, hB, hvB⟩ := pathTys_sound he s.ok hlt hT hr
    obtain hv' | hv' | ⟨flds, oid, hv', hS⟩ := stableFieldPresent_at (hst.2 B hB) hvB
    · rw [hobj] at hv'; cases hv'
    · rw [hobj] at hv'; cases hv'
    rw [hobj] at hv'
    cases hv'
    obtain ⟨c, value, hlk_tr, hc_st⟩ := hS.present hl
    have hle_tr : s.n - p.length ≤ s.n := Nat.sub_le _ _
    have hpos_tr : 0 < s.n - p.length := by omega
    obtain ⟨c₀, hlk0, rfl⟩ := lookup_trunc_inv hle_tr s.W l c hlk_tr
    have hc0_zero : ∀ U w, c₀ 0 s.pos U w → w = value := fun U w hw =>
      hc_st 0 hpos_tr U w hw
    obtain ⟨u₀, hu₀, hm₀⟩ := s.ok.1.2 l c₀ hlk0
    rw [hu₀] at hu
    have hu_eq : u = value := hc0_zero _ u (Option.some.inj hu ▸ hm₀ 0 s.pos)
    obtain ⟨hle', hx'⟩ := ha
    have hlk' := WExt_lookup hx' (lookup_trunc hle' s.W l c₀ hlk0)
    obtain ⟨u', hu', hm'⟩ := s'.ok.1.2 l _ hlk'
    have hu'_eq : u' = value := hc0_zero _ u' (hm' 0 s'.pos)
    rw [hu', hu'_eq, ← hu_eq]

/-- **Every safe execution with budget `nw + 4` keeps both its first stable
fields and its nested stable paths** (`stableContext_holds`, `stableAtOf_admissible`). -/
theorem stablePath_frame [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ nw W h t}
    {T : Fam} {Q : Post} (he : EnvOk G Γ ρ (nw + 4) W) (hw : WorldAdm W) (hh : HeapOk (nw + 4) W h)
    (hs : SafePost (excOf G) T Q (nw + 4) W h t) :
    SafePost (excOf G) T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h' ∧
      PathKept (stableAtOf G Γ) ρ h h') (nw + 4) W h t := by
  let s : TolerantFrames.IndexedHeap := ⟨nw + 4, W, h, by omega, hw, hh⟩
  have hrun := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty) (α := Unit) (I := fun _ => True)
    (P := fun _ ρ h' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h' ∧ PathKept (stableAtOf G Γ) ρ h h')
    (C := fun _ ρ _ _ s' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h s'.h ∧ PathKept (stableAtOf G Γ) ρ h s'.h)
    (S := fun _ => [])
    (fun _ _ => Footprints.SupportDomain.Supports.of_invariant fun _ _ _ _ _ hc _ => hc)
    (fun _ _ => rfl) (Footprints.SepQuery.empty_sound _ _)
    (fun _ _ s' ha =>
      ⟨fun x g fs cd o l u hf hx hl hu => (stableContext_holds (s := s) he ha).1 x (.str g) fs cd o l u hf hx hl hu,
       stableAtOf_admissible (s := s) (by show 3 ≤ nw + 4; omega) he ha⟩)
    (fun _ _ => ⟨fun _ _ _ _ _ _ _ _ _ _ hv => hv, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hv => hv⟩)
    (TolerantFrames.WorldReach.refl W) hw hh
    (SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) hs)
  exact SafePostExc.post (SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2 () trivial⟩) (fun _ hq => hq.1) hrun)

/-- Whether a clause can be inhabited by an object value (not a primitive). -/
def nonPrimitiveClause : PositiveNormalization.Clause (Ty ι) → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _ | .bigint | .symbol => false
  | _ => true

private theorem clauseSem_nonPrimitive_of_obj {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {m : Nat} {W : WorldT m} {fs : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (h : clauseSem G c m W (.objAt fs cd oid)) : nonPrimitiveClause c = true := by
  cases c with
  | nul => exact absurd h.1 (by simp [semWithArgsWith, nulT])
  | undef => exact absurd h.1 (by simp [semWithArgsWith, undefT])
  | bool => exact absurd h.1 (by simp [semWithArgsWith, boolT])
  | boolLit b => cases b <;> exact absurd h.1 (by simp [semWithArgsWith])
  | num => exact absurd h.1 (by simp [semWithArgsWith, numT])
  | numLit _ => exact absurd h.1 (by simp [semWithArgsWith])
  | str => exact absurd h.1 (by simp [semWithArgsWith, strT])
  | strLit _ => exact absurd h.1 (by simp [semWithArgsWith])
  | bigint => exact absurd h.1 (by simp [semWithArgsWith, bigintT])
  | symbol => exact absurd h.1 (by simp [semWithArgsWith, symbolT])
  | _ => rfl

/-- The homogeneous element type of a writable or readonly array type (including
unions with primitive types such as `T[] | null`). -/
@[nospecialize] def arrayElemType (G : NormalGraph ι) (R : Ty ι) : Option (Ty ι) :=
  match (expand G R).filter nonPrimitiveClause with
  | [.refs fs [] vs _ _ _ _] =>
    match ((Stored.views fs).lookup arraySpineKey).orElse fun _ => vs.lookup arraySpineKey with
    | some S => match expand G S with
      | [.list ⟨[], [], some E, _, _⟩ []] => some E
      | _ => none
    | none => none
  | _ => none

theorem arrayElemType_obj {G : NormalGraph ι} {R E : Ty ι} {m : Nat} {W : WorldT (m + 4)}
    {fs0 : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (hc : arrayElemType G R = some E) (hu : meaning G R (m + 4) W (.objAt fs0 cd oid)) :
    ∃ (flds : List (PropKey × Nat)) (l0 : Nat) (c : Ctr (m + 4)) (oid' : Nat) (S : Ty ι) (ro : Bool) (pr : ArrayPresence),
      Tm.objAt fs0 cd oid = .objAt flds .absent oid' ∧ flds.lookup arraySpineKey = some l0 ∧
      lookup W l0 = some c ∧
      (∀ (i : Nat) (hi : i < m + 4) (W' : WorldT i) (v : Val), c i hi W' v → meaning G S i W' v) ∧
      expand G S = [.list ⟨[], [], some E, ro, pr⟩ []] := by
  unfold arrayElemType at hc
  split at hc
  case h_2 => cases hc
  rename_i fs vs os ms ks st_keys hexp
  split at hc
  case h_2 => cases hc
  rename_i S hS
  split at hc
  case h_2 => cases hc
  rename_i ro pr hT
  cases hc
  have hmem_filt : PositiveNormalization.Clause.refs fs [] vs os ms ks st_keys ∈
      (expand G R).filter nonPrimitiveClause := by rw [hexp]; simp
  have hplain := plain_of_mem_expand (List.mem_filter.mp hmem_filt).1
  obtain ⟨c0, hc0_mem, hc0_sem⟩ := (expand_sem G R hplain (m + 4) W _).mp hu
  have hc0_filt : c0 ∈ (expand G R).filter nonPrimitiveClause :=
    List.mem_filter.mpr ⟨hc0_mem, clauseSem_nonPrimitive_of_obj hc0_sem⟩
  rw [hexp, List.mem_singleton] at hc0_filt
  subst hc0_filt
  have hsem := hc0_sem.1
  cases hfs : (Stored.views fs).lookup arraySpineKey with
  | some S' =>
    rw [hfs] at hS; simp only [Option.orElse_some, Option.some.injEq] at hS; subst hS
    obtain ⟨_, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hfs)
    obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S', hm, rfl⟩) hsem.1.1
    exact ⟨flds, l0, c, oid', S', ro, pr, hobj, hf, hlc, fun i hi W' v hv => (hag i hi W' v).mp hv, hT⟩
  | none =>
    rw [hfs] at hS; simp only [Option.orElse_none] at hS
    obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
      viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hS, rfl⟩)
        (by simp [arraySpineKey, lengthKey]) hsem.2.1
    exact ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩

/-- An element stored in a homogeneous array of element type `E` satisfies
`meaning G E` two levels below the array's budget. -/
theorem arrayElemType_sound {G : NormalGraph ι} {R E : Ty ι} {m : Nat} {W : WorldT (m + 4)} {h : Heap}
    {u w : Val} {st j l : Nat} {ls : List (Option Nat)}
    (hc : arrayElemType G R = some E) (hu : meaning G R (m + 4) W u) (hh : HeapOk (m + 4) W h)
    (hst : Footprints.spineOf u = some st) (hls : h[st]? = some (.arr ls))
    (hl : ls[j]? = some (some l)) (hw : h[l]? = some w) :
    meaning G E (m + 2) (trunc (m + 2) (by omega) W) w := by
  cases u with
  | objAt fs0 cd oid =>
    obtain ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩ := arrayElemType_obj hc hu
    have hst0 : l0 = st := by
      rw [hobj] at hst; simp only [Footprints.spineOf, Footprints.fieldsOf] at hst
      rw [hf] at hst; cases hst; rfl
    subst hst0
    obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c hlc
    rw [hls] at hv0; cases hv0
    have hsp : meaning G S (m + 3) (trunc (m + 3) (by omega) W) (.arr ls) :=
      hag (m + 3) (by omega) _ _ (hvc (m + 3) (by omega))
    have hlist := ((represents_raw (show Represents G S (.list ⟨[], [], some E, ro, pr⟩ []) from hT) _ _ _) hsp).1
    obtain ⟨ls', heq, -, -, -, -, -, -, hrest, -⟩ := hlist
    cases heq
    obtain ⟨E', c', hE', hlk', hag'⟩ := hrest j l (by simp [tupleFams]) hl
    simp only [tupleFams, Option.map_some, Option.some.injEq] at hE'; subst hE'
    obtain ⟨c0, hc0, rfl⟩ := lookup_trunc_inv (by omega) W l c' hlk'
    obtain ⟨w', hw', hwc⟩ := hh.1.2 l c0 hc0
    rw [hw] at hw'; cases hw'
    exact (hag' (m + 2) (by omega) (trunc (m + 2) (by omega) W) w).1 (hwc (m + 2) (by omega))
  | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hst

/-- Whether the types of elements of bare array slot `x` are spine-apart from
every type reached along path `(y, q)`. -/
@[nospecialize] def typesElemSpinesApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (y : Nat) (q : List String) : Bool :=
  match Γ[x]?, pathTys G Γ y q with
  | some R, some Us => match arrayElemType G R with
    | some E => Us.all fun B => typesSpineApart G E B
    | none => false
  | _, _ => false

theorem typesElemSpinesApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h) (hρ : RootsOk W ρ)
    {x y : Nat} {q : List String} {w : Val} {l : Nat}
    (hq : q.length ≤ 2)
    (hdis : typesElemSpinesApart G Γ x y q = true)
    (hmem : (Footprints.Region.elemSpines x []).mem ρ h l = true)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hsw : Footprints.spineOf w = some l) : False := by
  unfold typesElemSpinesApart at hdis
  cases hRx : Γ[x]? with
  | none => rw [hRx] at hdis; cases hdis
  | some R =>
    rw [hRx] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      dsimp only at hdis
      cases hE : arrayElemType G R with
      | none => rw [hE] at hdis; cases hdis
      | some E =>
        rw [hE] at hdis
        dsimp only at hdis
        rw [List.all_eq_true] at hdis
        have hsp_arr : ∃ st ls, Footprints.spineOf (ρ x) = some st ∧ h[st]? = some (.arr ls) ∧ descriptorSpine (ρ x) = none := by
          cases hρx : ρ x with
          | objAt fs0 cd oid =>
            have hmx := he.2 x R hRx
            rw [hρx] at hmx
            obtain ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩ := arrayElemType_obj hE hmx
            cases hobj
            obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c hlc
            have hsp : meaning G S (nw + 3) (trunc (nw + 3) (by omega) W) v0 :=
              hag (nw + 3) (by omega) _ _ (hvc (nw + 3) (by omega))
            obtain ⟨ls, rfl, -⟩ := ((represents_raw (show Represents G S (.list ⟨[], [], some E, ro, pr⟩ []) from hT) _ _ _) hsp).1
            exact ⟨l0, ls, by simp [Footprints.spineOf, Footprints.fieldsOf, hf], hv0, by simp [descriptorSpine]⟩
          | _ =>
            simp [Footprints.Region.mem, HeapKnowledge.readPath, hρx, Footprints.spineCells, Footprints.entriesAt,
              Footprints.fieldsOf, descriptorSpine] at hmem
        obtain ⟨st, ls, hst, hls, hdesc⟩ := hsp_arr
        have hcells : Footprints.spineCells h (ρ x) = ls := by
          have hlk : (Footprints.fieldsOf (ρ x)).lookup arraySpineKey = some st := by
            simpa [Footprints.spineOf] using hst
          simp [Footprints.spineCells, Footprints.entriesAt, hlk, hls, spineEntries, hdesc]
        simp only [Footprints.Region.mem, HeapKnowledge.readPath, hcells, List.any_eq_true] at hmem
        obtain ⟨o, ho, hm⟩ := hmem
        obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem ho
        cases o with
        | none => cases hm
        | some c =>
          dsimp only at hm
          cases huc : h[c]? with
          | none => rw [huc] at hm; cases hm
          | some u =>
            rw [huc] at hm
            simp only [beq_iff_eq] at hm
            have huE := arrayElemType_sound hE (he.2 x R hRx) hh hst hls (by rw [List.getElem?_eq_getElem hj, hlj]) huc
            obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
            exact typesSpineApart_sound (by omega) (by omega) (by omega) (Nat.sub_le (nw + 4) q.length)
              (hdis B hB) huE hwB (hh.refs_at huc) (Footprints.readPath_refs hh q (hρ y) hw)
              (by simpa [Footprints.spineOf] using hm) hsw rfl

/-- Whether reading path `p` (depth ≤ 1) from slot `x` in `Γ` always yields a
typed-array view spine (never an array spine) whenever `elementsOf` succeeds. -/
@[nospecialize] def viewPathOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Bool :=
  decide (p.length ≤ 1) && match pathTys G Γ x p with
    | some Us => Us.all (tyViewOrNonObj G)
    | none => false

theorem viewPathOf_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) :
    ∀ x p w st, viewPathOf G Γ x p = true → HeapKnowledge.readPath h (ρ x) p = some w →
      RefsOk W w → HeapKnowledge.elementsOf w = some st →
      ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  intro x p w st ha hr hwr hel
  simp only [viewPathOf, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hp, ha⟩ := ha
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at ha; cases ha
  | some Us =>
    rw [hT, List.all_eq_true] at ha
    obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hT hr
    have hwr' : RefsOk (trunc (n + 1 - p.length) (Nat.sub_le (n + 1) p.length) W) w :=
      RefsOk_trunc (Nat.sub_le (n + 1) p.length) hwr
    obtain ⟨f, N, buf, o, hrole⟩ := tyViewOrNonObj_sound (ha B hB) hwB hwr' hel
    exact ⟨f, N, buf, o, by simpa using hrole⟩

/-- Whether a clause excludes every number value. -/
def clauseNonNumber {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .str | .strLit _ | .strIn _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _
  | .refs .. | .dict .. | .arrs .. | .callable .. | .view .. | .list .. | .pack .. => true
  | _ => false

theorem clauseNonNumber_sound [DecidableEq ι] {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w} (hc : clauseNonNumber c = true)
    (hsem : clauseSem G c n W w) :
    ∀ b, w ≠ .num b := by
  intro b hnum
  subst hnum
  have hsem := hsem.1
  cases c with
  | nul | undef | strLit _ | bigintLit _ | symbolLit _ => cases hsem
  | boolLit v => cases v <;> cases hsem
  | bool => rcases hsem with h | h <;> cases h
  | str | bigint | symbol => obtain ⟨_, h⟩ := hsem; cases h
  | strIn _ => obtain ⟨_, _, h⟩ := hsem; cases h
  | refs _ _ _ _ _ _ _ => obtain ⟨_, _, h, _⟩ := hsem.1.1; cases h
  | dict _ _ _ _ _ _ _ _ _ => obtain ⟨_, _, h, _⟩ := hsem.1.1; cases h
  | arrs _ _ => obtain ⟨_, _, _, h, _⟩ := hsem.1.1; cases h
  | callable _ _ _ _ _ => obtain ⟨_, _, _, h, _⟩ := hsem.1.1.1.1; cases h
  | view _ _ => obtain ⟨⟨_, _, _, _, h⟩, _⟩ := hsem; cases h
  | list _ _ => obtain ⟨⟨_, h, _⟩, _⟩ := hsem; cases h
  | pack _ _ => exact hsem.elim
  | _ => simp [clauseNonNumber] at hc

/-- Whether a plain type excludes every number value. -/
@[nospecialize] def tyNonNumber (G : NormalGraph ι) (B : Ty ι) : Bool :=
  G.plainTy B && (expand G B).all clauseNonNumber

theorem tyNonNumber_sound [DecidableEq ι] {G : NormalGraph ι} {B : Ty ι} {n W w}
    (ht : tyNonNumber G B = true) (hm : meaning G B n W w) : ∀ b, w ≠ .num b := by
  simp only [tyNonNumber, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem⟩ := (expand_sem G B ht.1 n W w).mp hm
  exact clauseNonNumber_sound (ht.2 c hc) hsem

/-- Whether slot `v` in `Γ` has a type that excludes every number value. -/
@[nospecialize] def nonNumberSlot (G : NormalGraph ι) (Γ : List (Ty ι)) (v : Nat) : Bool :=
  match Γ[v]? with
  | some B => tyNonNumber G B
  | none => false

theorem nonNumberSlot_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n}
    (he : EnvOk G Γ ρ n W) {v : Nat} (hn : nonNumberSlot G Γ v = true) :
    ∀ b, ρ v ≠ .num b := by
  unfold nonNumberSlot at hn
  cases hΓ : Γ[v]? with
  | none => rw [hΓ] at hn; cases hn
  | some B =>
    rw [hΓ] at hn
    exact tyNonNumber_sound hn (he.2 v B hΓ)

/-- Whether the types along paths `(x, p)` and `(y, q)` guarantee their array
spines are disjoint (`typesPathSpinesApart_sound`). -/
@[nospecialize] def typesPathSpinesApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (y : Nat) (q : List String) : Bool :=
  match pathTys G Γ x p, pathTys G Γ y q with
  | some Ts, some Us => Ts.all fun A => Us.all fun B => typesSpineApart G A B
  | _, _ => false

theorem typesPathSpinesApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    {x y : Nat} {p q : List String} {u w : Val} {s t : Nat}
    (hp : p.length + 2 ≤ n) (hq : q.length + 2 ≤ n)
    (hdis : typesPathSpinesApart G Γ x p y q = true)
    (hu : HeapKnowledge.readPath h (ρ x) p = some u)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hsu : Footprints.spineOf u = some s)
    (hsw : Footprints.spineOf w = some t) : s ≠ t := by
  unfold typesPathSpinesApart at hdis
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hdis; cases hdis
  | some Ts =>
    rw [hT] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      simp only [List.all_eq_true] at hdis
      obtain ⟨A, hA, huA⟩ := pathTys_sound he hh (by omega) hT hu
      obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
      exact typesSpineApart_sound (by omega) (Nat.sub_le n p.length) (by omega) (Nat.sub_le n q.length)
        (hdis A hA B hB) huA hwB (Footprints.readPath_refs hh p (hρ x) hu)
        (Footprints.readPath_refs hh q (hρ y) hw) hsu hsw

/-- All element-cell contract specs `(readonly, E)` of a single plain-array or
tuple reference clause (across all list clauses of its spine). Returns `none` if
the clause is not a plain array/tuple (e.g. a typed-array view) or its spine
expands to non-list/empty clauses. -/
@[nospecialize] def clauseArrayElemSpecs (G : NormalGraph ι) :
    PositiveNormalization.Clause (Ty ι) → Option (List (Bool × Ty ι))
  | .refs fs [] vs _ _ _ _ =>
    match ((Stored.views fs).lookup arraySpineKey).orElse fun _ => vs.lookup arraySpineKey with
    | some S =>
      let cs := expand G S
      if cs.isEmpty then none
      else (cs.mapM fun (c : PositiveNormalization.Clause (Ty ι)) => match c with
        | .list ⟨req, opt, rest, ro, _⟩ _ =>
          some ((req ++ opt ++ rest.toList).map (ro, ·))
        | _ => none).map List.flatten
    | none => none
  | _ => none

/-- All element-cell contract specs `(readonly, E)` across every non-primitive
clause of a plain type `R` (including unions of multiple array/tuple clauses and
primitive types such as `Dense<T[]> | T[] | null`). Returns `some []` when `R`
admits no object value. -/
@[nospecialize] def arrayElemSpecs (G : NormalGraph ι) (R : Ty ι) : Option (List (Bool × Ty ι)) :=
  if !G.plainTy R then none
  else (((expand G R).filter nonPrimitiveClause).mapM (clauseArrayElemSpecs G)).map List.flatten

/-- Whether two plain-array/tuple element-cell specs `(ro₁, E₁)` and `(ro₂, E₂)`
cannot share any element cell: either `E₁` and `E₂` are disjoint at depth 0, or
one side is writable (`ro = false`, invariant cell contract) and admits a depth-0
primitive witness that the other side excludes. -/
@[nospecialize] def elemSpecsApart [DecidableEq ι] (G : NormalGraph ι) (a b : Bool × Ty ι) : Bool :=
  BranchRefinement.typesDisjoint G a.2 b.2 ||
    (!a.1 && elemWitnessExcluded G a.2 b.2) ||
    (!b.1 && elemWitnessExcluded G b.2 a.2)

/-- Whether two types cannot share any plain-array element cell: every
non-primitive clause of `A` and every non-primitive clause of `B` is a plain
array or tuple (excluding typed-array views), and every pair of element-cell
specs from `A` and `B` is incompatible (`elemSpecsApart`). -/
@[nospecialize] def tyArrayElemDisjoint [DecidableEq ι] (G : NormalGraph ι) (A B : Ty ι) : Bool :=
  match arrayElemSpecs G A, arrayElemSpecs G B with
  | some Es₁, some Es₂ => Es₁.all fun s₁ => Es₂.all fun s₂ => elemSpecsApart G s₁ s₂
  | _, _ => false

/-- Whether the types along paths `(x, p)` and `(y, q)` guarantee their
plain-array element cells are disjoint (`typesPathCellsApart_sound`). -/
@[nospecialize] def typesPathCellsApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (y : Nat) (q : List String) : Bool :=
  match pathTys G Γ x p, pathTys G Γ y q with
  | some Ts, some Us => Ts.all fun A => Us.all fun B => tyArrayElemDisjoint G A B
  | _, _ => false

private theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, h, _, hx => nomatch hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hfa, hxs] at h
      | some rest =>
        simp [hfa, hxs] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, List.mem_cons_self .., hfa⟩
        · obtain ⟨y, hy, hfy⟩ := mapM_option_mem hxs x hx'
          exact ⟨y, List.mem_cons_of_mem b hy, hfy⟩

private theorem spineCells_mem_obj {h : Heap} {u : Val} {l : Nat}
    (hm : (Footprints.spineCells h u).contains (some l) = true) :
    ∃ fs0 cd oid, u = .objAt fs0 cd oid := by
  cases u with
  | objAt fs0 cd oid => exact ⟨fs0, cd, oid, rfl⟩
  | _ =>
    simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, descriptorSpine] at hm

private theorem listT_cell_spec {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap} {ls : List (Option Nat)}
    (hk : 1 ≤ k) (hkn : k ≤ nw + 4)
    (hlist : listT (tupleFams (meaning G) t) k (trunc k hkn W) (.arr ls))
    (hh : HeapOk (nw + 4) W h)
    (hm : some l ∈ ls) :
    ∃ E ∈ t.required ++ t.optional ++ t.rest.toList, ∃ (c0 : Ctr (nw + 4)) (w : Val),
      lookup W l = some c0 ∧ h[l]? = some w ∧
      meaning G E 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G E 0 (trunc 0 (by omega) W) u) := by
  obtain ⟨ls', heq, -, -, -, -, hreq, hopt, hrest, -⟩ := hlist
  cases heq
  obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem hm
  have hlj' : ls[j]? = some (some l) := by rw [List.getElem?_eq_getElem hj, hlj]
  have finish : ∀ (E : Ty ι) (c' : Ctr k), lookup (trunc k hkn W) l = some c' →
      (∀ (i : Nat) (hi : i < k) (W' : WorldT i) (u : Val),
        SlotContract t.readonly (c' i hi W' u) (meaning G E i W' u)) →
      E ∈ t.required ++ t.optional ++ t.rest.toList →
      ∃ E' ∈ t.required ++ t.optional ++ t.rest.toList, ∃ (c0 : Ctr (nw + 4)) (w : Val),
        lookup W l = some c0 ∧ h[l]? = some w ∧
        meaning G E' 0 (trunc 0 (by omega) W) w ∧
        ∀ (u : Val), SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
          (meaning G E' 0 (trunc 0 (by omega) W) u) := by
    intro E c' hlk' hag' hEmem
    obtain ⟨c0, hc0, rfl⟩ := lookup_trunc_inv hkn W l c' hlk'
    obtain ⟨w, hw, hwc⟩ := hh.1.2 l c0 hc0
    have hag0 : ∀ u, SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G E 0 (trunc 0 (by omega) W) u) := fun u => by
      simpa using hag' 0 (by omega) (trunc 0 (by omega) W) u
    exact ⟨E, hEmem, c0, w, hc0, hw, (hag0 w).1 (hwc 0 (by omega)), hag0⟩
  by_cases h1 : j < t.required.length
  · have hA : t.required[j]? = some t.required[j] := List.getElem?_eq_getElem h1
    obtain ⟨l', c', hl', hlk', hag'⟩ := hreq j (meaning G t.required[j]) (by simp [tupleFams, hA])
    rw [hlj'] at hl'; cases hl'
    exact finish t.required[j] c' hlk' hag' (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem h1)))
  · by_cases h2 : j < t.required.length + t.optional.length
    · have ho : j - t.required.length < t.optional.length := by omega
      have hA : t.optional[j - t.required.length]? = some t.optional[j - t.required.length] :=
        List.getElem?_eq_getElem ho
      have hadd : t.required.length + (j - t.required.length) = j := by omega
      obtain ⟨c', hlk', hag'⟩ := hopt (j - t.required.length) (meaning G t.optional[j - t.required.length]) l
        (by simp [tupleFams, hA]) (by simpa [tupleFams, hadd] using hlj')
      exact finish t.optional[j - t.required.length] c' hlk' hag'
        (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem ho)))
    · obtain ⟨E', c', hE', hlk', hag'⟩ := hrest j l (by simp [tupleFams]; omega) hlj'
      cases htr : t.rest with
      | none => simp [tupleFams, htr] at hE'
      | some E =>
        simp only [tupleFams, htr, Option.map_some, Option.some.injEq] at hE'; subst hE'
        simpa [htr] using finish E c' hlk' hag' (List.mem_append_right _ (by simp [htr]))

private theorem clauseArrayElemSpecs_cell_spec {G : NormalGraph ι} {c0 : PositiveNormalization.Clause (Ty ι)}
    {es : List (Bool × Ty ι)} {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap}
    {fs0 : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ nw + 4)
    (hc : clauseArrayElemSpecs G c0 = some es)
    (hsem0 : clauseSem G c0 k (trunc k hkn W) (.objAt fs0 cd oid))
    (hh : HeapOk (nw + 4) W h)
    (hm : (Footprints.spineCells h (.objAt fs0 cd oid)).contains (some l) = true) :
    ∃ s ∈ es, ∃ (c : Ctr (nw + 4)) (w : Val),
      lookup W l = some c ∧ h[l]? = some w ∧
      meaning G s.2 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract s.1 (c 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G s.2 0 (trunc 0 (by omega) W) u) := by
  cases c0 with
  | refs fs rest vs os ms ks st_keys =>
    cases rest with
    | cons _ _ => simp [clauseArrayElemSpecs] at hc
    | nil =>
      simp only [clauseArrayElemSpecs] at hc
      split at hc
      case h_2 => cases hc
      rename_i S hS
      split at hc
      · cases hc
      · rename_i hne
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨Ess, hmap, rfl⟩ := hc
        have hplainS : G.plainTy S = true := by
          obtain ⟨cS, hcS⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hne))
          exact plain_of_mem_expand hcS
        have hsem := hsem0.1
        have hsp_ex : ∃ (flds : List (PropKey × Nat)) (l0 : Nat) (c : Ctr k) (oid' : Nat),
            Tm.objAt fs0 cd oid = .objAt flds .absent oid' ∧ flds.lookup arraySpineKey = some l0 ∧
            lookup (trunc k hkn W) l0 = some c ∧
            (∀ (i : Nat) (hi : i < k) (W' : WorldT i) (v : Val), c i hi W' v → meaning G S i W' v) := by
          cases hfs : (Stored.views fs).lookup arraySpineKey with
          | some S' =>
            rw [hfs] at hS; simp only [Option.orElse_some, Option.some.injEq] at hS; subst hS
            obtain ⟨_, hm'⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hfs)
            obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
              recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S', hm', rfl⟩) hsem.1.1
            exact ⟨flds, l0, c, oid', hobj, hf, hlc, fun i hi W' v hv => (hag i hi W' v).mp hv⟩
          | none =>
            rw [hfs] at hS; simp only [Option.orElse_none] at hS
            obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
              viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hS, rfl⟩)
                (by simp [arraySpineKey, lengthKey]) hsem.2.1
            exact ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩
        obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ := hsp_ex
        cases hobj
        obtain ⟨c0, hW0, rfl⟩ := lookup_trunc_inv hkn W l0 c hlc
        obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c0 hW0
        have hsp : meaning G S (k - 1) (trunc (k - 1) (by omega) W) v0 :=
          hag (k - 1) (by omega) (trunc (k - 1) (by omega) W) v0 (hvc (k - 1) (by omega))
        obtain ⟨cS, hcS_mem, hcS_sem⟩ := (expand_sem G S hplainS (k - 1) (trunc (k - 1) (by omega) W) v0).mp hsp
        obtain ⟨sp, hsp_mem, hsp_eq⟩ := mapM_option_mem hmap cS hcS_mem
        cases cS with
        | list t restS =>
          rcases t with ⟨req, opt, restE, ro, pr⟩
          simp only [Option.some.injEq] at hsp_eq
          subst hsp_eq
          have hlist := hcS_sem.1.1
          obtain ⟨ls, hls_eq, -⟩ := hlist
          subst hls_eq
          have hsc : Footprints.spineCells h (.objAt fs0 .absent oid) = ls := by
            simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, descriptorSpine, hf, hv0, spineEntries]
          rw [hsc, List.contains_iff_mem] at hm
          obtain ⟨E, hE_mem, ctr, w, hlk, hw, hmE, hsc_u⟩ := listT_cell_spec (by omega) (by omega) hcS_sem.1.1 hh hm
          exact ⟨(ro, E), List.mem_flatten.mpr ⟨_, hsp_mem, List.mem_map.mpr ⟨E, hE_mem, rfl⟩⟩, ctr, w, hlk, hw, hmE, hsc_u⟩
        | _ => simp at hsp_eq
  | _ => simp [clauseArrayElemSpecs] at hc

private theorem arrayElemSpecs_cell_spec {G : NormalGraph ι} {R : Ty ι} {Es : List (Bool × Ty ι)}
    {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap} {u : Val}
    (hk : 2 ≤ k) (hkn : k ≤ nw + 4)
    (hc : arrayElemSpecs G R = some Es) (hu : meaning G R k (trunc k hkn W) u)
    (hh : HeapOk (nw + 4) W h)
    (hm : (Footprints.spineCells h u).contains (some l) = true) :
    ∃ s ∈ Es, ∃ (c : Ctr (nw + 4)) (w : Val),
      lookup W l = some c ∧ h[l]? = some w ∧
      meaning G s.2 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract s.1 (c 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G s.2 0 (trunc 0 (by omega) W) u) := by
  obtain ⟨fs0, cd, oid, rfl⟩ := spineCells_mem_obj hm
  unfold arrayElemSpecs at hc
  split at hc
  · cases hc
  · rename_i hp
    have hplain : G.plainTy R = true := by cases hR : G.plainTy R <;> simp_all
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨Ess, hmap, rfl⟩ := hc
    obtain ⟨c0, hc0_mem, hc0_sem⟩ := (expand_sem G R hplain k (trunc k hkn W) _).mp hu
    have hc0_filt : c0 ∈ (expand G R).filter nonPrimitiveClause :=
      List.mem_filter.mpr ⟨hc0_mem, clauseSem_nonPrimitive_of_obj hc0_sem⟩
    obtain ⟨es, hes_mem, hce⟩ := mapM_option_mem hmap c0 hc0_filt
    obtain ⟨s, hs_mem, ctr, w, hlk, hw, hmE, hsc_u⟩ := clauseArrayElemSpecs_cell_spec hk hkn hce hc0_sem hh hm
    exact ⟨s, List.mem_flatten.mpr ⟨es, hes_mem, hs_mem⟩, ctr, w, hlk, hw, hmE, hsc_u⟩

theorem typesPathCellsApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h)
    {x y l : Nat} {p q : List String} {u w : Val}
    (hp : p.length ≤ 2) (hq : q.length ≤ 2)
    (hdis : typesPathCellsApart G Γ x p y q = true)
    (hu : HeapKnowledge.readPath h (ρ x) p = some u)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hmu : (Footprints.spineCells h u).contains (some l) = true)
    (hmw : (Footprints.spineCells h w).contains (some l) = true) : False := by
  unfold typesPathCellsApart at hdis
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hdis; cases hdis
  | some Ts =>
    rw [hT] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      simp only [List.all_eq_true] at hdis
      obtain ⟨A, hA, huA⟩ := pathTys_sound he hh (by omega) hT hu
      obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
      have hab := hdis A hA B hB
      unfold tyArrayElemDisjoint at hab
      split at hab
      · rename_i Es₁ Es₂ hE₁ hE₂
        simp only [List.all_eq_true] at hab
        obtain ⟨s₁, hs₁_mem, c₁, v₁, hlk₁, hv₁, hm₁, hsc₁⟩ :=
          arrayElemSpecs_cell_spec (by omega) (Nat.sub_le _ _) hE₁ huA hh hmu
        obtain ⟨s₂, hs₂_mem, c₂, v₂, hlk₂, hv₂, hm₂, hsc₂⟩ :=
          arrayElemSpecs_cell_spec (by omega) (Nat.sub_le _ _) hE₂ hwB hh hmw
        rw [hv₁] at hv₂; cases hv₂
        rw [hlk₁] at hlk₂; cases hlk₂
        have hap := hab s₁ hs₁_mem s₂ hs₂_mem
        simp only [elemSpecsApart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hap
        rcases hap with (hdisj | ⟨hro₁, hex₁⟩) | ⟨hro₂, hex₂⟩
        · exact BranchRefinement.typesDisjoint_sound hdisj hm₁ hm₂
        · obtain ⟨u₀, hu₁, hu₂⟩ := elemWitnessExcluded_sound hex₁ (trunc 0 (by omega) W)
          have hc : c₁ 0 (by omega) (trunc 0 (by omega) W) u₀ := by
            have := hsc₁ u₀; rw [hro₁] at this; exact this.2 rfl hu₁
          exact hu₂ ((hsc₂ u₀).1 hc)
        · obtain ⟨u₀, hu₂, hu₁⟩ := elemWitnessExcluded_sound hex₂ (trunc 0 (by omega) W)
          have hc : c₁ 0 (by omega) (trunc 0 (by omega) W) u₀ := by
            have := hsc₂ u₀; rw [hro₂] at this; exact this.2 rfl hu₂
          exact hu₁ ((hsc₁ u₀).1 hc)
      · cases hab

/-- The path `(x, p)` of an element-cell region (`cells` or `pathCells`). -/
def cellSite : Footprints.Region → Option (Nat × List String)
  | .cells x => some (x, [])
  | .pathCells x p => some (x, p)
  | _ => none

private theorem cellSite_mem {r : Footprints.Region} {x : Nat} {p : List String}
    {ρ : Env} {h : Heap} {l : Nat}
    (hs : cellSite r = some (x, p)) (hm : r.mem ρ h l = true) :
    ∃ u, HeapKnowledge.readPath h (ρ x) p = some u ∧ (Footprints.spineCells h u).contains (some l) = true := by
  cases r with
  | cells y =>
    simp only [cellSite, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨ρ y, rfl, hm⟩
  | pathCells y q =>
    simp only [cellSite, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Footprints.Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) q with
    | none => rw [hr] at hm; cases hm
    | some u => rw [hr] at hm; exact ⟨u, rfl, hm⟩
  | _ => simp [cellSite] at hs

/-- The separation query from type-disjoint array spines at paths of depth at
most 2, bare array element spines against array spines of depth at most 2, and
type-disjoint plain-array element cells at paths of depth at most 2, sound at
any world of budget ≥ 4 (`typeSpineQuery_sound`). -/
@[nospecialize] def typeSpineQuery [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Footprints.SepQuery :=
  ⟨fun r s =>
    let pair := fun (a b : Nat × List String) =>
      decide (a.2.length ≤ 2) && decide (b.2.length ≤ 2) && typesPathSpinesApart G Γ a.1 a.2 b.1 b.2
    let elemPair := fun (x : Nat) (b : Nat × List String) =>
      decide (b.2.length ≤ 2) && typesElemSpinesApart G Γ x b.1 b.2
    let cellPair := fun (a b : Nat × List String) =>
      decide (a.2.length ≤ 2) && decide (b.2.length ≤ 2) && typesPathCellsApart G Γ a.1 a.2 b.1 b.2
    match Footprints.spineSite r, Footprints.spineSite s with
    | some x, some y => pair x y
    | some x, none => match Footprints.selectedSpineSite s with
      | some y => pair x y
      | none => match s with
        | .elemSpines y [] => elemPair y x
        | _ => false
    | none, some y => match Footprints.selectedSpineSite r with
      | some x => pair x y
      | none => match r with
        | .elemSpines x [] => elemPair x y
        | _ => false
    | none, none => match cellSite r, cellSite s with
      | some a, some b => cellPair a b
      | _, _ => false⟩

/-- Direct (zero-hop) type-based separation query for array spines, requiring
only `2 ≤ n` (`directTypeSpineQuery_sound`), used at framed call boundaries.
Lazily precomputes per-slot expanded clauses once per context so repeated
separation checks avoid re-running `expand G` and linear `Γ[x]?` lookups. -/
@[nospecialize] def directTypeSpineQuery [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Footprints.SepQuery :=
  let slotClauses : Thunk (Array (Option (List (PositiveNormalization.Clause (Ty ι))))) :=
    Thunk.mk fun _ => Γ.toArray.map fun A => if G.plainTy A then some (expand G A) else none
  ⟨fun r s =>
    let pair := fun (a b : Nat × List String) =>
      a.2.isEmpty && b.2.isEmpty && a.1 != b.1 &&
      match slotClauses.get[a.1]?, slotClauses.get[b.1]? with
      | some (some cs), some (some ds) => cs.all fun c => ds.all fun d => clausesSpineApart G c d
      | _, _ => false
    match Footprints.spineSite r, Footprints.spineSite s with
    | some x, some y => pair x y
    | some x, none => match Footprints.selectedSpineSite s with
      | some y => pair x y
      | none => false
    | none, some y => match Footprints.selectedSpineSite r with
      | some x => pair x y
      | none => false
    | none, none => false⟩

private theorem directTypeSpinePair_implies [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {x y : Nat}
    (h : (match (Γ.toArray.map fun A => if G.plainTy A then some (expand G A) else none)[x]?,
                (Γ.toArray.map fun A => if G.plainTy A then some (expand G A) else none)[y]? with
          | some (some cs), some (some ds) => cs.all fun c => ds.all fun d => clausesSpineApart G c d
          | _, _ => false) = true) :
    typesPathSpinesApart G Γ x [] y [] = true := by
  simp only [Array.getElem?_map, List.getElem?_toArray] at h
  cases hgx : Γ[x]? with
  | none => rw [hgx] at h; simp at h
  | some A =>
    cases hgy : Γ[y]? with
    | none => rw [hgx, hgy] at h; simp at h
    | some B =>
      rw [hgx, hgy] at h
      simp only [Option.map_some] at h
      cases hpA : G.plainTy A with
      | false => rw [hpA] at h; simp at h
      | true =>
        cases hpB : G.plainTy B with
        | false => rw [hpA, hpB] at h; simp at h
        | true =>
          rw [hpA, hpB] at h
          simp only [↓reduceIte] at h
          simp [typesPathSpinesApart, pathTys, stepPathTys, hgx, hgy, typesSpineApart, hpA, hpB, h]

theorem directTypeSpineQuery_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hρ : RootsOk W ρ) (hn : 2 ≤ n) :
    (directTypeSpineQuery G Γ).Sound ρ h := by
  intro r s l _ hd hr hs
  simp only [directTypeSpineQuery, Thunk.get] at hd
  split at hd
  · rename_i x y hx hy
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
    obtain ⟨⟨⟨hx0, hy0⟩, _⟩, hdis⟩ := hd
    have hdis' := directTypeSpinePair_implies hdis
    obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
    obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
    rw [hx0] at hu; rw [hy0] at hw
    exact typesPathSpinesApart_sound he hh hρ (by simpa using hn) (by simpa using hn) hdis' hu hw hul hwl rfl
  · rename_i x hx _
    split at hd
    · rename_i y hy
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
      obtain ⟨⟨⟨hx0, hy0⟩, _⟩, hdis⟩ := hd
      have hdis' := directTypeSpinePair_implies hdis
      obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
      have hrole := Footprints.spineSite_role hh hρ hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hy hs
      rw [hx0] at hu; rw [hy0] at hw
      exact typesPathSpinesApart_sound he hh hρ (by simpa using hn) (by simpa using hn) hdis' hu hw hul hwl rfl
    · cases hd
  · rename_i y _ hy
    split at hd
    · rename_i x hx
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
      obtain ⟨⟨⟨hx0, hy0⟩, _⟩, hdis⟩ := hd
      have hdis' := directTypeSpinePair_implies hdis
      have hrole := Footprints.spineSite_role hh hρ hy hs
      obtain ⟨u, hu, hul⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
      rw [hx0] at hu; rw [hy0] at hw
      exact typesPathSpinesApart_sound he hh hρ (by simpa using hn) (by simpa using hn) hdis' hu hw hul hwl rfl
    · cases hd
  · cases hd

theorem directTypeSpineQuery_sound_or_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h h' : Heap} {k : Nat} {e v : Tm}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsteps : Steps k h e h' v) (hk : k < n) :
    h' = h ∨ (directTypeSpineQuery G Γ).Sound ρ h := by
  cases k with
  | zero => exact .inl (by cases hsteps; rfl)
  | succ k' => exact .inr (directTypeSpineQuery_sound he hh hρ (by omega))

theorem typeSpineQuery_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h) (hρ : RootsOk W ρ) :
    (typeSpineQuery G Γ).Sound ρ h := by
  intro r s l _ hd hr hs
  simp only [typeSpineQuery] at hd
  split at hd
  · rename_i x y hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
    obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
    exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
  · rename_i x hx _
    split at hd
    · rename_i y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
      have hrole := Footprints.spineSite_role hh hρ hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hy hs
      exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
    · split at hd
      · rename_i y
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
        exact typesElemSpinesApart_sound he hh hρ hd.1 hd.2 hs hu hul
      · cases hd
  · rename_i y _ hy
    split at hd
    · rename_i x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      have hrole := Footprints.spineSite_role hh hρ hy hs
      obtain ⟨u, hu, hul⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
      exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
    · split at hd
      · rename_i x
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
        exact typesElemSpinesApart_sound he hh hρ hd.1 hd.2 hr hw hwl
      · cases hd
  · split at hd
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨u, hu, hmu⟩ := cellSite_mem ha hr
      obtain ⟨w, hw, hmw⟩ := cellSite_mem hb hs
      exact typesPathCellsApart_sound he hh hd.1.1 hd.1.2 hd.2 hu hw hmu hmw
    · cases hd

/-- **A stable field's location holds its value at every exit of a run**
(`stable-first`), normal or thrown: the assertion that each first field
`stableFirst` names holds what it held at the start has the empty support
under the step's context (`stableContext`), which every admissible
transition keeps (`stableContext_holds`), so the tolerant frame at `⊤`
keeps it (`TolerantFrames.frame_run_top`). -/
theorem stableFirst_frame_exc {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W h t}
    {Ξ T : Fam} {Q : Post} {E : Heap → Prop} (he : EnvOk G Γ ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePostExc Ξ T Q E n W h t) :
    SafePostExc Ξ T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h')
      (fun h' => E h' ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h') n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
  let s : TolerantFrames.IndexedHeap := ⟨n + 1, W, h, Nat.succ_pos n, hw, hh⟩
  have hrun := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty) (α := Unit) (I := fun _ => True)
    (P := fun _ ρ h' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h')
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h) (S := fun _ => [])
    (fun _ _ => Footprints.SupportDomain.Supports.of_invariant fun _ _ _ _ _ hc hA =>
      fun x g fs cd o l v hf hx hl hv => hc.1 x (.str g) fs cd o l v hf hx hl (hA x g fs cd o l v hf hx hl hv))
    (fun _ _ => rfl) (Footprints.SepQuery.empty_sound _ _)
    (fun _ _ s' ha => stableContext_holds (s := s) he ha)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => hv) (TolerantFrames.WorldReach.refl W) hw hh hs
  exact SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2 () trivial⟩) (fun _ hq => ⟨hq.1, hq.2 () trivial⟩) hrun

/-- `stableFirst_frame_exc` at a normal-only judgment. -/
theorem stableFirst_frame {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W h t}
    {T : Fam} {Q : Post} (he : EnvOk G Γ ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePost (excOf G) T Q n W h t) :
    SafePost (excOf G) T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h') n W h t :=
  (stableFirst_frame_exc he hw hh (SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) hs)).post

/-- Whether a write of field `fld` of slot `i` keeps a cell fact about
field `g` of slot `s`: a separation fact states the two apart, or `g` is
another key, whatever objects the two slots hold (`write-sibling`: a field
location has one key, the note *Tolerant frames*, (W3)). -/
def writeKeeps (k : Knowledge) (i : Nat) (fld : PropKey) (s : Nat) (g : PropKey) : Bool :=
  let M := Partitions.cls (LinkClasses.closure k.links)
  HeapSeparation.apartBy M k.separation i fld s g || g != fld

/-- A field write preserves a quantified body independent of its index where
its new value satisfies that body too. This also covers an element location
that aliases the written cell; no separation is assumed. -/
def fieldEveryBody (as : List IndexAtom) (chg : Changes) (first : Nat → String → Bool)
    (v : Nat) : BodyClause → Bool
  | .guarded _ _ _ | .either _ _ => false
  | .clause (.either _ _) => false
  | .clause (.atom F) => (F.vars.all fun b => match b with
      | .index | .offset _ | .project _ _ | .parallel _ _ _ _ _ => false
      | _ => true) && bodyKeptBy chg first (.atom F) &&
    match F.mapVars (some ∘ Bound.inst 0 v) with
    | some G => G.vars.all (fun t => termDefined as t && t.keptBy chg first) && entailsKnown as G
    | none => false

def fieldEvery (as : List IndexAtom) (chg : Changes) (first : Nat → String → Bool)
    (v : Nat) (a : IndexAtom) : Bool :=
  match a.fact with
  | .every _ [] start stop body =>
    chg.spine == .keep && start.keptBy chg first && stop.keptBy chg first && body.all (fieldEveryBody as chg first v)
  | _ => false

theorem fieldEvery_holds {as : List IndexAtom} {chg : Changes} {first : Nat → String → Bool}
    {v : Nat} {a : IndexAtom} {ρ : Env} {h : Heap} {l : Nat}
    (he : IndexHolds ε as ρ h) (hc : chg.Holds h (h.set l (ρ v)))
    (hf : FirstKept first ρ h (h.set l (ρ v))) (hlt : l < h.length)
    (ha : a.fact.HoldsAt ε ρ h) (hk : fieldEvery as chg first v a = true) :
    a.fact.HoldsAt ε ρ (h.set l (ρ v)) := by
  unfold fieldEvery at hk
  split at hk
  · rename_i s st0 st1 body hfact
    rw [hfact] at ha ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨hspine, hst0⟩, hst1⟩, hb⟩ := hk
    obtain ⟨w, sto, ls, m0, n, hw, hs, hl, hm0, hn, hall⟩ := ha
    have hl' : (h.set l (ρ v))[sto]?.bind spineEntries = some ls := by
      obtain ⟨u, hu, hue⟩ := Option.bind_eq_some_iff.mp hl
      rw [hc.1 sto u hu (by cases u <;> simp_all [spineEntries, Changes.alters])]; exact hue
    refine ⟨w, sto, ls, m0, n, hw, hs, hl', IndexBound.eval_kept hc hf hst0 hm0, IndexBound.eval_kept hc hf hst1 hn,
      fun j hlo hj B hF => ?_⟩
    have hB := List.all_eq_true.mp hb B hF
    cases B with
    | guarded _ _ _ | either _ _ => cases hB
    | clause F =>
    cases F with
    | either A B => cases hB
    | atom F =>
      simp only [fieldEveryBody, Bool.and_eq_true] at hB
      obtain ⟨⟨hno, hkept⟩, hnew⟩ := hB
      by_cases hloc : ls[j]? = some (some l)
      · split at hnew
        · rename_i G hG
          simp only [Bool.and_eq_true, List.all_eq_true] at hnew
          have hG0 : (IndexFact.linear G).HoldsAt ε ρ h :=
            ⟨fun t ht => termDefined_sound he (hnew.1 t ht).1, entailsKnown_sound he hnew.2⟩
          have hG1 := IndexFact.holdsAt_kept hc hf
            (by simp only [IndexFact.keptBy, Bool.or_eq_true]; exact .inl (List.all_eq_true.mpr fun t ht => (hnew.1 t ht).2)) hG0
          refine (factAt_mapVars hG fun y hy t ht => ?_).mp hG1
          simp only [Function.comp_apply, Option.some.injEq] at ht
          subst ht
          cases y with
          | index => have := List.all_eq_true.mp hno .index hy; contradiction
          | offset d => have := List.all_eq_true.mp hno (.offset d) hy; contradiction
          | project k p => have := List.all_eq_true.mp hno (.project k p) hy; contradiction
          | parallel s p sh k ep => have := List.all_eq_true.mp hno (.parallel s p sh k ep) hy; contradiction
          | elem => simp [Bound.inst, termValue_value, boundValue, elementInt, hloc, hlt]
          | free t => rfl
        · cases hnew
      · refine factAt_monotone (fun y m hky hy => ?_) (fun y m hgy hy => ?_) hkept (hall j hlo hj (.clause (.atom F)) hF)
        · cases y with
          | index => exact hy
          | elem =>
            simp only [boundValue, elementInt] at hy ⊢
            split at hy
            · rename_i l' hl0
              have hne : l ≠ l' := by intro hh; subst hh; exact hloc hl0
              simpa only [List.getElem?_set_ne hne] using hy
            · exact hy
          | project k p =>
            simp only [boundValue] at hy ⊢
            split at hy
            · rename_i l' hl0
              have hne : l ≠ l' := by intro hh; subst hh; exact hloc hl0
              rw [List.getElem?_set_ne hne]
              obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp hy
              exact Option.bind_eq_some_iff.mpr ⟨u, hu, termValue_kept hc firstKept_none hky ht⟩
            · cases hy
          | parallel _ _ _ _ _ | offset _ => simp [Bound.keptBy] at hky
          | free t => exact termValue_kept (ε := ε) hc hf hky hy
        · cases y with
          | index | elem | parallel _ _ _ _ _ | offset _ => simp [Bound.grownBy] at hgy
          | project _ _ | free _ => simp [Bound.grownBy, Term.grownBy, hspine] at hgy
  · cases hk


end Verification.HeapExpressionRules
