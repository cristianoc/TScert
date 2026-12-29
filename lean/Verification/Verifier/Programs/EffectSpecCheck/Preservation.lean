module

public import Verification.Verifier.Programs.EffectSpecCheck.Defs

@[expose] public section

namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

/-! ## Spine-growth and preservation helpers -/

/-- Whether `spec` guarantees every array and view spine in the entry heap
changes at most by `grow`, establishing `CellsFrom initial h v` for entry
paths. -/
def specSpinesGrow (spec : CallEffects.EffectSpec) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow || (!R.bound.arraySpine && !R.bound.viewSpine)

theorem cellsFrom_of_specSpinesGrow {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} (hsg : specSpinesGrow spec = true)
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwf : spec.wf = true) (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    {v : Tm} (hv : RefsOk W₀ v) :
    CellsFrom initial h v := by
  simp only [specSpinesGrow, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m b, roleAt W₀ s = some ⟨.spine (.view f m b), o⟩) →
      (spec.bnd (WorldPreds.ofWorld W₀) entry initial s).le .grow = true := by
    intro s hs hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem (WorldPreds.ofWorld W₀) entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hle | ⟨hna, hnv⟩
      · exact hle
      · cases hr : e.1 with
        | base r =>
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | reach x acc =>
          have hwfE : (EffectRegion.reach x acc).wf = true := by
            have := List.all_eq_true.mp hwf e he; rwa [hr] at this
          obtain ⟨-, role, hrole, hbd, -⟩ := reachMem_role hok₀ hρ₀ hwfE (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | fields =>
          simp only [hr, EffectRegion.mem, WorldPreds.ofWorld, isFieldLoc] at hme
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hme; cases hme
          · rw [hv'] at hme; cases hme
        | modState =>
          simp only [EffectRegion.bound, hr, KindSet.all] at hna
          cases hna
    unfold EffectSpec.bnd
    cases hf : spec.cov (WorldPreds.ofWorld W₀) entry initial s with
    | nil => exact hdflt
    | cons x xs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m b, roleAt W₀ s = some ⟨.spine (.view f m b), o⟩) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, b, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, b, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s ⟨.spine .array, o⟩ ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s ⟨.spine (.view f m b), o⟩ hv'
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
    · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hch ⊢
      obtain ⟨c', hc', rfl⟩ := hch
      rcases hview c' hc' with h1 | h2
      · exact ⟨c', h1, rfl⟩
      · omega
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W₀ s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check_spine (.inl ⟨owner, hrs⟩) (by simpa [fieldsOf, ho] using hc)
              | view f m b => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check_spine (.inr ⟨ov, f, m, bv, hov⟩) hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

/-- Whether a step footprint `Φ` changes array and view spines at most by
`extend` (preserving `FreshRegionAt`, `FreshCells`, and `CellsFrom`). -/
def stepSpinesExtend (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ.le .extend || (!r.cats.array && !r.cats.view)

/-- Whether a step footprint `Φ` (together with its normal-exit `posts`) keeps
every array and view spine's element locations among its entry locations and
freshly allocated locations (`Arr.Within` / `Change.grow` / `spineWithin`). -/
def stepSpinesWithin (Φ : Footprint) (posts : List Parity.FormulaSchema := []) : Bool :=
  Φ.all fun (r, δ) =>
    δ.le .grow || (!r.cats.array && !r.cats.view) ||
    match r with
    | .field x k => k == arraySpineKey && posts.contains (.operation (.spineWithin x))
    | _ => false

theorem stepSpinesWithin_of_extend {Φ : Footprint} {posts : List Parity.FormulaSchema}
    (h : stepSpinesExtend Φ = true) : stepSpinesWithin Φ posts = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.or_eq_true] at h1 ⊢
  rcases h1 with hle | hcat
  · exact .inl (.inl (by cases h2 : e.2 <;> simp [h2, Change.le, Change.rank] at hle ⊢))
  · exact .inl (.inr hcat)

/-- Whether a step footprint `Φ` leaves `cellKey` (`"value"`) fields
unchanged (preserving `orFreshCell` across calls and array writes). -/
def stepKeepsCellKey (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) =>
    δ == .keep ||
    (r.bound.inter (Footprints.slotBound cellKey)).isEmpty ||
    r.keysApart (.field 0 cellKey)

theorem freshRegionAt_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') (hf : FreshRegionAt b h v) :
    FreshRegionAt b h' v := by
  obtain ⟨⟨s, ls, hs, hle, hls, hcells⟩, hclean⟩ := hf
  refine ⟨?_, hclean⟩
  obtain ⟨w', hw', hch⟩ := hp.2 s (.arr ls) hls
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact ⟨s, ls, hs, hle, hw', hcells⟩
  · have h1 := List.all_eq_true.mp hse (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hleE | ⟨hna, -⟩
    · have hex := hδ.mono hleE
      rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, hxeq, rfl, hextra, -⟩
      · exact ⟨s, ls, hs, hle, hw', hcells⟩
      · simp [isArr] at hna
      · cases hxeq
        refine ⟨s, ls ++ extra, hs, hle, hw', fun c hc => ?_⟩
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hcells c hc
        · exact Nat.le_trans hbm (hextra c hc)
    · have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hls).1
      have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
      simp only [Region.mem, hls, Selector.selects, contentsCategory, Selector.has] at hcat
      rw [hna] at hcat; cases hcat

theorem freshRegionAt_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshRegionAt b h v) :
    FreshRegionAt b h' v := by
  obtain ⟨⟨s, ls, hs, hle, hls, hcells⟩, hclean⟩ := hf
  refine ⟨?_, hclean⟩
  obtain ⟨w', hw', hch⟩ := hp.2 s (.arr ls) hls
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact ⟨s, ls, hs, hle, hw', hcells⟩
  · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with (hleG | ⟨hna, -⟩) | hspec
    · have hgr := hδ.mono hleG
      rcases hgr with rfl | ⟨ls₁, ls', hxeq, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨_, _, _, _, hxeq, -⟩
      · exact ⟨s, ls, hs, hle, hw', hcells⟩
      · cases hxeq
        refine ⟨s, ls', hs, hle, hw', fun c hc => ?_⟩
        rcases hloc c hc with h_in | h_ge
        · exact hcells c h_in
        · exact Nat.le_trans hbm h_ge
      · simp [isArr] at hna'
      · cases hxeq
    · have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hls).1
      have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
      simp only [Region.mem, hls, Selector.selects, contentsCategory, Selector.has] at hcat
      rw [hna] at hcat; cases hcat
    · cases r with
      | field x k =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
        obtain ⟨rfl, hpost_in⟩ := hspec
        have hsp : spineOf (σ x) = some s := by
          simp only [Region.mem, beq_iff_eq] at hrm
          cases hlk : (fieldsOf (σ x)).lookup arraySpineKey with
          | none => rw [hlk] at hrm; cases hrm
          | some s' =>
            rw [hlk] at hrm; simp only [Option.some.injEq] at hrm; subst hrm
            exact hlk
        obtain ⟨ls', hls', hloc⟩ := hsw x hpost_in s ls hsp hls
        refine ⟨s, ls', hs, hle, hls', fun c hc => ?_⟩
        rcases hloc c hc with h_in | h_ge
        · exact hcells c h_in
        · exact Nat.le_trans hbm h_ge
      | _ => simp at hspec

theorem freshCells_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw', Option.bind_some] at hc
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simp [entriesAt, hw, hc])
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hold c (by simp [entriesAt, hw, hc])
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc
          rcases hc with hc | hc
          · exact hold c (by simp [entriesAt, hw, spineEntries, hc])
          · exact Nat.le_trans hbm (hextra c hc)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc
  simp only [spineCells, List.mem_append] at hc
  rcases hc with hc | hc
  · cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      rw [ho] at hc
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array =>
                exact check (.inl ⟨owner, hrs⟩) (fun c' hc' => hf c' (by simp [spineCells, fieldsOf, ho, hc'])) c hc
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      rw [hd] at hc
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩)
            (fun c' hc' => hf c' (by simp [spineCells, HeapKnowledge.descriptorSpine, hc'])) c hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem cellsFrom_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hcf : CellsFrom initial h v) :
    CellsFrom initial h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw, hw', Option.bind_some] at hc ⊢
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hc
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hc
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc ⊢
          rcases hc with hc | hc
          · exact hc
          · have := hextra c hc; omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc hlt0
  apply hcf c _ hlt0
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check (.inl ⟨owner, hrs⟩) c hlt0 (by simpa [fieldsOf, ho] using hc)
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) c hlt0 hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem orFreshPath_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {xVal v : Val} {q : List String}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hof : OrFreshPath initial h xVal q v) :
    OrFreshPath initial h' xVal q v := by
  rcases hof with ⟨hrp, hcf⟩ | ⟨hsp, hfc⟩
  · exact .inl ⟨hrp, cellsFrom_of_stepSpinesExtend hse hbm hok hσ hv hp hcf⟩
  · exact .inr ⟨hsp, freshCells_of_stepSpinesExtend hse hbm hok hσ hv hp hfc⟩

theorem cellKey_kept_of_stepKeepsCellKey {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {c : Val} {loc : Nat} {v : Val}
    (hkc : stepKeepsCellKey Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hc_ok : RefsOk W c) (hlk : (fieldsOf c).lookup cellKey = some loc) (hget : h[loc]? = some v)
    (hp : Post Φ σ h h') : h'[loc]? = some v := by
  have hrole : (∃ o, roleAt W loc = some ⟨.field cellKey, o⟩) ∨ (∃ o, roleAt W loc = some ⟨.cell cellKey, o⟩) := by
    cases c with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := hc_ok _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hr : roleAt W loc with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        cases r with
        | mk base owner =>
          cases base with
          | field k => rw [hr] at hsr; exact .inl ⟨owner, by rw [hsr.1]⟩
          | cell k => rw [hr] at hsr; exact .inr ⟨owner, by rw [hsr.1]⟩
          | spine sp =>
            cases sp with
            | array => rw [hr] at hsr; simp [SlotRole, cellKey, arraySpineKey] at hsr
            | view _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
          | elem | identity => rw [hr] at hsr; simp [SlotRole] at hsr
    | _ => simp [fieldsOf] at hlk
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨v', hv', hch⟩ := hp.2 loc v hget
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact hv'
  · have h1 := List.all_eq_true.mp hkc (r, δ) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | hbd) | hka
    · cases hδ; exact hv'
    · obtain ⟨role, hrole', hkind⟩ := Region.bound_sound hok hσ r hlt hrm
      rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains ({ base := .field cellKey, owner := o } : Role).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains ({ base := .cell cellKey, owner := o } : Role).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
    · unfold Region.keysApart at hka
      split at hka
      · rename_i a c' ha hc'
        have hc_eq : c' = cellKey := by
          simp only [Region.key?, cellKey, arraySpineKey] at hc'
          exact (Option.some.inj hc').symm
        subst hc_eq
        obtain ⟨role, hrole', hrk⟩ := Region.key_sound hok hσ r ha hrm
        rcases hrole with ⟨_, hr'⟩ | ⟨_, hr'⟩
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
      · cases hka

/-! ## Fresh array wrapper construction lemma -/

theorem steps_makeArrObj_freshRegion {k : Nat} {h h' : Heap} {ls : List (Option Nat)} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hls : ∀ loc, some loc ∈ ls → b ≤ loc)
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    FreshRegionAt b h' v := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (by rfl : isVal (.arr ls) = true))
      | succ j =>
        cases j with
        | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨⟨h.length, ls, ?_, hbm, ?_, hls⟩, fun k l hlk => ?_⟩
        · simp [spineOf, fieldsOf, slots]
        · simp
        · simp only [fieldsOf, slots, List.lookup] at hlk
          by_cases h1 : k == arraySpineKey
          · exact .inl (beq_iff_eq.mp h1)
          · simp only [h1] at hlk
            by_cases h2 : k == CallArguments.protoField
            · exact .inr (beq_iff_eq.mp h2)
            · simp [h2] at hlk
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

theorem steps_letArrObj_freshRegion {k : Nat} {h h' : Heap} {args : List Tm} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    FreshRegionAt b h' v := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh h1 hu
  have hlen1 : h.length ≤ h₁.length := by
    have key : ∀ {j a c t₁ t₂}, Steps j a t₁ c t₂ → a.length ≤ c.length := by
      intro j a c t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact steps_makeArrObj_freshRegion (Nat.le_trans hbm hlen1) (fun loc hl => Nat.le_trans hbm (hls loc hl).1) hpval hv h2

theorem steps_length_le_local {j : Nat} {a c : Heap} {t₁ t₂ : Tm} (hr : Steps j a t₁ c t₂) :
    a.length ≤ c.length := by
  induction hr with
  | refl => exact Nat.le_refl _
  | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih

/-- Evaluating `.makeAt .absent [arraySpineKey, protoField] [.arr ls, pval]` with fresh
element cells yields `ConfinedOrFreshArr`. -/
theorem steps_makeArrObj_confinedOrFreshArr {k n₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {ls : List (Option Nat)} {pval : Tm} {v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hls : ∀ loc, some loc ∈ ls → b ≤ loc)
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    ConfinedOrFreshArr b W₀ h' v := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (by simp [isVal]))
      | succ idx' =>
        cases idx' with
        | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨?_, ?_, ?_⟩
        · intro key loc hkl
          simp only [fieldsOf, slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkl
          rcases hkl with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact .inl hbm
          · exact .inl (by omega)
        · intro s hs; simp [HeapKnowledge.descriptorSpine] at hs
        · intro loc hloc
          simp only [spineCells, fieldsOf, slots, List.lookup, beq_self_eq_true,
            HeapKnowledge.descriptorSpine, entriesAt, List.append_nil] at hloc
          have hget : (h ++ [.arr ls, pval] ++ [.nul])[h.length]? = some (.arr ls) := by simp
          rw [hget] at hloc
          simp only [Option.bind_some, spineEntries, Option.getD_some] at hloc
          exact .inl (hls loc hloc)
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.letE (.arrLit args) (.makeAt .absent [arraySpineKey, protoField] [.var 0, pval])`
yields `ConfinedOrFreshArr`. -/
theorem steps_letArrObj_confinedOrFreshArr {k n₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {args : List Tm} {pval : Tm} {v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    ConfinedOrFreshArr b W₀ h' v := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh h1 hu
  have hlen1 := steps_length_le_local h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact steps_makeArrObj_confinedOrFreshArr (Nat.le_trans hbm hlen1) (fun loc hl => Nat.le_trans hbm (hls loc hl).1) hpval hv h2

/-- Invoking a bound method object `.objAt fs (.bound rawFn v []) oid` forwards to
`.invoke rawFn v args`, so it inherits `ConfinedGetPair`. -/
theorem steps_callBound_confinedGetPair {n₀ : Nat} {m₀ : Nat} {W₀ : WorldT n₀}
    {fs : List (PropKey × Nat)} {oid : Nat} {rawFn v : Val}
    (hv : isVal v = true) (hgp : ConfinedGetPair m₀ W₀ rawFn v) :
    ConfinedGetPair m₀ W₀ (.objAt fs (.bound rawFn v []) oid) v := by
  intro m
  induction m with
  | zero =>
    intro h1 h2 args u _ hst hu
    cases hst; simp [isVal] at hu
  | succ m ih =>
    intro h1 h2 args u hm hst hu
    cases hst with
    | next hs hrest =>
      have hlen1 : m₀ ≤ _ := Nat.le_trans hm (Footprints.step_length_le hs)
      cases hs with
      | callL hs1 => exact absurd hs1 (value_no_step (by simp [isVal]))
      | callRecv _ hs1 => exact absurd hs1 (value_no_step hv)
      | callArg _ _ _ _ => exact ih _ h2 _ u hlen1 hrest hu
      | callSpread _ _ _ _ _ => exact ih _ h2 _ u hlen1 hrest hu
      | callBound _ _ => exact hgp m h1 h2 args u hm hrest hu

/-- Evaluating `boundMemberTerm (.str "get") r` on a `ConfinedNested` object `v`
yields a bound method satisfying `ConfinedGetPair`. -/
theorem steps_letE_boundMember_confinedGetPair {k n₀ m₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {v u : Val} (hm : m₀ ≤ h.length) (hv : isVal v = true) (hscp : Scoped 0 v)
    (hmn : ConfinedNested m₀ W₀ v) (hu : isVal u = true)
    (hst : Steps k h (.letE (.readAt (.str "get") v) (.makeAt (.bound (.var 0) v []) [] [])) h' u) :
    ConfinedGetPair m₀ W₀ u v := by
  obtain ⟨k₁, k₂, h₁, rawFn, hraw, h1, h2⟩ := steps_letE_split_local hu hst
  have hgp_raw := hmn.2 k₁ h h₁ rawFn hm h1 hraw
  simp only [subst, substArgs_eq_map, List.map_nil, subst_above hscp (Nat.zero_le 0)] at h2
  cases h2 with
  | refl => simp [isVal] at hu
  | next hs hrest =>
    cases hs with
    | makeArg ha _ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h₁.length []) (.bound rawFn v []) (h₁.length + 0)) = true := rfl
      cases hrest with
      | refl => exact steps_callBound_confinedGetPair hv hgp_raw
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.makeAt .absent [cellKey] [u]` where `u` is a value allocates a
fresh cell object holding `u` at `cellKey`. -/
theorem steps_makeCell_fresh {k : Nat} {h h' : Heap} {u v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hu : isVal u = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [cellKey] [u]) h' v) :
    FreshObjectAt b v ∧ ∃ loc, (fieldsOf v).lookup cellKey = some loc ∧ h'[loc]? = some u := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hu)
      | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [cellKey]) .absent (h.length + 1)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨⟨⟨slots h.length [cellKey], .absent, h.length + 1, rfl⟩, fun loc hloc => ?_⟩,
          h.length, ?_, ?_⟩
        · simp only [ownOf, fieldsOf, slots, List.map_cons, List.map_nil, List.mem_singleton] at hloc
          subst hloc; exact hbm
        · simp [fieldsOf, slots]
        · simp
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.readAt cellKey c` where `c` has `cellKey` at `loc` with `h[loc]? = some u`
returns `u` without changing the heap. -/
theorem steps_readCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hhv : Confinement.HeapVals h) (hc : isVal c = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hget : h[loc]? = some u) (hv : isVal v = true)
    (hst : Steps k h (.readAt cellKey c) h' v) : h' = h ∧ v = u := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | readC hs1 => exact absurd hs1 (value_no_step hc)
      | readField hfd hlu =>
        rw [hlk] at hfd; cases hfd
        rw [hget] at hlu; cases hlu
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (hhv loc u hget))
      | readProto hnone _ _ => rw [hlk] at hnone; cases hnone
      | readMissing hnone _ => rw [hlk] at hnone; cases hnone
  | _ => simp [fieldsOf] at hlk

/-- Evaluating `.writeAt cellKey c u` where `c` is an object with `cellKey` at `loc`
modifies ONLY `loc` to `u` and returns `.nul`. -/
theorem steps_writeCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true)
    (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hv : isVal v = true)
    (hst : Steps k h (.writeAt cellKey c u) h' v) :
    h' = h.set loc u ∧ v = .nul := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        rw [hlk] at hfd; cases hfd
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-! ## Module-confined preservation helpers -/

private theorem slots_snd_ge : ∀ (base : Nat) (ns : List PropKey) (p : PropKey × Nat),
    p ∈ slots base ns → base ≤ p.2
  | _, [], _, h => by simp [slots] at h
  | base, _ :: ns, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (slots_snd_ge (base + 1) ns p h)

/-- Evaluating `.makeAt .absent ns args` to a value allocates every field
location at or above `h.length`, hence `ConfinedOrFresh m₀ W₀ v` whenever
`m₀ ≤ h.length`. -/
theorem steps_makeAt_freshObject :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val} {m₀ : Nat},
      m₀ ≤ h.length → Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      FreshObjectAt m₀ v
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, h, h', ns, args, v, m₀, hle, .next hs hrest, hv => by
    have hlen := Footprints.step_length_le hs
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_freshObject (Nat.le_trans hle hlen) hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl =>
        refine ⟨⟨slots h.length ns, .absent, h.length + args.length, rfl⟩, fun l hl => ?_⟩
        obtain ⟨⟨key, l'⟩, hkl, rfl⟩ := List.mem_map.mp hl
        exact Nat.le_trans hle (slots_snd_ge h.length ns (key, l') hkl)
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

private theorem slots_snd_lt : ∀ (base : Nat) (ns : List PropKey) (p : PropKey × Nat),
    p ∈ slots base ns → p.2 < base + ns.length
  | _, [], _, h => by simp [slots] at h
  | base, _ :: ns, p, h => by
    simp only [slots, List.mem_cons, List.length_cons] at h ⊢
    rcases h with rfl | h
    · omega
    · have := slots_snd_lt (base + 1) ns p h; omega

theorem steps_makeAt_freshArrFields {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val} {b : Nat}
    (hle : b ≤ h.length)
    (hvals : ∀ a ∈ args, isVal a = true)
    (hfa : ∀ a ∈ args, FreshRegionAt b h a ∨ (fieldsOf a = [] ∧ HeapKnowledge.descriptorSpine a = none))
    (hst : Steps k h (.makeAt .absent ns args) h' v) (hv : isVal v = true) :
    FreshArrFieldsAt b h' v := by
  cases k with
  | zero => cases hst; simp [isVal] at hv
  | succ k' =>
    cases hst with
    | next hs hrest =>
      cases hs with
      | makeArg ha _ hst_e =>
        exact absurd hst_e (value_no_step (hvals _ (List.mem_of_getElem? ha)))
      | makeFields _ hlen_eq =>
        cases hrest with
        | next hs2 _ => exact absurd hs2 (value_no_step rfl)
        | refl =>
          refine ⟨⟨⟨slots h.length ns, .absent, h.length + args.length, rfl⟩, fun l hl => ?_⟩, fun key l u hlk hget => ?_⟩
          · obtain ⟨⟨key', l'⟩, hkl, rfl⟩ := List.mem_map.mp hl
            exact Nat.le_trans hle (slots_snd_ge h.length ns (key', l') hkl)
          · have hmem_kl := mem_of_lookup_some hlk
            have hge : h.length ≤ l := slots_snd_ge h.length ns (key, l) hmem_kl
            have hlt1 : l < (h ++ args).length := by
              have := slots_snd_lt h.length ns (key, l) hmem_kl
              rw [List.length_append, ← hlen_eq]; exact this
            rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge] at hget
            have hu_mem : u ∈ args := List.mem_of_getElem? hget
            rcases hfa u hu_mem with ⟨⟨sp, ls, hsp, hsp_ge, hls, hcs⟩, hclean⟩ | hin
            · have hsp_lt : sp < h.length := (List.getElem?_eq_some_iff.mp hls).1
              have hsp_lt1 : sp < (h ++ args).length := by rw [List.length_append]; omega
              exact .inl ⟨⟨sp, ls, hsp, hsp_ge, by rw [List.getElem?_append_left hsp_lt1, List.getElem?_append_left hsp_lt]; exact hls, hcs⟩, hclean⟩
            · exact .inr hin

theorem steps_makeAt_noDescriptor :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val},
      Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      HeapKnowledge.descriptorSpine v = none
  | 0, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, _, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_noDescriptor hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl => rfl
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

theorem steps_makeAt_confinedOrFresh {n₀ : Nat} {W₀ : WorldT n₀} :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val} {m₀ : Nat},
      m₀ ≤ h.length → Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      ConfinedOrFresh m₀ W₀ v
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, h, h', ns, args, v, m₀, hle, .next hs hrest, hv => by
    have hlen := Footprints.step_length_le hs
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_confinedOrFresh (Nat.le_trans hle hlen) hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl =>
        intro key l hkl
        simp only [fieldsOf] at hkl
        exact .inl (Nat.le_trans hle (slots_snd_ge h.length ns (key, l) hkl))
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

/-- `stepSpinesWithin` preserves `ConfinedOrFreshArr` (existing element cells
stay confined or `≥ m₀`, and any newly listed cells are `≥ h.length ≥ m₀`). -/
theorem confinedOrFreshArr_of_stepSpinesWithin {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ : Env} {m₀ : Nat} {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : m₀ ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : ConfinedOrFreshArr m₀ W₀ h v) :
    ConfinedOrFreshArr m₀ W₀ h' v := by
  refine ⟨hf.1, hf.2.1, fun l hl => ?_⟩
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → m₀ ≤ c ∨ isConfined W₀ c = true) →
      ∀ c, some c ∈ entriesAt h' (some s) → m₀ ≤ c ∨ isConfined W₀ c = true := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · exact hold c' (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' =>
              rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
        | _ => cases hspec
  unfold spineCells at hl
  rcases List.mem_append.mp hl with hl | hl
  · cases hsp : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hsp] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hsp] at hl
      have hsr : SlotRole arraySpineKey (roleAt W s) := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hv
          simp only [fieldsOf] at hsp
          exact hv (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
        | _ => rw [hv0] at hsp; simp [fieldsOf] at hsp
      have hsp' : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
        cases hrl : roleAt W s with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          cases role with
          | mk b o =>
            cases b with
            | spine f =>
              cases f with
              | array => exact ⟨o, rfl⟩
              | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      exact check (.inl hsp') (fun c hc => hf.2.2 c (List.mem_append.mpr (.inl (by rw [hsp]; exact hc)))) l hl
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hd hv
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) (fun c hc => hf.2.2 c (List.mem_append.mpr (.inr (by simp [hv0, HeapKnowledge.descriptorSpine, hc])))) l hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => rw [hv0] at hd; simp [HeapKnowledge.descriptorSpine] at hd

/-- `stepSpinesExtend` preserves `ConfinedOrFreshArr` (existing element cells
stay confined or `≥ m₀`, and any newly appended cells are `≥ h.length ≥ m₀`). -/
theorem confinedOrFreshArr_of_stepSpinesExtend {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ : Env} {m₀ : Nat} {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : m₀ ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hf : ConfinedOrFreshArr m₀ W₀ h v) :
    ConfinedOrFreshArr m₀ W₀ h' v :=
  confinedOrFreshArr_of_stepSpinesWithin (stepSpinesWithin_of_extend (posts := []) hse)
    hbm hok hσ hv hp (fun _ h => by cases h) hf

/-- `stepSpinesWithin` preserves `FreshCells` (every element cell stays `≥ b`). -/
theorem freshCells_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · exact hold c' (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' => rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
        | _ => cases hspec
  intro l hl
  unfold spineCells at hl
  rcases List.mem_append.mp hl with hl | hl
  · cases hsp : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hsp] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hsp] at hl
      have hsr : SlotRole arraySpineKey (roleAt W s) := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hv; simp only [fieldsOf] at hsp
          exact hv (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
        | _ => rw [hv0] at hsp; simp [fieldsOf] at hsp
      have hsp' : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
        cases hrl : roleAt W s with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          cases role with
          | mk b o =>
            cases b with
            | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      exact check (.inl hsp') (fun c hc => hf c (List.mem_append.mpr (.inl (by rw [hsp]; exact hc)))) l hl
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hd hv
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) (fun c hc => hf c (List.mem_append.mpr (.inr (by simp [hv0, HeapKnowledge.descriptorSpine, hc])))) l hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => rw [hv0] at hd; simp [HeapKnowledge.descriptorSpine] at hd

/-- `stepSpinesWithin` preserves `CellsFrom` (any element cell `< initial.length`
present in `h'` was already present in `h`, hence in `initial`). -/
theorem cellsFrom_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hcf : CellsFrom initial h v) :
    CellsFrom initial h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · simpa [entriesAt, hw, hw'] using hc
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · simpa [entriesAt, hw, hw'] using hc
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' => rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
        | _ => cases hspec
  intro c hc hlt0
  apply hcf c _ hlt0
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check (.inl ⟨owner, hrs⟩) c hlt0 (by simpa [fieldsOf, ho] using hc)
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) c hlt0 hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem orFreshPath_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema}
    {xVal v : Val} {q : List String}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hof : OrFreshPath initial h xVal q v) :
    OrFreshPath initial h' xVal q v := by
  rcases hof with ⟨hrp, hcf⟩ | ⟨hsp, hfc⟩
  · exact .inl ⟨hrp, cellsFrom_of_stepSpinesWithin hsw_check hbm hok hσ hv hp hsw hcf⟩
  · exact .inr ⟨hsp, freshCells_of_stepSpinesWithin hsw_check hbm hok hσ hv hp hsw hfc⟩

/-- Whether a step footprint `Φ` leaves every own field, cell, and array-spine
location unchanged, preserving `readPath` along non-empty field paths. -/
def stepKeepsFields (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ == .keep || (!r.bound.field && !r.bound.cell && !r.bound.arraySpine)

theorem readPath_eq_of_stepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint}
    (hkf : stepKeepsFields Φ = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') :
    ∀ {q : List String} {v : Val}, RefsOk W v →
      HeapKnowledge.readPath h' v q = HeapKnowledge.readPath h v q
  | [], _, _ => rfl
  | f :: rest, v, hv => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hsr : SlotRole (.str f) (roleAt W loc) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        cases hrl : roleAt W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hlt : loc < h.length := by
            have := roleAt_lt hrl
            have hlen : h.length = (entries W).length := by simpa using hok.1.1
            omega
          obtain ⟨u, hu, -, hru⟩ := hok.2 loc role hrl
          obtain ⟨u', hu', hch⟩ := hp.2 loc u hu
          have heq : u' = u := by
            rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
            · rfl
            · have h1 := List.all_eq_true.mp hkf (r, δ) hmem
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
              rcases h1 with rfl | ⟨⟨hnf, hnc⟩, hna⟩
              · exact hδ
              · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
                rw [hrl] at hr'; cases hr'
                cases role with
                | mk b o =>
                  cases b with
                  | field _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
                  | cell _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
                  | spine sf =>
                    cases sf with
                    | array => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hna] at hbd; cases hbd
                    | view _ _ _ => simp [SlotRole] at hsr
                  | elem | identity => simp [SlotRole] at hsr
          subst heq
          simp only [hu, hu']
          exact readPath_eq_of_stepKeepsFields hkf hok hσ hp hru
    | _ => rfl

theorem field_kept_of_stepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : stepKeepsFields Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hp : Post Φ σ h h') (hlk : (fieldsOf v).lookup k = some loc) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hp.2 loc u hu
      have heq : u' = u := by
        rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
        · rfl
        · have h1 := List.all_eq_true.mp hkf (r, δ) hmem
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with rfl | ⟨⟨hnf, hnc⟩, hna⟩
          · exact hδ
          · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
            rw [hrl] at hr'; cases hr'
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
              | cell _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
              | spine sf =>
                cases sf with
                | array => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hna] at hbd; cases hbd
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr
      rw [hu', heq, hu]
  | _ => simp [fieldsOf] at hlk

theorem freshArrFieldsAt_of_field_kept {b : Nat} {h h' : Heap} {v : Val}
    (hfk : ∀ k l, (fieldsOf v).lookup k = some l → h'[l]? = h[l]?)
    (hfa : ∀ u, FreshRegionAt b h u → FreshRegionAt b h' u)
    (hf : FreshArrFieldsAt b h v) : FreshArrFieldsAt b h' v :=
  ⟨hf.1, fun k l u hlk hget' =>
    (hf.2 k l u hlk (by rwa [← hfk k l hlk])).imp (hfa u) id⟩

theorem freshArrFieldsAt_of_within_noFields {n : Nat} {W : WorldT n} {σ : Env}
    {b : Nat} {h h' : Heap} {Φ : Footprint} {v : Val}
    (hsw : stepSpinesWithin Φ = true)
    (hnoF : Φ.all (fun (r, δ) => δ == .keep || (!r.bound.field && !r.bound.cell)) = true)
    (hbm : b ≤ h.length) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hp : Post Φ σ h h')
    (hf : FreshArrFieldsAt b h v) : FreshArrFieldsAt b h' v := by
  refine ⟨hf.1, fun k loc u' hlk hget' => ?_⟩
  cases hrx : v with
  | objAt fs cd oid =>
    rw [hrx] at hlk hv hf
    simp only [fieldsOf] at hlk
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, hcu, -⟩ := hok.2 loc role hrl
      obtain ⟨u'', hu'', hch⟩ := hp.2 loc u hu
      have hu'_eq : u' = u'' := Option.some.inj (hget'.symm.trans hu'')
      subst hu'_eq
      rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
      · exact (hf.2 k loc u' hlk hu).imp
          (freshRegionAt_of_stepSpinesWithin hsw hbm hok hσ hp (fun _ h => by cases h)) id
      · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
        rw [hrl] at hr'; cases hr'
        cases role with
        | mk base o =>
          cases base with
          | field _ =>
            have h1 := List.all_eq_true.mp hnoF (r, δ) hmem
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
            rcases h1 with rfl | ⟨hnf, -⟩
            · cases hδ
              exact (hf.2 k loc u' hlk hu).imp
                (freshRegionAt_of_stepSpinesWithin hsw hbm hok hσ hp (fun _ h => by cases h)) id
            · simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
          | cell _ =>
            have h1 := List.all_eq_true.mp hnoF (r, δ) hmem
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
            rcases h1 with rfl | ⟨-, hnc⟩
            · cases hδ
              exact (hf.2 k loc u' hlk hu).imp
                (freshRegionAt_of_stepSpinesWithin hsw hbm hok hσ hp (fun _ h => by cases h)) id
            · simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
          | spine sf =>
            cases sf with
            | array =>
              obtain ⟨ls, rfl⟩ := hcu
              have h1 := List.all_eq_true.mp hsw (r, δ) hmem
              simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
              rcases h1 with (hle | ⟨hna, -⟩) | hspec
              · have hgr := hδ.mono hle
                rcases hgr with rfl | ⟨_, ls', hxeq, rfl, -⟩ | ⟨-, hna', -⟩ | ⟨_, _, _, _, hxeq, -⟩
                · exact .inr ⟨rfl, rfl⟩
                · exact .inr ⟨rfl, rfl⟩
                · simp [isArr] at hna'
                · cases hxeq
              · have hcat := intrinsicClasses_ok hok hσ r r.cats loc rfl hrm hlt
                simp only [Region.mem, hu, Selector.selects, contentsCategory, Selector.has] at hcat
                rw [hna] at hcat; cases hcat
              · cases r <;> simp at hspec
            | view _ _ _ => simp [SlotRole] at hsr
          | elem | identity => simp [SlotRole] at hsr
  | _ => rw [hrx] at hlk; simp [fieldsOf] at hlk

/-! ### Preservation lemmas for callee `EffectSpec` steps -/

/-- Whether a callee `EffectSpec` changes array and view spines at most by `extend`. -/
def specStepSpinesExtend (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt.le .extend &&
  csp.entries.all fun (R, δ) => δ.le .extend || (!R.bound.arraySpine && !R.bound.viewSpine)

/-- Whether a callee `EffectSpec` changes array and view spines at most by `grow`. -/
def specStepSpinesWithin (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && specSpinesGrow csp

/-- Whether a callee `EffectSpec` leaves every non-confined (`owner = none`)
array or view spine unchanged (e.g. `Effects<{ "@state": "any" }>`). -/
def specStepSpinesKeepNonConfined (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) =>
    δ == .keep || R == .modState || (!R.bound.arraySpine && !R.bound.viewSpine)

/-- Whether a callee `EffectSpec` leaves every `cellKey` (`"value"`) location unchanged. -/
def specStepKeepsCellKey (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) =>
    δ == .keep ||
    (R.bound.inter (Footprints.slotBound cellKey)).isEmpty ||
    match R with
    | .base r => r.keysApart (.field 0 cellKey)
    | _ => false

/-- Whether a step footprint leaves every own field and cell unchanged. -/
def stepKeepsOwnFields (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ == .keep || (!r.bound.field && !r.bound.cell)

/-- Whether a callee `EffectSpec` leaves every own field and cell unchanged. -/
def specStepKeepsOwnFields (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) => δ == .keep || (!R.bound.field && !R.bound.cell)

/-- Whether a callee `EffectSpec` leaves every own field, cell, and array-spine unchanged. -/
def specStepKeepsFields (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) => δ == .keep || (!R.bound.field && !R.bound.cell && !R.bound.arraySpine)

/-- Whether a callee `EffectSpec` keeps every pre-existing location unchanged. -/
def specStepKeepsAll (csp : CallEffects.EffectSpec) : Bool :=
  csp.dflt == .keep && csp.entries.all fun (_, δ) => δ == .keep

theorem specStep_bnd_of_bound {n : Nat} {W : WorldT n} {h : Heap} {σ : Env}
    {csp : CallEffects.EffectSpec} {δ0 : Change} {loc : Nat} {role : Role}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : csp.wf = true) (hdflt : csp.dflt.le δ0 = true)
    (hentries : ∀ e ∈ csp.entries, e.2.le δ0 = true ∨ e.1.bound.contains role.kind = false)
    (hlt : loc < h.length) (hrole : roleAt W loc = some role) :
    (csp.bnd (WorldPreds.ofWorld W) σ h loc).le δ0 = true := by
  have hcov : ∀ c ∈ csp.cov (WorldPreds.ofWorld W) σ h loc, c.le δ0 = true := by
    intro c hc
    obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem (WorldPreds.ofWorld W) σ h loc = true := by
      simpa [EffectSpec.cov] using hc
    rcases hentries (R, c) hmem with hle | hnb
    · exact hle
    · cases hr : R with
      | base r =>
        obtain ⟨role', hrole', hbd⟩ := Region.bound_sound hok hσ r hlt (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
      | reach x acc =>
        have hwfE : (EffectRegion.reach x acc).wf = true := by
          have := List.all_eq_true.mp hwf (R, c) hmem; rwa [hr] at this
        obtain ⟨-, role', hrole', hbd, -⟩ := reachMem_role hok hσ hwfE (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
      | modState =>
        simp only [hr, EffectRegion.bound, KindSet.all, KindSet.contains] at hnb
        cases hk : role.kind <;> rw [hk] at hnb <;> cases hnb
      | fields =>
        obtain ⟨role', hrole', hbd⟩ := isFieldLoc_role (by simpa [hr, EffectRegion.mem, WorldPreds.ofWorld] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
  unfold EffectSpec.bnd
  cases hc : csp.cov (WorldPreds.ofWorld W) σ h loc with
  | nil => exact hdflt
  | cons x xs =>
    exact maxChanges_le_of_all fun c hcm => hcov c (by rw [hc]; exact hcm)

private theorem post_of_specStepSpines {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {δ0 : Change}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : csp.wf = true) (hdflt : csp.dflt.le δ0 = true)
    (hentries : ∀ e ∈ csp.entries, e.2.le δ0 = true ∨ (e.1.bound.arraySpine = false ∧ e.1.bound.viewSpine = false))
    (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, δ0)] σ h h' := by
  refine ⟨hsp.1, fun loc v hv => ?_⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v hv
  refine ⟨w, hw, ?_⟩
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hv).1
  cases hisa : isArr v with
  | false =>
    right
    refine ⟨(.cls .values, .any), .head _, ?_, trivial⟩
    simp only [Region.mem, hv, Selector.selects, Selector.values, Selector.has]
    cases hv' : v <;> simp_all [isArr, contentsCategory]
  | true =>
    have hlenW : h.length = (entries W).length := by simpa using hok.1.1
    have hr_ex : ∃ role, roleAt W loc = some role :=
      ⟨(roles W)[loc]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
    obtain ⟨role, hrole⟩ := hr_ex
    obtain ⟨v1, hv1, hshape, -⟩ := hok.2 loc role hrole
    rw [hv] at hv1; cases hv1
    have hsp_kind : role.kind = .arraySpine ∨ role.kind = .viewSpine := by
      cases hb : role.base with
      | spine sf =>
        cases sf with
        | array => exact .inl (by simp [Role.kind, hb, BaseRole.kind])
        | view _ _ _ => exact .inr (by simp [Role.kind, hb, BaseRole.kind])
      | field _ | cell _ | elem =>
        rw [Cat, hb] at hshape
        cases v <;> simp [isSourceVal, isArr] at hshape hisa
      | identity =>
        rw [Cat, hb] at hshape
        subst hshape; simp [isArr] at hisa
    have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le δ0 = true :=
      specStep_bnd_of_bound hok hσ hwf hdflt (fun e he => by
        rcases hentries e he with h1 | ⟨ha, hv'⟩
        · exact .inl h1
        · exact .inr (by rcases hsp_kind with hk | hk <;> simp [KindSet.contains, hk, ha, hv'])) hlt hrole
    right
    refine ⟨(.cls .spines, δ0), .tail _ (.head _), ?_, hch.mono hle⟩
    simp only [Region.mem, hv, Selector.selects, Selector.spines, Selector.has]
    cases hv' : v <;> simp_all [isArr, contentsCategory]

theorem post_of_specStepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hse : specStepSpinesExtend csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, .extend)] σ h h' := by
  simp only [specStepSpinesExtend, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hse
  exact post_of_specStepSpines hok hσ hse.1.1 hse.1.2 hse.2 hsp

theorem post_of_specStepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hsw : specStepSpinesWithin csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, .grow)] σ h h' := by
  simp only [specStepSpinesWithin, specSpinesGrow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hsw
  exact post_of_specStepSpines hok hσ hsw.1 hsw.2.1 hsw.2.2 hsp

/-- A callee `EffectSpec` satisfying `specStepSpinesKeepNonConfined` leaves every
allocated non-confined (`isConfined W loc = false`) array or view spine unchanged. -/
theorem specStepSpinesKeepNonConfined_sound {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {loc : Nat} {w : Tm}
    (hsk : specStepSpinesKeepNonConfined csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h')
    (hw : h[loc]? = some w) (hisa : isArr w = true) (hnc : isConfined W loc = false) :
    h'[loc]? = some w := by
  simp only [specStepSpinesKeepNonConfined, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsk
  obtain ⟨⟨hwf, hdflt⟩, hentries⟩ := hsk
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hw).1
  have hlenW : h.length = (entries W).length := by simpa using hok.1.1
  obtain ⟨role, hrole⟩ : ∃ role, roleAt W loc = some role :=
    ⟨(roles W)[loc]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
  obtain ⟨v1, hv1, hshape, -⟩ := hok.2 loc role hrole
  rw [hw] at hv1; cases hv1
  have hsp_kind : role.kind = .arraySpine ∨ role.kind = .viewSpine := by
    cases hb : role.base with
    | spine sf =>
      cases sf with
      | array => exact .inl (by simp [Role.kind, hb, BaseRole.kind])
      | view _ _ _ => exact .inr (by simp [Role.kind, hb, BaseRole.kind])
    | field _ | cell _ | elem =>
      rw [Cat, hb] at hshape
      cases w <;> simp [isSourceVal, isArr] at hshape hisa
    | identity =>
      rw [Cat, hb] at hshape
      subst hshape; simp [isArr] at hisa
  have hcov : ∀ c ∈ csp.cov (WorldPreds.ofWorld W) σ h loc, c.le .keep = true := by
    intro c hc
    obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem (WorldPreds.ofWorld W) σ h loc = true := by
      simpa [EffectSpec.cov] using hc
    rcases hentries (R, c) hmem with (h1 | hms) | ⟨hna, hnv⟩
    · simp only at h1; simp [h1, Change.le, Change.rank]
    · subst hms
      simp only [EffectRegion.mem, WorldPreds.ofWorld] at hme
      rw [hnc] at hme; cases hme
    · cases hr : R with
      | base r =>
        obtain ⟨role', hrole', hbd⟩ := Region.bound_sound hok hσ r hlt (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hna hnv
        rcases hsp_kind with hk | hk <;> simp [KindSet.contains, hk, hna, hnv] at hbd
      | reach x acc =>
        have hwfE : (EffectRegion.reach x acc).wf = true := by
          have := List.all_eq_true.mp hwf (R, c) hmem; rwa [hr] at this
        obtain ⟨-, role', hrole', hbd, -⟩ := reachMem_role hok hσ hwfE (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hna hnv
        rcases hsp_kind with hk | hk <;> simp [KindSet.contains, hk, hna, hnv] at hbd
      | modState =>
        simp only [hr, EffectRegion.mem, WorldPreds.ofWorld] at hme
        rw [hnc] at hme; cases hme
      | fields =>
        obtain ⟨role', hrole', hbd⟩ := isFieldLoc_role (by simpa [hr, EffectRegion.mem, WorldPreds.ofWorld] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hna hnv
        rcases hsp_kind with hk | hk <;> simp [KindSet.contains, hk, hna, hnv] at hbd
  have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true := by
    unfold EffectSpec.bnd
    cases hc : csp.cov (WorldPreds.ofWorld W) σ h loc with
    | nil => simp [hdflt, Change.le, Change.rank]
    | cons x xs => exact maxChanges_le_of_all fun c hcm => hcov c (by rw [hc]; exact hcm)
  obtain ⟨w', hw', hch⟩ := hsp.2 loc w hw
  have hkeep := hch.mono hle
  rw [hkeep] at hw'
  exact hw'

theorem isSpineCell_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint}
    (hse : stepSpinesExtend Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') {l : Nat} (hsp : isSpineCell h l = true) :
    isSpineCell h' l = true := by
  simp only [isSpineCell, List.any_eq_true] at hsp ⊢
  obtain ⟨sv, hv_mem, hs_mem⟩ := hsp
  obtain ⟨s, hget⟩ := List.mem_iff_getElem?.mp hv_mem
  have hslt : s < h.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨sv', hget', hch⟩ := hp.2 s sv hget
  refine ⟨sv', List.mem_of_getElem? hget', ?_⟩
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact hs_mem
  · have h1 := List.all_eq_true.mp hse (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hleE | ⟨hna, hnv⟩
    · have hex := hδ.mono hleE
      rcases hex with rfl | ⟨_, hna', _⟩ | ⟨xs, extra, rfl, rfl, -, -⟩
      · exact hs_mem
      · cases sv <;> simp [spineEntries, isArr] at hs_mem hna'
      · simp only [spineEntries, List.contains_iff_mem, List.mem_append] at hs_mem ⊢
        exact .inl hs_mem
    · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hslt
      simp only [Region.mem, hget, Selector.selects, Selector.has] at hcat
      cases sv with
      | arr _ => simp [contentsCategory, hna] at hcat
      | viewSpine _ _ _ => simp [contentsCategory, hnv] at hcat
      | _ => simp [spineEntries] at hs_mem

theorem cellKey_kept_of_specStepKeepsCellKey {n : Nat} {W : WorldT n} {σ : Env} {wp : WorldPreds}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hkc : specStepKeepsCellKey csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds wp σ h h')
    {obj : Val} {loc : Nat} (hro : RefsOk W obj) (hlk : (fieldsOf obj).lookup cellKey = some loc) :
    h'[loc]? = h[loc]? := by
  have hrole : (∃ o, roleAt W loc = some ⟨.field cellKey, o⟩) ∨ (∃ o, roleAt W loc = some ⟨.cell cellKey, o⟩) := by
    cases obj with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := hro _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hr : roleAt W loc with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        cases r with
        | mk base owner =>
          cases base with
          | field k => rw [hr] at hsr; exact .inl ⟨owner, by rw [hsr.1]⟩
          | cell k => rw [hr] at hsr; exact .inr ⟨owner, by rw [hsr.1]⟩
          | spine sp =>
            cases sp with
            | array => rw [hr] at hsr; simp [SlotRole, cellKey, arraySpineKey] at hsr
            | view _ _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
          | elem | identity => rw [hr] at hsr; simp [SlotRole] at hsr
    | _ => simp [fieldsOf] at hlk
  have hlt : loc < h.length := by
    have hlen : h.length = (entries W).length := by simpa using hok.1.1
    rcases hrole with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (have := roleAt_lt hr; omega)
  obtain ⟨v0, hv0⟩ : ∃ v0, h[loc]? = some v0 := ⟨h[loc]'hlt, List.getElem?_eq_getElem hlt⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v0 hv0
  simp only [specStepKeepsCellKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hkc
  obtain ⟨⟨hwf, hdflt⟩, hentries⟩ := hkc
  have hcov : ∀ c ∈ csp.cov wp σ h loc, c = .keep := by
    intro c hc
    obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem wp σ h loc = true := by
      simpa [EffectSpec.cov] using hc
    have h1 := hentries (R, c) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | hemp) | hap
    · rfl
    · have hbd_kind : ∀ (role : Role), roleAt W loc = some role → R.bound.contains role.kind = true → False := by
        intro role hrole' hbd
        have hkc' : (Footprints.slotBound cellKey).contains role.kind = true := by
          rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;> (rw [hr'] at hrole'; cases hrole'; simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells])
        have := KindSet.inter_isEmpty hemp hbd
        rw [hkc'] at this; cases this
      cases hr : R with
      | base r =>
        obtain ⟨role', hrole', hbd⟩ := Region.bound_sound hok hσ r hlt (by simpa [EffectRegion.mem, hr] using hme)
        exact False.elim (hbd_kind role' hrole' (by simpa [hr, EffectRegion.bound] using hbd))
      | reach x acc =>
        have hwfE : (EffectRegion.reach x acc).wf = true := by
          have := List.all_eq_true.mp hwf (R, c) hmem; rwa [hr] at this
        obtain ⟨-, role', hrole', hbd, -⟩ := reachMem_role hok hσ hwfE (by simpa [EffectRegion.mem, hr] using hme)
        exact False.elim (hbd_kind role' hrole' (by simpa [hr, EffectRegion.bound] using hbd))
      | modState =>
        rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;>
          exact False.elim (hbd_kind _ hr' (by simp [hr, EffectRegion.bound, KindSet.all, KindSet.contains, Role.kind, BaseRole.kind]))
      | fields =>
        rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;>
          exact False.elim (hbd_kind _ hr' (by simp [hr, EffectRegion.bound, KindSet.fieldsAndCells, KindSet.contains, Role.kind, BaseRole.kind]))
    · cases hr : R with
      | base r =>
        simp only [hr] at hap hme
        have hrm : r.mem σ h loc = true := by simpa [EffectRegion.mem] using hme
        unfold Region.keysApart at hap
        split at hap
        · rename_i a c' ha hc'
          have hc_eq : c' = cellKey := by
            simp only [Region.key?, cellKey, arraySpineKey] at hc'
            exact (Option.some.inj hc').symm
          subst hc_eq
          obtain ⟨role, hrole', hrk⟩ := Region.key_sound hok hσ r ha hrm
          rcases hrole with ⟨_, hr'⟩ | ⟨_, hr'⟩
          · rw [hr'] at hrole'; cases hrole'; simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hap
          · rw [hr'] at hrole'; cases hrole'; simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hap
        · cases hap
      | _ => simp only [hr] at hap; cases hap
  have hbnd : csp.bnd wp σ h loc = .keep := by
    unfold EffectSpec.bnd
    cases hc : csp.cov wp σ h loc with
    | nil => exact hdflt
    | cons x xs =>
      have hle : (maxChanges (x :: xs)).le .keep = true :=
        maxChanges_le_of_all fun c hcm => by rw [hcov c (by rw [hc]; exact hcm)]; rfl
      cases hm' : maxChanges (x :: xs) with
      | keep => exact hm'
      | _ => rw [hm'] at hle; cases hle
  rw [hbnd] at hch; subst hch
  rw [hw, hv0]

theorem readPath_eq_of_specStepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hkf : specStepKeepsFields csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    ∀ {q : List String} {v : Val}, RefsOk W v →
      HeapKnowledge.readPath h' v q = HeapKnowledge.readPath h v q
  | [], _, _ => rfl
  | f :: rest, v, hv => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hsr : SlotRole (.str f) (roleAt W loc) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        cases hrl : roleAt W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hlt : loc < h.length := by
            have := roleAt_lt hrl
            have hlen : h.length = (entries W).length := by simpa using hok.1.1
            omega
          obtain ⟨u, hu, -, hru⟩ := hok.2 loc role hrl
          obtain ⟨u', hu', hch⟩ := hsp.2 loc u hu
          have hkf' := hkf
          simp only [specStepKeepsFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true'] at hkf'
          have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true :=
            specStep_bnd_of_bound hok hσ hkf'.1.1 (by rw [hkf'.1.2]; rfl) (fun e he => by
              rcases hkf'.2 e he with heq | ⟨⟨hnf, hnc⟩, hna⟩
              · exact .inl (by rw [heq]; rfl)
              · right
                cases role with
                | mk b o =>
                  cases b with
                  | field _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnf]
                  | cell _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnc]
                  | spine sf =>
                    cases sf with
                    | array => simp [Role.kind, BaseRole.kind, KindSet.contains, hna]
                    | view _ _ _ => simp [SlotRole] at hsr
                  | elem | identity => simp [SlotRole] at hsr) hlt hrl
          have heq : u' = u := hch.mono hle
          subst heq
          simp only [hu, hu']
          exact readPath_eq_of_specStepKeepsFields hkf hok hσ hsp hru
    | _ => rfl

theorem field_kept_of_specStepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : specStepKeepsFields csp = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h')
    (hlk : (fieldsOf v).lookup k = some loc) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hsp.2 loc u hu
      have hkf' := hkf
      simp only [specStepKeepsFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hkf'
      have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true :=
        specStep_bnd_of_bound hok hσ hkf'.1.1 (by rw [hkf'.1.2]; rfl) (fun e he => by
          rcases hkf'.2 e he with heq | ⟨⟨hnf, hnc⟩, hna⟩
          · exact .inl (by rw [heq]; rfl)
          · right
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnf]
              | cell _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnc]
              | spine sf =>
                cases sf with
                | array => simp [Role.kind, BaseRole.kind, KindSet.contains, hna]
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr) hlt hrl
      have heq : u' = u := hch.mono hle
      rw [hu', heq, hu]
  | _ => simp [fieldsOf] at hlk

theorem all_kept_of_specStepKeepsAll {σ : Env} {wp : WorldPreds}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hka : specStepKeepsAll csp = true) (hsp : csp.Holds wp σ h h')
    {loc : Nat} (hlt : loc < h.length) : h'[loc]? = h[loc]? := by
  simp only [specStepKeepsAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hka
  obtain ⟨v0, hv0⟩ : ∃ v0, h[loc]? = some v0 := ⟨h[loc]'hlt, List.getElem?_eq_getElem hlt⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v0 hv0
  have hbnd : (csp.bnd wp σ h loc).le .keep = true := by
    unfold EffectSpec.bnd
    cases hc : csp.cov wp σ h loc with
    | nil => rw [hka.1]; rfl
    | cons x xs =>
      refine maxChanges_le_of_all fun c hcm => ?_
      have hc_mem : c ∈ csp.cov wp σ h loc := by rw [hc]; exact hcm
      obtain ⟨R, hmem, -⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem wp σ h loc = true := by
        simpa [EffectSpec.cov] using hc_mem
      have heq : c = .keep := hka.2 (R, c) hmem
      rw [heq]; rfl
  have heq : w = v0 := hch.mono hbnd
  subst heq; rw [hw, hv0]

/-! ## Public entry slots, path preservation, and `sameViewBufH` invariance -/

/-- Whether entry slot `x` is known to be public (`DirectNoConfined W₀ (entry x)`)
under `pub` and entry width `inWidth`. -/
def isPublicSlot (pub : Option (List Nat)) (inWidth : Nat) (x : Nat) : Bool :=
  match pub with
  | none => false
  | some mh => decide (x < inWidth) && !mh.contains x

/-- Whether `spec` guarantees every location `l < initial.length` in concrete
region `r` keeps its exact contents (`h[l]? = initial[l]?`). -/
def specKeepsBaseRegion (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (r : Region) : Bool :=
  spec.dflt == .keep &&
  spec.entries.all fun (R, δ) =>
    δ == .keep ||
    match R with
    | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
    | .reach _ _ => R.disjointBase r
    | .modState => match ModuleOwnership.rootOf r with
      | some x => isPublicSlot pub inWidth x
      | none => false
    | .fields => (r.bound.inter KindSet.fieldsAndCells).isEmpty

theorem specKeepsBaseRegion_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth : Nat} {r : Region}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hk : specKeepsBaseRegion spec pub inWidth r = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem entry initial l = true) :
    h[l]? = initial[l]? := by
  simp only [specKeepsBaseRegion, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨hdflt, hall⟩ := hk
  have hbnd : spec.bnd (WorldPreds.ofWorld W₀) entry initial l = .keep := by
    have hcov : ∀ c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial l, c = .keep := by
      intro c hc
      obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := hall (R, c) hmem
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | hdisj
      · rfl
      · exfalso
        cases R with
        | base b =>
          simp only [Bool.or_eq_true] at hdisj
          rcases hdisj with hbd | hka
          · obtain ⟨r1, hr1, hk1⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hrm
            obtain ⟨r2, hr2, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ (by simpa [EffectRegion.mem] using hme)
            rw [hr1] at hr2; cases hr2
            have := KindSet.inter_isEmpty hbd hk1
            rw [hk2] at this; cases this
          · unfold Region.keysApart at hka
            split at hka
            · rename_i a k ha hk'
              obtain ⟨r1, hr1, hk1⟩ := Region.key_sound hok₀ hρ₀ r ha hrm
              obtain ⟨r2, hr2, hk2⟩ := Region.key_sound hok₀ hρ₀ b hk' (by simpa [EffectRegion.mem] using hme)
              rw [hr1] at hr2; cases hr2
              rw [hk1] at hk2; cases hk2
              simp at hka
            · cases hka
        | reach x acc =>
          have hwfE : (EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hwf (.reach x acc, c) hmem
          exact EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ (WorldPreds.fieldOk_ofWorld W₀) hwfE hdisj hlt₀ hrm hme
        | modState =>
          cases hrt : ModuleOwnership.rootOf r with
          | none => rw [hrt] at hdisj; cases hdisj
          | some x =>
            rw [hrt] at hdisj
            cases hpub_eq : pub with
            | none => simp [isPublicSlot, hpub_eq] at hdisj
            | some mh =>
              simp only [isPublicSlot, hpub_eq, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hdisj
              have hnm : x ∉ mh := fun hm => by
                have := List.contains_iff_mem.mpr hm
                rw [hdisj.2] at this; cases this
              rw [hpub_eq] at hpub
              have hnc := ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) r hrt hrm
              simp only [EffectRegion.mem, WorldPreds.ofWorld, hnc] at hme; cases hme
        | fields =>
          obtain ⟨r1, hr1, hk1⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hrm
          obtain ⟨r2, hr2, hk2⟩ := isFieldLoc_role hme
          rw [hr1] at hr2; cases hr2
          have := KindSet.inter_isEmpty hdisj hk1
          rw [hk2] at this; cases this
    unfold EffectSpec.bnd
    cases hc : spec.cov (WorldPreds.ofWorld W₀) entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hmx := maxChanges_mem_of_ne_nil (cs := x :: xs) (by simp)
      exact hcov _ (by rw [hc]; exact hmx)
  obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨v', hv', hch⟩ := hholds.2 l v0 hv0
  rw [hbnd] at hch; subst hch
  rw [hv0, hv']

/-- Whether `spec` keeps every prefix field along `p` from `(x, pfx)` unchanged. -/
def specKeepsPathAux (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (x : Nat) (pfx : List String) : List String → Bool
  | [] => true
  | f :: rest =>
    specKeepsBaseRegion spec pub inWidth (.path x pfx (.str f)) &&
    specKeepsPathAux spec pub inWidth x (pfx ++ [f]) rest

def specKeepsPath (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (x : Nat) (p : List String) : Bool :=
  specKeepsPathAux spec pub inWidth x [] p

private theorem readPath_eq_of_specKeepsPathAux {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h) :
    ∀ (p pfx : List String) (v : Val),
      HeapKnowledge.readPath initial (entry x) pfx = some v →
      specKeepsPathAux spec pub inWidth x pfx p = true →
      HeapKnowledge.readPath h v p = HeapKnowledge.readPath initial v p
  | [], _, _, _, _ => rfl
  | f :: rest, pfx, v, hpre, hkp => by
    simp only [specKeepsPathAux, Bool.and_eq_true] at hkp
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hrv : RefsOk W₀ (.objAt fs cd oid) := readPath_refsOk_local hok₀ (hρ₀ x) hpre
        have hsr : SlotRole (.str f) (roleAt W₀ loc) :=
          hrv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        have hlt₀ : loc < initial.length := by
          cases hrl : roleAt W₀ loc with
          | none => rw [hrl] at hsr; cases hsr
          | some _ =>
            have := roleAt_lt hrl
            have hlen : initial.length = (entries W₀).length := by simpa using hok₀.1.1
            omega
        have hrm : (Region.path x pfx (.str f)).mem entry initial loc = true := by
          simp [Region.mem, hpre, fieldsOf, hlk]
        have heq := specKeepsBaseRegion_sound hok₀ hρ₀ hpub hwf hholds hkp.1 hlt₀ hrm
        simp only [heq]
        cases hget : initial[loc]? with
        | none => rfl
        | some u =>
          have hpre' : HeapKnowledge.readPath initial (entry x) (pfx ++ [f]) = some u := by
            simp [Footprints.readPath_append, hpre, HeapKnowledge.readPath, hlk, hget]
          exact readPath_eq_of_specKeepsPathAux hok₀ hρ₀ hpub hwf hholds rest (pfx ++ [f]) u hpre' hkp.2
    | _ => rfl

theorem readPath_eq_of_specKeepsPath {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat} {p : List String}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hkp : specKeepsPath spec pub inWidth x p = true) :
    HeapKnowledge.readPath h (entry x) p = HeapKnowledge.readPath initial (entry x) p :=
  readPath_eq_of_specKeepsPathAux hok₀ hρ₀ hpub hwf hholds p [] (entry x) rfl hkp

/-- Whether `spec` guarantees every spine reachable from entry slot `x` changes
at most by `grow`, allowing `.modState` when `x` is a public entry slot. -/
def specSpinesGrowFor (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat) (x : Nat) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow ||
    match R with
    | .modState => isPublicSlot pub inWidth x
    | _ => !R.bound.arraySpine && !R.bound.viewSpine

theorem cellsFrom_of_specSpinesGrowFor {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat} {p : List String} {v : Val}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hsg : specSpinesGrowFor spec pub inWidth x = true)
    (hrp : HeapKnowledge.readPath initial (entry x) p = some v) :
    CellsFrom initial h v := by
  have hv : RefsOk W₀ v := readPath_refsOk_local hok₀ (hρ₀ x) hrp
  simp only [specSpinesGrowFor, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      (Region.path x p arraySpineKey).mem entry initial s = true ∨ (Region.spine x p).mem entry initial s = true →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W₀ s = some ⟨.spine (.view f m bf), o⟩) →
      (spec.bnd (WorldPreds.ofWorld W₀) entry initial s).le .grow = true := by
    intro s hs hrmS hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem (WorldPreds.ofWorld W₀) entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · exfalso
        cases hr : e.1 with
        | base r =>
          simp only [hr, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          obtain ⟨hna, hnv⟩ := hdisj
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hna hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hnv hbd
            rw [hnv] at hbd; cases hbd
        | reach y acc =>
          simp only [hr, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          obtain ⟨hna, hnv⟩ := hdisj
          have hwfE : (EffectRegion.reach y acc).wf = true := by
            have := List.all_eq_true.mp hwf e he; rwa [hr] at this
          obtain ⟨-, role, hrole, hbd, -⟩ := reachMem_role hok₀ hρ₀ hwfE (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hna hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hnv hbd
            rw [hnv] at hbd; cases hbd
        | modState =>
          simp only [hr] at hdisj hme
          cases hpub_eq : pub with
          | none => simp [isPublicSlot, hpub_eq] at hdisj
          | some mh =>
            simp only [isPublicSlot, hpub_eq, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hdisj
            have hnm : x ∉ mh := fun hm => by
              have := List.contains_iff_mem.mpr hm
              rw [hdisj.2] at this; cases this
            rw [hpub_eq] at hpub
            have hnc : isConfined W₀ s = false := by
              rcases hrmS with hm1 | hm2
              · exact ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) _ rfl hm1
              · exact ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) _ rfl hm2
            simp only [EffectRegion.mem, WorldPreds.ofWorld, hnc] at hme; cases hme
        | fields =>
          simp only [hr, EffectRegion.mem, WorldPreds.ofWorld, isFieldLoc] at hme
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hme; cases hme
          · rw [hv'] at hme; cases hme
    unfold EffectSpec.bnd
    cases hf : spec.cov (WorldPreds.ofWorld W₀) entry initial s with
    | nil => exact hdflt
    | cons c0 cs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      ((Region.path x p arraySpineKey).mem entry initial s = true ∨ (Region.spine x p).mem entry initial s = true) →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W₀ s = some ⟨.spine (.view f m bf), o⟩) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hrmS hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hrmS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s ⟨.spine .array, o⟩ ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s ⟨.spine (.view f m bf), o⟩ hv'
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
    · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hch ⊢
      obtain ⟨c', hc', rfl⟩ := hch
      rcases hview c' hc' with h1 | h2
      · exact ⟨c', h1, rfl⟩
      · omega
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        have hrmS : (Region.path x p arraySpineKey).mem entry initial s = true := by
          simp [Region.mem, hrp, fieldsOf, ho]
        cases hrs : roleAt W₀ s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check_spine (.inl hrmS) (.inl ⟨owner, hrs⟩) (by simpa [fieldsOf, ho] using hc)
              | view f m b => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
          have hrmS : (Region.spine x p).mem entry initial sp = true := by
            simp [Region.mem, hrp, HeapKnowledge.elementsOf, hnone]
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check_spine (.inr hrmS) (.inr ⟨ov, f, m, bv, hov⟩) hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

/-! ## Fresh-array-or-inert helpers -/

/-- A value `u` is either a freshly allocated plain array (`FreshRegionAt`)
or an inert primitive with no own fields and no descriptor spine. -/
def FreshArrOrInert (b : Nat) (h : Heap) (u : Val) : Prop :=
  FreshRegionAt b h u ∨ (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

theorem FreshArrOrInert.of_stepSpinesExtend {n b : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {u : Val}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hf : FreshArrOrInert b h u) : FreshArrOrInert b h' u :=
  hf.imp (fun hfr => freshRegionAt_of_stepSpinesExtend hse hbm hok hσ hp hfr) id

theorem FreshArrOrInert.of_stepSpinesWithin {n b : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {u : Val}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshArrOrInert b h u) : FreshArrOrInert b h' u :=
  hf.imp (fun hfr => freshRegionAt_of_stepSpinesWithin hsw_check hbm hok hσ hp hsw hfr) id

theorem FreshArrOrInert.freshIfSpine {b : Nat} {h : Heap} {u : Val}
    (hf : FreshArrOrInert b h u) : FreshIfSpine b u := by
  rcases hf with hfr | ⟨hfs, _⟩
  · exact hfr.freshAt.ifSpine
  · intro sp hsp
    have hlk := Footprints.spineOf_lookup hsp
    rw [hfs] at hlk; cases hlk

theorem FreshArrOrInert.freshCells {n b : Nat} {W : WorldT n} {h : Heap} {u : Val}
    (hru : RefsOk W u) (hf : FreshArrOrInert b h u) : FreshCells b h u := by
  rcases hf with hfr | ⟨hfs, hds⟩
  · exact hfr.freshCells (hfr.noDescriptorSpine hru)
  · intro c hc; simp [spineCells, hfs, hds, entriesAt] at hc


theorem nonSpine_field_mem_kept_of_stepKeepsOwnFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : stepKeepsOwnFields Φ = true) (hne : k ≠ arraySpineKey)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hp : Post Φ σ h h') (hmem : (k, loc) ∈ fieldsOf v) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hmem
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs hmem)
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hp.2 loc u hu
      have heq : u' = u := by
        rcases hch with rfl | ⟨⟨r, δ⟩, hm, hrm, hδ⟩
        · rfl
        · have h1 := List.all_eq_true.mp hkf (r, δ) hm
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
          rcases h1 with rfl | ⟨hnf, hnc⟩
          · exact hδ
          · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
            rw [hrl] at hr'; cases hr'
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
              | cell _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
              | spine sf =>
                cases sf with
                | array => exact False.elim (hne (by simpa [SlotRole] using hsr))
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr
      rw [hu', heq, hu]
  | _ => simp [fieldsOf] at hmem

theorem nonSpine_field_mem_kept_of_specStepKeepsOwnFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {v : Val} {k : PropKey} {loc : Nat}
    (hkf : specStepKeepsOwnFields csp = true) (hne : k ≠ arraySpineKey)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hv : RefsOk W v) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h')
    (hmem : (k, loc) ∈ fieldsOf v) :
    h'[loc]? = h[loc]? := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hmem
    have hsr : SlotRole k (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs hmem)
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hlt : loc < h.length := by
        have := roleAt_lt hrl
        have hlen : h.length = (entries W).length := by simpa using hok.1.1
        omega
      obtain ⟨u, hu, -, -⟩ := hok.2 loc role hrl
      obtain ⟨u', hu', hch⟩ := hsp.2 loc u hu
      have hkf' := hkf
      simp only [specStepKeepsOwnFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hkf'
      have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true :=
        specStep_bnd_of_bound hok hσ hkf'.1.1 (by rw [hkf'.1.2]; rfl) (fun e he => by
          rcases hkf'.2 e he with heq | ⟨hnf, hnc⟩
          · exact .inl (by rw [heq]; rfl)
          · right
            cases role with
            | mk b o =>
              cases b with
              | field _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnf]
              | cell _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnc]
              | spine sf =>
                cases sf with
                | array => exact False.elim (hne (by simpa [SlotRole] using hsr))
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr) hlt hrl
      have heq : u' = u := hch.mono hle
      rw [hu', heq, hu]
  | _ => simp [fieldsOf] at hmem

theorem arraySpine_slot_isArr {n mU : Nat} {hmU : mU ≤ n} {W : WorldT n} {U : WorldT mU}
    {h' : Heap} {v u : Val} {loc : Nat}
    (hv : RefsOk W v) (hWext : WExt (trunc mU hmU W) U) (hokU : HeapOk mU U h')
    (hmem : (arraySpineKey, loc) ∈ fieldsOf v) (hu : h'[loc]? = some u) :
    ∃ ls, u = .arr ls := by
  cases v with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hmem
    have hsr : SlotRole arraySpineKey (roleAt W loc) := hv _ (TolerantFrames.Reach.slot_mem_refs hmem)
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      rw [hrl] at hsr
      have hrlU : roleAt U loc = some role := WExt_roleAt hWext (by simpa [roleAt_trunc] using hrl)
      obtain ⟨w, hw, hshape, -⟩ := hokU.2 loc role hrlU
      rw [hu] at hw; cases hw
      cases role with
      | mk b o =>
        cases b with
        | spine sf =>
          cases sf with
          | array => exact hshape
          | view _ _ _ => simp [SlotRole] at hsr
        | field _ => exact absurd rfl hsr.2
        | cell _ => exact absurd rfl hsr.2
        | elem | identity => simp [SlotRole] at hsr
  | _ => simp [fieldsOf] at hmem

theorem stable_eq_entry_of_wext {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial : Heap} {loc : Nat} {c : Ctr n} {val : Val}
    (hle : n ≤ n₀) (hwext : WExt (trunc n hle W₀) W) (hpos : 0 < n)
    (hok₀ : HeapOk n₀ W₀ initial) (hlt : loc < initial.length)
    (hl : lookup W loc = some c) (hc : CtrStable c val) :
    initial[loc]? = some val := by
  have hlen₀ : initial.length = (entries W₀).length := by simpa using hok₀.1.1
  have hlt₀ : loc < (toList W₀).length := by simp [toList]; omega
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, lookup W₀ loc = some c₀ :=
    ⟨(toList W₀)[loc]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨u₀, hu₀, hm₀⟩ := hok₀.1.2 loc c₀ hc₀
  have hl' := WExt_lookup hwext (lookup_trunc hle W₀ loc c₀ hc₀)
  rw [hl] at hl'; cases hl'
  have heq := hc 0 hpos (trunc 0 (Nat.zero_le n₀) W₀) u₀ (hm₀ 0 (Nat.lt_of_lt_of_le hpos hle))
  simpa [heq] using hu₀


end Verification.EffectSpecCheck
