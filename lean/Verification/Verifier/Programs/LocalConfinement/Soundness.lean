module

public import Verification.Verifier.Programs.LocalConfinement.Defs

@[expose] public section

namespace Verification.LocalConfinement

open Verification Footprints HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates CertificateProducer
open Verification.TolerantFrames.Reach
open Verification.Confinement

section Check
variable {ι : Type} [DecidableEq ι]

/-! ## Soundness of `checkNode` -/

/-- Flat-confinement property: no heap location anywhere in `h` (inside or
outside `Priv`) stores a reference into `Priv`. -/
def AllHeapNoPriv (h : Heap) (Priv : Nat → Prop) : Prop :=
  ∀ (loc : Nat) (v : Val), h[loc]? = some v → NoPriv Priv v

theorem allHeapNoPriv_empty (h : Heap) : AllHeapNoPriv h (fun _ => False) :=
  fun _ _ _ _ _ hf => hf

/-- Witnessed local-object confinement invariant at `(l, ρ, h)` for a specific
private set `Priv ⊆ [m₀, h.length)`. -/
def ConfinedWith (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap)
    (Priv : Nat → Prop) : Prop :=
  let nc := conf.at l
  (∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length) ∧
  ClosedOut h Priv ∧
  OwnedFields ρ nc.owned Priv ∧
  OwnedArrays h ρ nc.ownedArr Priv ∧
  OwnedSpines ρ nc.ownedSpines Priv ∧
  HoldersCoverB (width l) ρ nc.holders Priv ∧
  (conf.flatPriv = true → AllHeapNoPriv h Priv)

/-- The semantic confinement invariant at `(l, ρ, h)` relative to entry heap
length `m₀`: there exists a set of private locations `Priv ⊆ [m₀, h.length)`
closed from outside (`ClosedOut h Priv`) containing all owned fields, arrays
and spines of `conf.at l`, and disjoint from every slot `< width` outside
`(conf.at l).holders`. -/
def ConfinedAt (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap) : Prop :=
  ∃ Priv : Nat → Prop, ConfinedWith conf width l ρ m₀ h Priv

/-- Empty confinement holds at every heap and environment (`Priv = ∅`). -/
theorem confinedAt_empty {conf : Table} {width : Nat → Nat} {l : Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (he : conf.at l = {}) : ConfinedAt conf width l ρ m₀ h := by
  refine ⟨fun _ => False, fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => allHeapNoPriv_empty h⟩
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro y _ _ _ _ hf; exact hf

/-- `ConfinedWith` is preserved by an edge passing `edgeOk` with the same `Priv`. -/
theorem confinedWith_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv)
    (hflat : conf.flatPriv = true → AllHeapNoPriv h Priv) :
    ConfinedWith conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h Priv := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hO, hA⟩, hS⟩, hH⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hbd, hcl, ?_, ?_, ?_, ?_, hflat⟩
  · intro x hx
    have h1 := (hO x hx).2
    simp only [mapEnv, hpush]
    exact hof _ h1
  · intro x hx
    have h1 := (hA x hx).2
    simp only [mapEnv, hpush]
    exact hoa _ h1
  · intro x hx
    have h1 := (hS x hx).2
    simp only [mapEnv, hpush]
    exact hos _ h1
  · intro y hy hnm
    rcases hH y hy with hm | ⟨hlt, hnp⟩
    · exact absurd hm hnm
    · simp only [mapEnv, hpush]
      exact hhl _ hlt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnp; cases hnp)

/-- `ConfinedAt` is preserved by an edge passing `edgeOk`. -/
theorem confinedAt_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv)
    (hflat : conf.flatPriv = true → AllHeapNoPriv h Priv) :
    ConfinedAt conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h :=
  ⟨Priv, confinedWith_edge he hbd hcl hof hoa hos hhl hflat⟩

/-- Shifting `OwnedFields` / `OwnedArrays` / `OwnedSpines` / `HoldersCoverB` across `push v ρ`. -/
private theorem shift_ownedFields {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedFields ρ xs Priv) : OwnedFields (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedArrays {hp : Heap} {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedArrays hp ρ xs Priv) : OwnedArrays hp (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedSpines {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedSpines ρ xs Priv) : OwnedSpines (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_holdersCoverB {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (hv : NoPriv Priv v) (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => simpa [push] using hv
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_map.mpr ⟨k, hkm, rfl⟩)
    simpa [push] using h k (by omega) hk

private theorem shift_holdersCoverB_add0 {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (0 :: hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => exact absurd (List.mem_cons_self) hnm
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hkm, rfl⟩))
    simpa [push] using h k (by omega) hk

private theorem noPriv_ext {n : Nat} {W : WorldT n} {h h' : Heap} {Priv : Nat → Prop} {v : Val}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hno : NoPriv Priv v) :
    NoPriv (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) v := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  intro l hl hp'
  rcases hp' with hp | ⟨hge, _⟩
  · exact hno l hl hp
  · have hlt : l < h.length := by
      have htb := refsOk_tmRefsBelow hok hv
      -- Directly from `leaves_lt_of_refsOkN` through `RefsOk` on a value:
      by_cases hi : Inert allC v
      · exact False.elim ((NoPriv.of_inert hi (Priv := fun _ => True)) l hl trivial)
      · exact htb v (vals_all allC _ .empty true false (mem_vals_self hi)) l hl
    omega

/-- Multi-step heap prefix for `Purity.inspectTerm`. -/
protected theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → HeapVals h → h.IsPrefix h' := by
  intro k
  induction k with
  | zero =>
    intro h h' t t' hst _ _
    cases hst; exact List.prefix_refl _
  | succ k ih =>
    intro h h' t t' hst hp hh
    cases hst with
    | next hs hrest =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
      exact hpref.trans (ih hrest hp' (step_heapVals hs hh))

protected theorem prefix_keep {h h' : Heap} (hp : h.IsPrefix h') :
    h.length ≤ h'.length ∧ ∀ m, m < h.length → h'[m]? = h[m]? := by
  obtain ⟨xs, rfl⟩ := hp
  exact ⟨by simp, fun m hm => List.getElem?_append_left hm⟩



/-- When every location of `Priv` keeps its exact contents from `h` to `h'`,
`OwnedArrays` is preserved. -/
private theorem ownedArrays_of_same {n : Nat} {W : WorldT n} {h h' : Heap} {ρ : Env} {ownedArr : List Nat}
    {Priv : Nat → Prop} (hoa : OwnedArrays h ρ ownedArr Priv) (hρ : ∀ i, RefsOk W (ρ i))
    (hsame : ∀ loc, Priv loc → h'[loc]? = h[loc]?) :
    OwnedArrays h' ρ ownedArr Priv := by
  intro y hy
  refine ⟨(hoa y hy).1, fun loc hl => ?_, (hoa y hy).2.2⟩
  have hsc_eq : spineCells h' (ρ y) = spineCells h (ρ y) := by
    unfold spineCells; congr 1
    · cases ho : (fieldsOf (ρ y)).lookup arraySpineKey with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid => rw [hvx] at ho; simp only [fieldsOf] at ho; simp [HeapKnowledge.elementsOf, ho]
          all_goals (rw [hvx] at ho; simp [fieldsOf] at ho))
        simp [entriesAt, hsame sp hsp]
    · cases hd : HeapKnowledge.descriptorSpine (ρ y) with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid =>
            rw [hvx] at hd
            cases cc with
            | view s' fmt len =>
              simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
              subst hd
              have hsr := (hρ y) _ (by rw [hvx]; simp [refs] :
                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ y))
              have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
              simp [HeapKnowledge.elementsOf, hnone]
            | _ => simp [HeapKnowledge.descriptorSpine] at hd
          all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd))
        simp [entriesAt, hsame sp hsp]
  exact (hoa y hy).2.1 loc (by rw [← hsc_eq]; exact hl)

theorem inspect_instantiate_vals {w : Nat} {t : Tm} {ρ : Env} {d : Nat}
    (hp : Purity.inspectTerm t = true) (hc : ProgramCertificates.checkScope (w + d) t = true)
    (hvals : ∀ i, i < w → isVal (ρ i) = true) : Purity.inspectTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · rfl
    · have hi : i - d < w := by simp [ProgramCertificates.checkScope] at hc; omega
      exact Purity.inspect_value (hvals (i - d) hi)
  all_goals
    simp only [Purity.inspect_makeAt_iff, Purity.inspect_arrLit_iff, Purity.inspectTerm,
      Purity.inspectTermList_eq_all, instantiate, instantiateArgs_eq_map, List.all_eq_true,
      List.mem_map, Bool.and_eq_true, ProgramCertificates.checkScope, ProgramCertificates.checkScopes_iff] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

private theorem elemWriteKeep_sound {w : Nat}
    {pre : NodeConf} {expr : Tm} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hcw : isConfArrElemWrite w pre expr = true)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hlt : ∀ loc, Priv loc → loc < s.h.length)
    (hoa : OwnedArrays s.h ρ pre.ownedArr Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ expr) s'.h v) :
    (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    OwnedArrays s'.h ρ pre.ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
    v = .nul := by
  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  have hnoWrite : ∀ (m : Nat) {hm h2 t0 rx}, isVal rx = true →
      (match rx with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) →
      Steps m hm (.writeAt arraySpineKey rx t0) h2 v → False := by
    intro m
    induction m with
    | zero => intro hm h2 t0 rx _ _ hst'; cases hst'; simp [isVal] at hval
    | succ m ih =>
      intro hm h2 t0 rx hvrx hnone hst'
      cases hst' with
      | next st hrest =>
        cases rx with
        | objAt fs c oid =>
          cases st with
          | writeC1 s1 => exact value_no_step hvrx s1
          | writeC2 _ _ => exact ih hvrx hnone hrest
          | writeField _ hfd _ => simp [hfd] at hnone
        | _ =>
          cases st with
          | writeC1 s1 => exact value_no_step hvrx s1
          | writeC2 _ _ => exact ih hvrx trivial hrest
  obtain ⟨x, iv, hex, hxlt, hxmem, hivc⟩ | ⟨x, iv, y, hex, hxlt, hylt, hxmem, hivc⟩ :
      (∃ x iv, expr = .writeAt arraySpineKey (.var x) (.truncSpine (.readAt arraySpineKey (.var x)) iv) ∧
        x < w ∧ x ∈ pre.ownedArr ∧
        (match iv with | .var i => decide (i < w) | .num _ => true | _ => false) = true) ∨
      (∃ x iv y, expr = .writeAt arraySpineKey (.var x) (.setElem (.readAt arraySpineKey (.var x)) iv (.var y)) ∧
        x < w ∧ y < w ∧ x ∈ pre.ownedArr ∧
        (match iv with | .var i => decide (i < w) | .num _ => true | _ => false) = true) := by
    generalize heq : expr = e at hcw
    unfold isConfArrElemWrite at hcw
    split at hcw
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hcw
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hxlt⟩, hylt⟩, hxmem⟩, hivc⟩ := hcw
      exact .inr ⟨_, _, _, rfl, hxlt, hylt, hxmem, hivc⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hcw
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hxlt⟩, hxmem⟩, hivc⟩ := hcw
      exact .inl ⟨_, _, rfl, hxlt, hxmem, hivc⟩
    · cases hcw
  · rw [hex] at hsteps
    have hvx : isVal (ρ x) = true := hval_lt x hxlt
    have hviv : isVal (instantiate 0 ρ iv) = true := by
      cases iv with
      | var i =>
        simp only [decide_eq_true_eq] at hivc
        simpa [instantiate] using hval_lt i hivc
      | num _ => rfl
      | _ => simp at hivc
    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
    have hrunT : ∀ {k' h1 h2}, Steps k' h1 (.writeAt arraySpineKey (ρ x)
        (.truncSpine (.readAt arraySpineKey (ρ x)) (instantiate 0 ρ iv))) h2 v →
        h1 = s.h → h2 = s'.h →
        (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
        OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := by
      intro k' h1 h2 hst hh1 hh2
      subst hh1
      obtain ⟨flds, cd, oid, hrx⟩ : ∃ flds cd oid, ρ x = .objAt flds cd oid := by
        have key : ∀ {r : Tm}, (∀ f c o, r ≠ .objAt f c o) →
            (match r with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) := by
          intro r hne; cases r with | objAt f c o => exact (hne f c o rfl).elim | _ => trivial
        exact Classical.byContradiction fun h =>
          hnoWrite _ hvx (key fun f c o heq => h ⟨f, c, o, heq⟩) hst
      rw [hrx] at hst
      cases hst with
      | refl => simp [isVal] at hval
      | next st1 hst1 =>
        cases st1 with
        | writeC1 s1 => exact absurd s1 (value_no_step rfl)
        | writeField hv_bad _ _ => simp [isVal] at hv_bad
        | writeC2 _ s1 =>
          cases s1 with
          | truncC2 hv_bad _ => simp [isVal] at hv_bad
          | truncC1 s2 =>
            cases s2 with
            | readC s3 => exact absurd s3 (value_no_step rfl)
            | readProto hnone _ _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
            | readMissing hnone _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
            | readField hfd hlu =>
              rename_i u target
              have htargetP : Priv target := (hoa x hxmem).1 target (by
                simp [hrx, HeapKnowledge.elementsOf, hfd])
              cases hst1 with
              | refl => simp [isVal] at hval
              | next st2 hst2 =>
                have huval : isVal u = true := heapVals_of_indexed s target u hlu
                generalize instantiate 0 ρ iv = ivv at st2 hviv
                cases st2 with
                | writeC1 s3 => exact absurd s3 (value_no_step rfl)
                | writeField hv_bad _ _ => simp [isVal] at hv_bad
                | writeC2 _ s3 =>
                  cases s3 with
                  | truncC1 s4 => exact absurd s4 (value_no_step huval)
                  | truncC2 _ s4 => exact absurd s4 (value_no_step hviv)
                  | truncV hdec hle =>
                    rename_i xs b' kn
                    cases hst2 with
                    | refl => simp [isVal] at hval
                    | next st3 hst3 =>
                      cases st3 with
                      | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                      | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr _) = true))
                      | writeField _ hfd' _ =>
                        rename_i target'
                        rw [hfd] at hfd'; cases hfd'
                        have hv_eq : s'.h = s.h.set target (.arr (xs.take kn)) ∧ v = .nul := by
                          cases hst3 with
                          | refl => exact ⟨hh2.symm, rfl⟩
                          | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                        obtain ⟨hh', rfl⟩ := hv_eq
                        have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                          intro loc _ hnp
                          have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                          rw [hh', List.getElem?_set_ne hnt]
                        refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                          fun loc hl => ?_, (hoa z hz).2.2⟩, rfl⟩
                        have hcellIn : ∀ {sp : Option Nat},
                            (∀ c, some c ∈ entriesAt s.h sp → Priv c) →
                            some loc ∈ entriesAt s'.h sp → PrivExt loc := by
                          intro sp hspOld hme
                          cases sp with
                          | none => simp [entriesAt] at hme
                          | some m =>
                            by_cases hteq : target = m
                            · subst hteq
                              have hlt0 : target < s.h.length := (List.getElem?_eq_some_iff.mp hlu).1
                              simp only [entriesAt, hh', List.getElem?_set_self hlt0,
                                Option.bind_some, spineEntries, Option.getD_some] at hme
                              exact .inl ((hoa x hxmem).2.1 loc (by
                                simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                                  Option.bind_some, spineEntries, List.mem_append]
                                exact .inl (List.mem_of_mem_take hme)))
                            · simp only [entriesAt, hh', List.getElem?_set_ne hteq] at hme
                              exact .inl (hspOld loc hme)
                        simp only [spineCells, List.mem_append] at hl
                        rcases hl with hl | hl
                        · exact hcellIn (fun c hc => (hoa z hz).2.1 c (by simp only [spineCells, List.mem_append]; exact .inl hc)) hl
                        · exact hcellIn (fun c hc => (hoa z hz).2.1 c (by simp only [spineCells, List.mem_append]; exact .inr hc)) hl
    exact hrunT hsteps rfl rfl
  rw [hex] at hsteps
  have hvx : isVal (ρ x) = true := hval_lt x hxlt
  have hvy : isVal (ρ y) = true := hval_lt y hylt
  have hviv : isVal (instantiate 0 ρ iv) = true := by
    cases iv with
    | var i =>
      simp only [decide_eq_true_eq] at hivc
      simpa [instantiate] using hval_lt i hivc
    | num _ => rfl
    | _ => simp at hivc
  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
  have hrun : ∀ {k' h1 h2}, Steps k' h1 (.writeAt arraySpineKey (ρ x)
      (.setElem (.readAt arraySpineKey (ρ x)) (instantiate 0 ρ iv) (ρ y))) h2 v →
      h1 = s.h → h2 = s'.h →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := by
    intro k' h1 h2 hst hh1 hh2
    subst hh1
    have hnoWrite : ∀ (m : Nat) {hm t0 rx}, isVal rx = true →
        (match rx with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) →
        Steps m hm (.writeAt arraySpineKey rx t0) h2 v → False := by
      intro m
      induction m with
      | zero => intro hm t0 rx _ _ hst'; cases hst'; simp [isVal] at hval
      | succ m ih =>
        intro hm t0 rx hvrx hnone hst'
        cases hst' with
        | next st hrest =>
          cases rx with
          | objAt fs c oid =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx hnone hrest
            | writeField _ hfd _ => simp [hfd] at hnone
          | _ =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx trivial hrest
    obtain ⟨flds, cd, oid, hrx⟩ : ∃ flds cd oid, ρ x = .objAt flds cd oid := by
      have key : ∀ {r : Tm}, (∀ f c o, r ≠ .objAt f c o) →
          (match r with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) := by
        intro r hne; cases r with | objAt f c o => exact (hne f c o rfl).elim | _ => trivial
      exact Classical.byContradiction fun h =>
        hnoWrite _ hvx (key fun f c o heq => h ⟨f, c, o, heq⟩) hst
    rw [hrx] at hst
    cases hst with
    | refl => simp [isVal] at hval
    | next st1 hst1 =>
      cases st1 with
      | writeC1 s1 => exact absurd s1 (value_no_step rfl)
      | writeC2 _ s1 =>
        cases s1 with
        | setC1 s2 =>
          cases s2 with
          | readC s3 => exact absurd s3 (value_no_step rfl)
          | readProto hnone _ _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readMissing hnone _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readField hfd hlu =>
            rename_i u target
            have htargetP : Priv target := (hoa x hxmem).1 target (by
              simp [hrx, HeapKnowledge.elementsOf, hfd])
            cases hst1 with
            | refl => simp [isVal] at hval
            | next st2 hst2 =>
              have huval : isVal u = true := heapVals_of_indexed s target u hlu
              obtain ⟨b', xs, _, rfl, hcase⟩ :=
                ExpressionEffects.elem_set_inv rfl huval hviv hvy st2
              have hlenW : (entries s.W).length = s.h.length := by
                have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
              rcases hcase with ⟨cell, hcell, rfl, rfl⟩ | ⟨idx, _, _, rfl, rfl⟩
              · have hcm : some cell ∈ xs := by
                  unfold elemLoc at hcell
                  cases hi' : indexOfBits b' with
                  | none => simp [hi'] at hcell
                  | some ix =>
                    simp only [hi', Option.bind_some] at hcell
                    cases hq : xs[ix]? with
                    | none => simp [hq] at hcell
                    | some o =>
                      simp only [hq, Option.bind_some] at hcell
                      cases hcell
                      exact List.mem_of_getElem? hq
                have hcell_in_spine : some cell ∈ spineCells s.h (ρ x) := by
                  simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                    Option.bind_some, spineEntries, List.mem_append]
                  exact .inl hcm
                have hcellP : Priv cell := (hoa x hxmem).2.1 cell hcell_in_spine
                cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr xs) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h.set cell (ρ y)).set target (.arr xs) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc _ hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      have hnc : cell ≠ loc := fun e => hnp (e ▸ hcellP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_set_ne hnc]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_, (hoa z hz).2.2⟩, rfl⟩
                    obtain ⟨ocell, hrole_cell⟩ := spineCells_role_elem s.ok (hρ_ok x) hcell_in_spine
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → ∀ oc, roleAt s.W m ≠ some (.owned oc .elem)) →
                        some loc ∈ entriesAt s'.h sp → some loc ∈ entriesAt s.h sp := by
                      intro sp hne hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < (s.h.set cell (ρ y)).length := by
                            simpa using (List.getElem?_eq_some_iff.mp hlu).1
                          simpa [entriesAt, hh', List.getElem?_set_self hlt0, hlu] using hme
                        · have hnc : cell ≠ m := fun e => hne m rfl ocell (e ▸ hrole_cell)
                          simpa [entriesAt, hh', List.getElem?_set_ne hteq, List.getElem?_set_ne hnc] using hme
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact .inl ((hoa z hz).2.1 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inl (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            rw [hrz] at hm; simp only [Footprints.fieldsOf] at hm
                            have hsr : SlotRole arraySpineKey (roleAt s.W m) :=
                              (hρ_ok z) (.slot arraySpineKey m) (by
                                rw [hrz]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair hm))
                            rw [hce] at hsr; exact hsr
                          | _ => rw [hrz] at hm; simp [Footprints.fieldsOf] at hm) hl)))
                    · exact .inl ((hoa z hz).2.1 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inr (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, ov, hov⟩ := hsr.2
                              rw [← hm, hov] at hce; cases hce
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm) hl)))
              · cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr _) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h ++ [ρ y]).set target (.arr (placeAt xs idx s.h.length)) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc hlt0 hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_append_left hlt0]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_, (hoa z hz).2.2⟩, rfl⟩
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → m < s.h.length) →
                        (∀ c, some c ∈ entriesAt s.h sp → Priv c) →
                        some loc ∈ entriesAt s'.h sp → PrivExt loc := by
                      intro sp hspLt hspOld hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < s.h.length := (List.getElem?_eq_some_iff.mp hlu).1
                          have hlt_app : target < (s.h ++ [ρ y]).length := by rw [List.length_append]; omega
                          simp only [entriesAt, hh', List.getElem?_set_self hlt_app,
                            Option.bind_some, spineEntries, Option.getD_some] at hme
                          rcases ExpressionEffects.placeAt_mem hme with hme | rfl
                          · exact .inl ((hoa x hxmem).2.1 loc (by
                              simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                                Option.bind_some, spineEntries, List.mem_append]
                              exact .inl hme))
                          · exact .inr ⟨Nat.le_refl _, by rw [hh']; simp⟩
                        · have hlt0 : m < s.h.length := hspLt m rfl
                          simp only [entriesAt, hh', List.getElem?_set_ne hteq,
                            List.getElem?_append_left hlt0] at hme
                          exact .inl (hspOld loc hme)
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact hcellIn
                        (fun m hm => hlt m ((hoa z hz).1 m (by
                          cases hrz : ρ z <;> simp_all [HeapKnowledge.elementsOf, Footprints.fieldsOf])))
                        (fun c hc => (hoa z hz).2.1 c (by simp only [spineCells, List.mem_append]; exact .inl hc))
                        hl
                    · exact hcellIn
                        (fun m hm => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, _, hov⟩ := hsr.2
                              have hltW := roleAt_lt hov
                              omega
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm)
                        (fun c hc => (hoa z hz).2.1 c (by simp only [spineCells, List.mem_append]; exact .inr hc))
                        hl
        | setC2 _ s2 => exact absurd s2 (value_no_step hviv)
        | setC3 _ _ s2 => exact absurd s2 (value_no_step hvy)
      | writeField hv_bad _ _ => simp [isVal] at hv_bad
  exact hrun hsteps rfl rfl

omit [DecidableEq ι] in
/-- From a safe call returning a fresh array region (`freshRegionResult`) or fresh typed-array view
(`freshBufferResult && freshObjectResult`), its spine and every element cell lie in `[s.h.length, s'.h.length)`. -/
theorem freshArrResult_owned {G : NormalGraph ι} {T : Fam} {eff : CallEffects.Effect}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {t v : Tm}
    (hfr : (eff.schema.normal.freshRegionResult || (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult)) = true)
    (hsafe : SafePost (excOf G) T
      (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf t)
        (ExpressionEffects.actualsOf t) s.h) s.n s.W s.h t)
    (hsteps : Steps k s.h t s'.h v) (hval : isVal v = true) (hkn : k < s.n) :
    (∀ loc, HeapKnowledge.elementsOf v = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
    (∀ loc, some loc ∈ spineCells s'.h v → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
    Footprints.NoNonIndexOwnFields v := by
  have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
  have hworld : ∀ {j n : Nat} {W : WorldT n} {h1 h2 : Heap} {t1 t2 : Tm} {Q : Post},
      j < n → WorldAdm W → HeapOk n W h1 → Steps j h1 t1 h2 t2 → SafePost (excOf G) T Q n W h1 t1 → isVal t2 = true →
      ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ HeapOk m U h2 ∧ RefsOk U t2 := by
    intro j; induction j with
    | zero =>
      intro n W h1 h2 t1 t2 Q hlt _ hok hst hs hv0
      cases hst; cases n with | zero => omega | succ n => exact ⟨n + 1, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hok, hs.1⟩
    | succ j ih =>
      intro n W h1 h2 t1 t2 Q hlt _ _ hst hs hv0
      cases n with
      | zero => omega
      | succ n =>
        cases hst with
        | next step rest =>
          rcases hs.2 with (⟨hv1, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
          · exact absurd step (value_no_step hv1)
          · exact absurd step hth.no_step
          · obtain ⟨rfl, rfl⟩ := Step_det step step'
            obtain ⟨m, hm, U, hU, hokU, hrefU⟩ := ih (Nat.lt_of_succ_lt_succ hlt) hadm₁ hok₁ rest hs' hv0
            exact ⟨m, Nat.le_trans hm (Nat.le_succ n), U,
              WExt_trans (by simpa [trunc_trunc] using WExt_trunc hm hW₁) hU, hokU, hrefU⟩
  obtain ⟨mU, hmU, U, hWext, hokU, hrefU⟩ := hworld hkn s.adm s.ok hsteps hsafe hval
  have hlenU : s'.h.length = (entries U).length := by simpa using hokU.1.1
  have hcell_lt : ∀ sp loc, sp < s'.h.length → some loc ∈ entriesAt s'.h (some sp) → loc < s'.h.length := by
    intro sp loc hsp_lt hmem
    obtain ⟨r, hr⟩ : ∃ r, roleAt U sp = some r :=
      ⟨(roles U)[sp]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
    obtain ⟨w, hw, _, hrefw⟩ := hokU.2 sp r hr
    simp only [entriesAt, hw, Option.bind_some] at hmem
    cases w with
    | arr ls =>
      simp only [spineEntries, Option.getD_some] at hmem
      have hsr := hrefw (.elem loc) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some loc, hmem, rfl⟩)
      obtain ⟨o, hrc⟩ := hsr; have := roleAt_lt hrc; omega
    | viewSpine f b cs =>
      simp only [spineEntries, Option.getD_some] at hmem
      have hmem_cs : loc ∈ cs := by
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem; cases heq; exact hx
      have hsr := hrefw (.elem loc) (by simp only [refs]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨loc, hmem_cs, rfl⟩))
      obtain ⟨o, hrc⟩ := hsr; have := roleAt_lt hrc; omega
    | _ => simp [spineEntries] at hmem
  rcases Bool.or_eq_true_iff.mp hfr with hreg | hbuf_fo
  · obtain ⟨⟨sp, ls, hsp, hge_sp, hls, hcs⟩, hclean⟩ := CallEffects.Effect.callPost_freshRegion hreg hcp
    have hsp_lt : sp < s'.h.length := (List.getElem?_eq_some_iff.mp hls).1
    have hds_none : HeapKnowledge.descriptorSpine v = none := by
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hsp hrefU
        cases cd with
        | view sv f m =>
          have hsr := hrefU _ (by simp [refs] :
            Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
          simp [Footprints.spineOf, Footprints.fieldsOf] at hsp
          simp only [hsp, Option.isNone_some] at hsr
          exact absurd hsr.1 (by decide)
        | _ => rfl
      | _ => rfl
    refine ⟨fun loc hl => ?_, fun loc hl => ?_, hclean⟩
    · have heq : loc = sp := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hl
          simp only [Footprints.spineOf, Footprints.fieldsOf] at hsp
          simp only [HeapKnowledge.elementsOf, hsp, Option.some.injEq] at hl
          exact hl.symm
        | _ => rw [hv0] at hsp; simp [Footprints.spineOf, Footprints.fieldsOf] at hsp
      subst heq; exact ⟨hge_sp, hsp_lt⟩
    · simp only [Footprints.spineOf] at hsp
      simp only [spineCells, hds_none, entriesAt, hsp, hls, Option.bind_some, spineEntries, Option.getD_some, List.append_nil] at hl
      exact ⟨hcs loc hl, hcell_lt sp loc hsp_lt (by simp [entriesAt, hls, spineEntries, hl])⟩
  · simp only [Bool.and_eq_true] at hbuf_fo
    obtain ⟨hbuf, hfo⟩ := hbuf_fo
    obtain ⟨⟨bv, hvb, hbv_ge⟩, hcells_ge, hclean⟩ := CallEffects.Effect.callPost_freshBuffer hbuf hcp
    obtain ⟨⟨fs, cd, oid, rfl⟩, hown⟩ := CallEffects.Effect.callPost_freshObject hfo hcp
    have hown_lt : ∀ k loc, fs.lookup k = some loc → loc < s'.h.length := by
      intro k loc hlk
      have hsr := hrefU (.slot k loc) (TolerantFrames.Reach.slot_mem_refs (lookup_mem_pair hlk))
      simp only [RefOk, SlotRole] at hsr
      cases hr : roleAt U loc with
      | none => rw [hr] at hsr; cases hsr
      | some _ => have := roleAt_lt hr; omega
    have hds_lt : ∀ sp, HeapKnowledge.descriptorSpine (.objAt fs cd oid) = some sp → sp < s'.h.length := by
      intro sp hds
      cases cd with
      | view sv f m =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
        have hsr := hrefU _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
        obtain ⟨b, o, hrc⟩ := hsr.2
        have := roleAt_lt hrc; omega
      | _ => simp [HeapKnowledge.descriptorSpine] at hds
    have hds_ge : ∀ sp, HeapKnowledge.descriptorSpine (.objAt fs cd oid) = some sp → s.h.length ≤ sp := by
      intro sp hds
      by_cases hlt : sp < s.h.length
      · exfalso
        simp only [HeapKnowledge.viewBufferOf, hds] at hvb
        cases hgs : s'.h[sp]? with
        | none => rw [hgs] at hvb; cases hvb
        | some w =>
          rw [hgs] at hvb
          cases w with
          | viewSpine f' b' cs' =>
            simp only [Option.some.injEq] at hvb; subst hvb
            have hlenS : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
            have hsp_ltW : sp < (roles s.W).length := by simp [roles]; omega
            obtain ⟨r, hrS⟩ : ∃ r, roleAt s.W sp = some r := ⟨(roles s.W)[sp]'hsp_ltW, List.getElem?_eq_getElem hsp_ltW⟩
            have hrU : roleAt U sp = some r := WExt_roleAt hWext (by simpa [roleAt_trunc] using hrS)
            obtain ⟨w₀, hw₀, hcat0, _⟩ := s.ok.2 sp r hrS
            obtain ⟨w₁, hw₁, hcat1, _⟩ := hokU.2 sp r hrU
            rw [hgs] at hw₁; cases hw₁
            cases hbk : r.base with
            | spine sf =>
              cases sf with
              | array => simp only [Cat, hbk] at hcat1; obtain ⟨_, hEq⟩ := hcat1; cases hEq
              | view f0 N0 b0 =>
                simp only [Cat, hbk] at hcat0 hcat1
                obtain ⟨cs0, hEq0, _⟩ := hcat0; subst hEq0
                obtain ⟨_, hEq1, _⟩ := hcat1; cases hEq1
                have hblt := HeapOk.view_buf_lt s.ok hw₀
                omega
            | field _ | cell _ | elem => simp only [Cat, hbk, isSourceVal] at hcat1; cases hcat1
            | identity => simp only [Cat, hbk] at hcat1; cases hcat1
          | _ => cases hvb
      · exact Nat.le_of_not_lt hlt
    refine ⟨fun loc hl => ?_, fun loc hl => ?_, hclean⟩
    · simp only [HeapKnowledge.elementsOf] at hl
      cases hlk : fs.lookup arraySpineKey with
      | some sp =>
        rw [hlk] at hl; simp only [Option.some.injEq] at hl; subst hl
        exact ⟨hown sp (List.mem_map.mpr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩), hown_lt _ _ hlk⟩
      | none =>
        rw [hlk] at hl
        cases cd with
        | view sv f m =>
          simp only [Option.some.injEq] at hl; subst hl
          exact ⟨hds_ge sv rfl, hds_lt sv rfl⟩
        | _ => cases hl
    · refine ⟨hcells_ge loc hl, ?_⟩
      simp only [spineCells, Footprints.fieldsOf, List.mem_append] at hl
      rcases hl with hl | hl
      · cases hlk : fs.lookup arraySpineKey with
        | none => rw [hlk] at hl; simp [entriesAt] at hl
        | some sp => rw [hlk] at hl; exact hcell_lt sp loc (hown_lt _ _ hlk) hl
      · cases hds : HeapKnowledge.descriptorSpine (.objAt fs cd oid) with
        | none => rw [hds] at hl; simp [entriesAt] at hl
        | some sp => rw [hds] at hl; exact hcell_lt sp loc (hds_lt sp hds) hl

/-- Evaluating `.readAt f rv` in a heap satisfying `AllHeapNoPriv h Priv` leaves
the heap unchanged and yields a `NoPriv Priv` value. -/
private theorem steps_readAt_allHeapNoPriv {Priv : Nat → Prop} :
    ∀ {k : Nat} {h h' : Heap} {f : PropKey} {rv v : Val},
      HeapVals h → isVal rv = true → isVal v = true → AllHeapNoPriv h Priv →
      Steps k h (.readAt f rv) h' v → h' = h ∧ NoPriv Priv v
  | 0, _, _, _, _, _, _, _, hv, _, hst => by cases hst; simp [isVal] at hv
  | k + 1, h, h', f, rv, v, hh, hrv, hv, hall, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hrv)
      | readField _ hget =>
        cases hr with
        | refl => exact ⟨rfl, hall _ _ hget⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | readProto _ _ hget =>
        exact steps_readAt_allHeapNoPriv hh (hh _ _ hget) hv hall hr
      | readMissing _ _ =>
        cases hr with
        | refl => exact ⟨rfl, NoPriv.of_inert (by exact ⟨fun a => by cases a <;> rfl, rfl⟩)⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Every plain-value term instantiated at values evaluates to a value in `ρ` or
a literal, with `RefsOk W` and `NoPriv Priv` when `freeSlotsNotIn` holds. -/
private theorem instantiate_plainVal_ok {n width : Nat} {W : WorldT n} {ρ : Env}
    {holders : List Nat} {Priv : Nat → Prop} {t : Tm}
    (hpv : ProgramTyping.isPlainValTerm t = true)
    (hun : freeSlotsNotIn width 0 holders t = true)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hρ_ok : ∀ i, RefsOk W (ρ i))
    (hhl : HoldersCoverB width ρ holders Priv) :
    isVal (instantiate 0 ρ t) = true ∧ RefsOk W (instantiate 0 ρ t) ∧ NoPriv Priv (instantiate 0 ρ t) := by
  cases t with
  | var i =>
    simp only [freeSlotsNotIn, Nat.not_lt_zero, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Nat.sub_zero] at hun
    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact ⟨hval_lt i hun.1, hρ_ok i, hhl i hun.1 (fun hm => by rw [List.contains_iff_mem.mpr hm] at hun; cases hun.2)⟩
  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
    refine ⟨rfl, fun _ hr => by simp [instantiate, refs] at hr,
      NoPriv.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩⟩
  | _ => simp [ProgramTyping.isPlainValTerm] at hpv

/-- Evaluating `.makeAt .absent ns args` with plain-value arguments in a heap
satisfying `AllHeapNoPriv h Priv` extends `h` only with those arguments,
preserving `AllHeapNoPriv h' PrivExt`. -/
private theorem steps_flatMakeAt_allHeapNoPriv {n k : Nat} {W : WorldT n} {h h' : Heap}
    {ns : List PropKey} {vs : List Tm} {v : Val} {Priv : Nat → Prop}
    (hok : HeapOk n W h) (hall : AllHeapNoPriv h Priv)
    (hvs : ∀ u ∈ vs, isVal u = true ∧ RefsOk W u ∧ NoPriv Priv u)
    (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent ns vs) h' v) :
    AllHeapNoPriv h' (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hr =>
    cases hs with
    | @makeArg _ _ _ _ _ _ _ _ ha _ hs' =>
      exact absurd hs' (value_no_step (hvs _ (List.mem_of_getElem? ha)).1)
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length ns) .absent (h.length + vs.length)) = true := rfl
      cases hr with
      | refl =>
        intro loc u hu
        by_cases hlt : loc < h.length
        · rw [List.append_assoc, List.getElem?_append_left hlt] at hu
          have hlocW : loc < (entries W).length := by
            have := hok.1.1; simp only [toList, List.length_map] at this; omega
          have ⟨e, he⟩ : ∃ e, (entries W)[loc]? = some e := ⟨(entries W)[loc], List.getElem?_eq_getElem hlocW⟩
          obtain ⟨u', hu', _, hoku⟩ := hok.2 loc e.1 (by simp [roleAt, roles, he])
          rw [hu] at hu'; cases hu'
          exact noPriv_ext hok hoku (hall loc u hu)
        · rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hu
          rcases List.mem_append.mp (List.mem_of_getElem? hu) with hmem | hnul
          · exact noPriv_ext hok (hvs u hmem).2.1 (hvs u hmem).2.2
          · simp only [List.mem_singleton] at hnul; subst hnul
            exact NoPriv.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Updating a heap satisfying `AllHeapNoPriv h Priv` at one location with a
`NoPriv Priv` value preserves `AllHeapNoPriv h' Priv`. -/
private theorem steps_writeAt_allHeapNoPriv {k : Nat} {h h' : Heap} {f : PropKey}
    {lhs rhs v : Val} {Priv : Nat → Prop}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hv : isVal v = true)
    (hall : AllHeapNoPriv h Priv) (hno : NoPriv Priv rhs)
    (hst : Steps k h (.writeAt f lhs rhs) h' v) : AllHeapNoPriv h' Priv := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | @writeField _ _ _ _ loc _ _ _ _ _ =>
      cases hr with
      | refl =>
        unfold AllHeapNoPriv
        intro m u hu
        by_cases hml : m = loc
        · subst hml
          rw [List.getElem?_set_self'] at hu
          cases hh : h[m]? with
          | none => rw [hh] at hu; cases hu
          | some _ => rw [hh] at hu; simp at hu; subst hu; exact hno
        · rw [List.getElem?_set_ne (Ne.symm hml)] at hu
          exact hall m u hu
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-! ## Bridge between `CallEffects.NoPrivRef`/`ClosedOutRef` and `Confinement.NoPriv`/`ClosedOut` -/

mutual
theorem tmVals_eq_vals (t : Tm) :
    CallEffects.tmVals t = vals allC Realm.all true true t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent => rfl
    | view s f n => rfl
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r, tmValsArgs_eq_valsArgs pre]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs caps]
  | makeAt cc ns xs =>
    cases cc with
    | absent => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | view s f n => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r,
        tmValsArgs_eq_valsArgs pre, tmValsArgs_eq_valsArgs xs]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E,
        tmValsArgs_eq_valsArgs caps, tmValsArgs_eq_valsArgs xs]
  | invoke f r args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmVals_eq_vals r, tmValsArgs_eq_valsArgs args]
  | construct f args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmValsArgs_eq_valsArgs args]
  | letE a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | readAt _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | indexAt a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | writeAt _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | test _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | ite c a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals c, tmVals_eq_vals a, tmVals_eq_vals b]
  | arith _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | arrLit xs => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
  | elemAt a i => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i]
  | setElem a i v => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i, tmVals_eq_vals v]
  | lenOf a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | spread a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | throw a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | merge _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | makeKey k a => simp [CallEffects.tmVals, vals, tmVals_eq_vals k, tmVals_eq_vals a]
  | truncSpine a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | goto E _ _ L d _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d]
  | frame E _ t L d _ _ _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d, tmVals_eq_vals t]
  | _ => rfl
termination_by structural t

theorem tmValsArgs_eq_valsArgs (xs : List Tm) :
    CallEffects.tmValsArgs xs = valsArgs allC Realm.all true true xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [CallEffects.tmValsArgs, valsArgs, tmVals_eq_vals x, tmValsArgs_eq_valsArgs xs]
termination_by structural xs
end

theorem valDirectLoc_iff_next {v : Val} {l : Nat} :
    CallEffects.valDirectLoc v l ↔ ∃ a, next v a = some l := by
  constructor
  · rintro (⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, hm⟩ | ⟨f, buf, cs, rfl, hm⟩)
    · exact ⟨.key k, by simpa [next, fieldsOf] using hlk⟩
    · exact ⟨.view, rfl⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
  · rintro ⟨a, ha⟩
    cases a with
    | key k =>
      cases v <;> simp [next, fieldsOf] at ha
      case objAt fs c i => exact .inl ⟨fs, c, i, k, rfl, ha⟩
    | view =>
      cases v <;> simp [next, HeapKnowledge.descriptorSpine] at ha
      case objAt fs cc i =>
        cases cc <;> simp at ha
        case view s f n => subst ha; exact .inr (.inl ⟨fs, f, n, i, rfl⟩)
    | cell idx =>
      cases v <;> simp [next, spineEntries] at ha
      case arr ls =>
        cases hg : ls[idx]? with
        | none => rw [hg] at ha; cases ha
        | some o =>
          rw [hg] at ha
          cases o with
          | none => cases ha
          | some l' =>
            simp at ha; subst ha
            exact .inr (.inr (.inl ⟨ls, rfl, List.mem_of_getElem? hg⟩))
      case viewSpine f buf cs =>
        cases hg : cs[idx]? with
        | none => rw [hg] at ha; cases ha
        | some l' =>
          simp [hg] at ha; subst ha
          exact .inr (.inr (.inr ⟨f, buf, cs, rfl, List.mem_of_getElem? hg⟩))
    | code _ => simp [next] at ha

mutual
theorem tmVals_trans (t : Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmVals t →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmVals t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | ((ht | hr) | hp)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inr (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inr (.inr (tmValsArgs_trans pre hp hb))
    | graph ar E K st caps k rest comp =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | (hE | hC)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (tmValsArgs_trans E hE hb))
      · exact .inr (.inr (tmValsArgs_trans caps hC hb))
  | arr ls =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | viewSpine f buf cs =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | makeAt cc ns xs =>
    cases cc with
    | absent => intro a b ha hb; exact tmValsArgs_trans xs ha hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons] at ha ⊢
      rcases ha with rfl | hx
      · simp only [CallEffects.tmVals, List.mem_singleton] at hb; exact .inl hb
      · exact .inr (tmValsArgs_trans xs hx hb)
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with ((ht | hr) | hp) | hx
      · exact .inl (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inl (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inl (.inr (tmValsArgs_trans pre hp hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
    | graph _ E _ _ caps _ _ _ =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with (hE | hC) | hx
      · exact .inl (.inl (tmValsArgs_trans E hE hb))
      · exact .inl (.inr (tmValsArgs_trans caps hC hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
  | invoke f r args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hf | hr) | hargs
    · exact .inl (.inl (tmVals_trans f hf hb))
    · exact .inl (.inr (tmVals_trans r hr hb))
    · exact .inr (tmValsArgs_trans args hargs hb)
  | construct f args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with hf | hargs
    · exact .inl (tmVals_trans f hf hb)
    · exact .inr (tmValsArgs_trans args hargs hb)
  | letE x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | readAt _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | indexAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | writeAt _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | test _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | ite c x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hc | hx) | hy
    · exact .inl (.inl (tmVals_trans c hc hb))
    · exact .inl (.inr (tmVals_trans x hx hb))
    · exact .inr (tmVals_trans y hy hb)
  | arith _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | arrLit xs => intro a b ha hb; exact tmValsArgs_trans xs ha hb
  | elemAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | setElem x y z =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hx | hy) | hz
    · exact .inl (.inl (tmVals_trans x hx hb))
    · exact .inl (.inr (tmVals_trans y hy hb))
    · exact .inr (tmVals_trans z hz hb)
  | lenOf x => intro a b ha hb; exact tmVals_trans x ha hb
  | spread x => intro a b ha hb; exact tmVals_trans x ha hb
  | throw x => intro a b ha hb; exact tmVals_trans x ha hb
  | merge _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | makeKey x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | truncSpine x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | goto E _ _ L d _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hE | hL) | hd
    · exact .inl (.inl (tmValsArgs_trans E hE hb))
    · exact .inl (.inr (tmValsArgs_trans L hL hb))
    · exact .inr (tmVals_trans d hd hb)
  | frame E _ x L d _ _ _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with ((hE | hL) | hd) | hx
    · exact .inl (.inl (.inl (tmValsArgs_trans E hE hb)))
    · exact .inl (.inl (.inr (tmValsArgs_trans L hL hb)))
    · exact .inl (.inr (tmVals_trans d hd hb))
    · exact .inr (tmVals_trans x hx hb)
  | _ => intro _ _ ha; simp [CallEffects.tmVals] at ha
termination_by structural t

theorem tmValsArgs_trans (xs : List Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmValsArgs xs →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmValsArgs xs := by
  cases xs with
  | nil => intro _ _ ha; simp [CallEffects.tmValsArgs] at ha
  | cons x xs =>
    intro a b ha hb
    simp only [CallEffects.tmValsArgs, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmValsArgs_trans xs h hb)
termination_by structural xs
end

private theorem mem_tmVals_of_codeVals {u x : Val} (h : x ∈ codeVals allC u) :
    x ∈ CallEffects.tmVals u := by
  rw [tmVals_eq_vals]
  cases u with
  | objAt fs cc i => rw [vals_objAt]; exact List.mem_cons_of_mem _ h
  | _ => simp [codeVals] at h

private theorem mem_tmVals_of_codeReach {u x : Val} (h : CodeReach allC u x) :
    x = u ∨ x ∈ CallEffects.tmVals u := by
  induction h with
  | refl => exact .inl rfl
  | @step v y w hxy _ ih =>
    right
    have hy : y ∈ CallEffects.tmVals v := mem_tmVals_of_codeVals hxy
    rcases ih with rfl | hwy
    · exact hy
    · exact tmVals_trans v hy hwy

private theorem codeReach_of_mem_tmVals {u x : Val} (hu : isVal u = true)
    (hx : x ∈ CallEffects.tmVals u) : CodeReach allC u x := by
  cases u with
  | objAt fs cc i =>
    rw [tmVals_eq_vals, vals_objAt] at hx
    rcases List.mem_cons.mp hx with rfl | hc
    · exact .refl _
    · exact .step hc (.refl _)
  | arr ls =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | viewSpine f buf cs =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    simp only [CallEffects.tmVals, List.not_mem_nil] at hx
  | _ => simp [isVal] at hu

theorem noPrivRef_iff_noPriv {Priv : Nat → Prop} {v : Val} (hv : isVal v = true) :
    CallEffects.NoPrivRef Priv v ↔ Confinement.NoPriv Priv v := by
  constructor
  · intro h l ⟨x, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc x l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    rcases mem_tmVals_of_codeReach hcr with rfl | hm
    · have hxv : x ∈ CallEffects.tmVals x := by
        rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      exact h x hxv l hdl
    · exact h x hm l hdl
  · intro h x hx l hdl
    obtain ⟨a, hnx⟩ := valDirectLoc_iff_next.mp hdl
    exact h l ⟨x, codeReach_of_mem_tmVals hv hx, a, hnx⟩

theorem closedOutRef_iff_closedOut {h : Heap} (hh : HeapVals h) {Priv : Nat → Prop} :
    CallEffects.ClosedOutRef h Priv ↔ Confinement.ClosedOut h Priv := by
  constructor
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mp (hcl m hlt hnp v hv)
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mpr (hcl m hlt hnp v hv)

/-- Soundness of `noPrivLeakCall`: a checked direct call `.invoke (.var f) _ _`
with `f ∉ pre.holders` and `eff.preservesClosedOut = true` preserves `ClosedOut`
for the exact same `Priv` and returns a `NoPriv Priv` value. -/
theorem noPrivLeakCall_sound {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {pre : NodeConf}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hnpl : noPrivLeakCall G images codes sums c node stepK deriv pre = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hlt : ∀ loc, Priv loc → loc < s.h.length)
    (hcl : ClosedOut s.h Priv)
    (hhl : HoldersCoverB c.context.length ρ pre.holders Priv)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ClosedOut s'.h Priv := by
  unfold noPrivLeakCall at hnpl
  cases hex : node.expression with
  | invoke fn r args =>
    rw [hex] at hnpl
    cases fn with
    | var f =>
      cases hd : deriv with
      | none => rw [hd] at hnpl; cases hnpl
      | some d =>
        rw [hd] at hnpl
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnpl
        obtain ⟨⟨⟨⟨hflt, hfnh⟩, hdc⟩, hops⟩, heffOk⟩ := hnpl
        cases heff : ExpressionEffects.selectedAppEffect d with
        | none => rw [heff] at heffOk; cases heffOk
        | some eff =>
          rw [heff] at heffOk
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (fun h' v => eff.noPrivLeakPost (ExpressionEffects.calleeOf (instantiate 0 ρ (claim d).term)) s.h h' v)
              s.n s.W s.h (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_noPrivLeak_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · exact PromiseCalls.requiresTree_noPrivLeak_sound hcodes hsums d hreq heff
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hpost := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hcallee : ExpressionEffects.calleeOf (instantiate 0 ρ node.expression) = ρ f := by
            simp [hex, ExpressionEffects.calleeOf, instantiate]
          rw [hcallee] at hpost
          have hfval : isVal (ρ f) = true :=
            (meaning_value (he.2 f (c.context[f]'hflt) (List.getElem?_eq_getElem hflt))).1
          have hfn_np : NoPriv Priv (ρ f) :=
            hhl f hflt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hfnh; cases hfnh)
          have hcl' := hpost heffOk Priv hlt
            ((closedOutRef_iff_closedOut (heapVals_of_indexed s)).mpr hcl)
            ((noPrivRef_iff_noPriv hfval).mpr hfn_np)
          exact (closedOutRef_iff_closedOut (heapVals_of_indexed s')).mp hcl'
    | _ => cases hnpl
  | _ => rw [hex] at hnpl; cases hnpl

/-- **Witnessed single-node soundness of `checkNode`** (normal exits and framed
return): tracks the exact private location set `Priv ↦ Priv'`, abstracting the
typing assumptions on `ρ` (`hval_lt`, `hscoped`, `hinert_v`, `hCallKeep`) so
both ordinary (`EnvOk`) and masked scoped-callback runs can discharge it. -/
theorem checkNode_sound_normal_with_gen {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hCallKeep : confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)))
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ wp : CallEffects.WorldPreds, sp.Holds wp ρ s.h s'.h)
    (hFreshArr : freshArrCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
      (∀ loc, HeapKnowledge.elementsOf v = some loc → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, some loc ∈ spineCells s'.h v → s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      Footprints.NoNonIndexOwnFields v)
    (hNoPrivLeak : noPrivLeakCall G images codes sums c node stepK deriv (conf.at l) = true →
      ClosedOut s'.h Priv) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' := by
  let widthFn : Nat → Nat := fun (lbl : Nat) => ((claims[lbl]?).map fun (pc : PointClaim ι) => pc.context.length).getD 0
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hfrOk, houtOk⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨hbd, hcl, hof, hoa, hos, hhl, hflat⟩ := hconf
  dsimp only at hhl; rw [hwl] at hhl
  have hge : ∀ loc, Priv loc → m₀ ≤ loc := fun loc hp => (hbd loc hp).1
  have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
  have hlen : s.h.length ≤ s'.h.length := by
    have key : ∀ {j h₁ h₂ t₁ t₂}, Steps j h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length := by
      intro j h₁ h₂ t₁ t₂ hst
      induction hst with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key hsteps

  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  have hElemWriteKeep : isConfArrElemWrite c.context.length pre node.expression = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := fun hcw =>
    elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
  have unreach_run : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      (∀ loc, Priv loc → s'.h[loc]? = s.h[loc]?) ∧ ClosedOut s'.h Priv ∧ NoPriv Priv v := by
    intro hun
    have hhlv : ∀ y, y < c.context.length → y ∉ pre.holders → isVal (ρ y) = true ∧ NoPriv Priv (ρ y) :=
      fun y hy hnm => ⟨hval_lt y hy, hhl y hy hnm⟩
    have hf := freeSlotsNotIn_sound hhlv node.expression 0 hun
    have hroots := instantiate_noPriv_empty hge htb hf
    obtain ⟨hsame, hcl', hr'⟩ := steps_confined_unreachable (heapVals_of_indexed s) hsteps hlt hcl hroots
    exact ⟨hsame, hcl', noPriv_of_val hr'⟩
  have hframed : l ∈ conf.framedNodes →
      Supported (confinedFootprint pre.owned pre.ownedArr) ρ s.h s'.h := by
    intro hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfrOk
    rcases hfrOk with hnm | hun
    · rw [List.contains_iff_mem.mpr hmem] at hnm; cases hnm
    · exact confinedFootprint_supported hof hoa (unreach_run hun).1
  have houtside : ∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w pre.holders).Supported ρ s.h s'.h := by
    intro w hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at houtOk
    rcases houtOk with hno | ⟨hwAll, hcc⟩
    · have hany : conf.outsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, w), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hweq : w = c.context.length := by
        have h1 := List.all_eq_true.mp hwAll (l, w) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      subst hweq
      rcases hcc with hcc | hcw
      · exact outside_supported hcl hhl (hCallKeep hcc).1
      · exact outside_supported hcl hhl (hElemWriteKeep hcw).1
  refine ⟨hframed, houtside, fun hcw => (hElemWriteKeep hcw).1, fun hcc => (hCallKeep hcc).1, ?_⟩
  let canExtend : Bool :=
    (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
    isConfArrElemWrite c.context.length pre node.expression ||
    confinedCallNormal G images codes sums c node stepK deriv pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf false none conf.flatPriv
  suffices hpost : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) postN.owned Priv' ∧
      OwnedArrays s'.h (push v ρ) postN.ownedArr Priv' ∧
      OwnedSpines (push v ρ) postN.ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) postN.holders Priv' ∧
      (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') by
    obtain ⟨Priv', hsub, h1, h2, h3, h4, h5, h6, h7⟩ := hpost
    exact ⟨Priv', hsub, fun t pushed hmem =>
      confinedWith_edge (width := widthFn) (List.all_eq_true.mp hnormOk (t, pushed) hmem) h1 h2 h3 h4 h5 h6 h7⟩
  have hsub_priv : ∀ loc, Priv loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun _ hp => .inl hp
  have hsub_ext : canExtend = true → ∀ loc, PrivExt loc →
      Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun hc _ hp => hp.imp id (fun h => ⟨hc, h⟩)
  have hbd_ext : ∀ loc, PrivExt loc → m₀ ≤ loc ∧ loc < s'.h.length := by
    intro loc hp
    rcases hp with hp | ⟨h1, h2⟩
    · exact ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩
    · exact ⟨Nat.le_trans hm₀ h1, h2⟩
  have hof_ext : OwnedFields (push v ρ) pre.shift.owned PrivExt :=
    fun x hx loc hl => .inl (shift_ownedFields hof x hx loc hl)
  have hos_ext : OwnedSpines (push v ρ) pre.shift.ownedSpines PrivExt := by
    intro x hx
    obtain ⟨ls, hls, hall⟩ := shift_ownedSpines hos x hx
    exact ⟨ls, hls, fun loc hl => .inl (hall loc hl)⟩
  have hhl_ext : HoldersCoverB c.context.length ρ pre.holders PrivExt :=
    fun y hy hnm => noPriv_ext s.ok (hρ_ok y) (hhl y hy hnm)
  have hEmpty : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) ({} : NodeConf).owned Priv' ∧
      OwnedArrays s'.h (push v ρ) ({} : NodeConf).ownedArr Priv' ∧
      OwnedSpines (push v ρ) ({} : NodeConf).ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) ({} : NodeConf).holders Priv' ∧
      (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') :=
    ⟨fun _ => False, fun _ h => False.elim h, fun _ h => False.elim h, ClosedOut.empty _,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ h => h),
      fun _ => allHeapNoPriv_empty _⟩
  have hShiftUnreach : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      ∃ Priv' : Nat → Prop,
        (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
        (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
        ClosedOut s'.h Priv' ∧
        OwnedFields (push v ρ) pre.shift.owned Priv' ∧
        OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv' ∧
        OwnedSpines (push v ρ) pre.shift.ownedSpines Priv' ∧
        HoldersCoverB (c.context.length + 1) (push v ρ) pre.shift.holders Priv' ∧
        (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') := by
    intro hun
    obtain ⟨hsame, hcl', hnov⟩ := unreach_run hun
    refine ⟨Priv, hsub_priv, fun loc hp => ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩, hcl',
      shift_ownedFields hof, shift_ownedArrays (ownedArrays_of_same hoa hρ_ok hsame),
      shift_ownedSpines hos, shift_holdersCoverB hnov hhl, fun hfp => ?_⟩
    intro loc u hu
    by_cases hp : Priv loc
    · rw [hsame loc hp] at hu; exact hflat hfp loc u hu
    · exact hcl' loc (List.getElem?_eq_some_iff.mp hu).1 hp u hu
  dsimp only [postN, nodePostN, nodePostNCore]
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · have hce_insp : canExtend = true := by simp [canExtend, hinsp]
    simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := LocalConfinement.inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := LocalConfinement.prefix_keep hpref
    have hcl_ext : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl (fun m hm _ => hkeep m hm)
    have hoa_ext : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := by
      have hoa' := ownedArrays_of_same hoa hρ_ok (fun loc hp => hkeep loc (hlt loc hp))
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨fun loc hl => .inl ((hoa' y hy).1 loc (by simpa [push] using hl)),
             fun loc hl => .inl ((hoa' y hy).2.1 loc (by simpa [push] using hl)),
             by simpa [push] using (hoa' y hy).2.2⟩
    by_cases hfarr : (!conf.flatPriv && isFreshArrObjTerm c.context.length pre.ownedSpines node.expression) = true
    · simp only [hfarr, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfarr
      obtain ⟨hfpF, hfarr⟩ := hfarr
      by_cases halloc : conf.allocPriv.contains l = true
      · simp only [halloc, ↓reduceIte]
        cases hex : node.expression with
        | makeAt cc ns args =>
          rw [hex] at hfarr
          cases cc with
          | bound _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | graph _ _ _ _ _ _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | view _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | absent =>
          cases ns with
          | nil => simp [isFreshArrObjTerm] at hfarr
          | cons k1 ns' =>
            cases ns' with
            | nil => simp [isFreshArrObjTerm] at hfarr
            | cons k2 ns'' =>
              cases ns'' with
              | cons _ _ => simp [isFreshArrObjTerm] at hfarr
              | nil =>
                cases args with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons a1 args' =>
                  cases args' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons a2 args'' =>
                    cases args'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases a1 with
                      | var si =>
                        cases a2 with
                        | var pi =>
                      simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
                        decide_eq_true_eq] at hfarr
                      obtain ⟨⟨⟨rfl, rfl⟩, hsi⟩, hpi⟩ := hfarr
                      obtain ⟨ls, hls, hls_priv⟩ := hos si hsi
                      rw [hex] at hsteps
                      simp only [instantiate, instantiateArgs, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hls] at hsteps
                      obtain ⟨hff, hfe, hfc, hclean⟩ := steps_makeArrObj_fresh (hval_lt pi hpi) hval hsteps
                      refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                        · exact hof_ext x hx
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                            fun loc hl => .inl (hls_priv loc (hfc loc (by simpa [push] using hl))),
                            by simpa [push] using hclean⟩
                        · exact hoa_ext x hx
                        | _ => simp [isFreshArrObjTerm] at hfarr
                      | _ => simp [isFreshArrObjTerm] at hfarr
        | letE a b =>
          rw [hex] at hfarr hsteps
          cases a with
          | arrLit args =>
            cases b with
            | makeAt cc ns bargs =>
              cases cc with
              | absent =>
                cases ns with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons k1 ns' =>
                  cases ns' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons k2 ns'' =>
                    cases ns'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases bargs with
                      | nil => simp [isFreshArrObjTerm] at hfarr
                      | cons a1 bargs' =>
                        cases bargs' with
                        | nil => simp [isFreshArrObjTerm] at hfarr
                        | cons a2 bargs'' =>
                          cases bargs'' with
                          | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                          | nil =>
                            cases a1 with
                            | var z =>
                              cases z with
                              | succ _ => simp [isFreshArrObjTerm] at hfarr
                              | zero =>
                                cases a2 with
                                | var pi =>
                                  simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfarr
                                  obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hfarr
                                  have hpi_not_lt : ¬(pi < 1) := by omega
                                  simp only [instantiate, instantiateArgs, ↓reduceIte,
                                    show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                  obtain ⟨hff, hfe, hfc, hclean⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi)
                                    (hscoped (pi - 1)) hval hsteps
                                  refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                                    · exact hof_ext x hx
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                                        fun loc hl => .inr (hfc loc (by simpa [push] using hl)),
                                        by simpa [push] using hclean⟩
                                    · exact hoa_ext x hx
                                | _ => simp [isFreshArrObjTerm] at hfarr
                            | _ => simp [isFreshArrObjTerm] at hfarr
              | _ => simp [isFreshArrObjTerm] at hfarr
            | _ => simp [isFreshArrObjTerm] at hfarr
          | _ => simp [isFreshArrObjTerm] at hfarr
        | _ => rw [hex] at hfarr; simp [isFreshArrObjTerm] at hfarr
      · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
        by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
        · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
        · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
    · simp only [hfarr, Bool.false_eq_true, ↓reduceIte]
      by_cases hfobj : (isFreshObjectTerm node.expression && (!conf.flatPriv || (isFlatMakeAt node.expression && freeSlotsNotIn c.context.length 0 pre.holders node.expression))) = true
      · simp only [hfobj, ↓reduceIte]
        simp only [Bool.and_eq_true] at hfobj
        obtain ⟨hfobj, hfp_ok⟩ := hfobj
        by_cases halloc : conf.allocPriv.contains l = true
        · simp only [halloc, ↓reduceIte]
          have hff : ∀ loc ∈ fieldLocs v, s.h.length ≤ loc ∧ loc < s'.h.length := by
            cases hex : node.expression with
            | makeAt cc ns args =>
              rw [hex] at hfobj hsteps
              cases cc <;> try simp [isFreshObjectTerm] at hfobj
              simp only [instantiate] at hsteps
              exact steps_makeAt_fresh hsteps hval
            | merge d a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_merge_fresh hsteps hval
            | makeKey a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_makeKey_fresh hsteps hval
            | _ => rw [hex] at hfobj; simp [isFreshObjectTerm] at hfobj
          have hflat_ext : conf.flatPriv = true → AllHeapNoPriv s'.h PrivExt := by
            intro hfp
            simp only [hfp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hfp_ok
            obtain ⟨hfm, hun⟩ := hfp_ok
            cases hex : node.expression with
            | makeAt cc ns args =>
              cases cc with
              | absent =>
                rw [hex] at hfm hun hsteps
                simp only [isFlatMakeAt, List.all_eq_true] at hfm
                simp only [freeSlotsNotIn] at hun
                simp only [instantiate] at hsteps
                have hvs : ∀ u ∈ instantiateArgs 0 ρ args, isVal u = true ∧ RefsOk s.W u ∧ NoPriv Priv u := by
                  intro u hu
                  have hmap : instantiateArgs 0 ρ args = args.map (instantiate 0 ρ) := by
                    clear hu hsteps hun hfm hex; induction args with | nil => rfl | cons a as ih => simp [instantiateArgs]
                  rw [hmap] at hu
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
                  have huna : freeSlotsNotIn c.context.length 0 pre.holders a = true := by
                    clear hu hmap hsteps hfm hex; revert hun ha; induction args with
                    | nil => intro _ ha; cases ha
                    | cons x xs ih =>
                      intro hun ha
                      simp only [freeSlotsNotInAll, Bool.and_eq_true] at hun
                      rcases List.mem_cons.mp ha with rfl | ha'
                      · exact hun.1
                      · exact ih hun.2 ha'
                  exact instantiate_plainVal_ok (hfm a ha) huna hval_lt hρ_ok hhl
                exact steps_flatMakeAt_allHeapNoPriv s.ok (hflat hfp) hvs hval hsteps
              | _ => rw [hex] at hfm; simp [isFlatMakeAt] at hfm
            | _ => rw [hex] at hfm; simp [isFlatMakeAt] at hfm
          refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, hoa_ext, hos_ext, shift_holdersCoverB_add0 hhl_ext, hflat_ext⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
          · exact hof_ext x hx
        · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
          by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
          · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
          · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
      · simp only [hfobj, Bool.false_eq_true, ↓reduceIte]
        by_cases harr : (!conf.flatPriv && isArrLitTerm node.expression) = true
        · simp only [harr, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at harr
          obtain ⟨hfpF, harr⟩ := harr
          by_cases halloc : conf.allocPriv.contains l = true
          · simp only [halloc, ↓reduceIte]
            cases hex : node.expression with
            | arrLit args =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := steps_arrLit_fresh hsteps hval
              refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, ?_, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨ls, rfl, fun loc hl => .inr (hls loc hl)⟩
              · exact hos_ext x hx
            | _ => rw [hex] at harr; simp [isArrLitTerm] at harr
          · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
            · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
        · simp only [harr, Bool.false_eq_true, ↓reduceIte]
          by_cases hnu : (!conf.flatPriv && isNullishTerm node.expression && conf.allocPriv.contains l) = true
          · simp only [hnu, ↓reduceIte]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnu
            obtain ⟨⟨hfpF, hnu_is⟩, _⟩ := hnu
            have hv_nu : v = .nul ∨ v = .undef := by
              cases hex : node.expression <;> rw [hex] at hnu_is hsteps <;> simp [isNullishTerm] at hnu_is
              · exact .inl (PromiseCalls.steps_value rfl hsteps)
              · exact .inr (PromiseCalls.steps_value rfl hsteps)
            have hni : Inert allC v := by
              rcases hv_nu with rfl | rfl <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
            refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext,
              shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · intro loc hl; rcases hv_nu with rfl | rfl <;> simp [push, fieldLocs, fieldsOf] at hl
              · exact hof_ext x hx
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · rcases hv_nu with rfl | rfl <;>
                  exact ⟨fun loc hl => by simp [push, HeapKnowledge.elementsOf] at hl,
                    fun loc hl => by simp [push, spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt] at hl,
                    fun _ _ hf => by simp [push, fieldsOf] at hf⟩
              · exact hoa_ext x hx
          simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          cases hex : node.expression with
          | var i =>
            by_cases hilt : i < c.context.length
            · simp only [hilt, ↓reduceIte]
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hilt) hsteps
              have hheq : s'.h = s.h := by
                generalize s'.h = h1 at hsteps ⊢
                cases hsteps with
                | refl => rfl
                | next hs _ => exact absurd hs (value_no_step (hval_lt i hilt))
              subst hveq
              refine ⟨Priv, hsub_priv, hheq ▸ hbd, hheq ▸ hcl, ?_, ?_, ?_, ?_, fun hfp => hheq ▸ hflat hfp⟩
              · intro x hx
                by_cases hi : pre.owned.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · intro loc hl; exact hof i (List.contains_iff_mem.mp hi) loc (by simpa [push] using hl)
                  · exact shift_ownedFields hof x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedFields hof x hx
              · intro x hx
                by_cases hi : pre.ownedArr.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · have h0 := (hheq ▸ hoa) i (List.contains_iff_mem.mp hi)
                    simpa [push] using h0
                  · exact shift_ownedArrays (hheq ▸ hoa) x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedArrays (hheq ▸ hoa) x hx
              · intro x hx
                by_cases hi : pre.ownedSpines.contains i = true
                · simp only [hi, ↓reduceIte] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · have h0 := hos i (List.contains_iff_mem.mp hi)
                    simpa [push] using h0
                  · exact shift_ownedSpines hos x hx
                · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact shift_ownedSpines hos x hx
              · by_cases hi : pre.holders.contains i = true
                · simp only [hi, ↓reduceIte]; exact shift_holdersCoverB_add0 hhl
                · simp only [hi, Bool.false_eq_true, ↓reduceIte]
                  exact shift_holdersCoverB (hhl i hilt (fun hm => hi (List.contains_iff_mem.mpr hm))) hhl
            · simp only [hilt, ↓reduceIte]; exact hEmpty
          | readAt f a =>
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hex] at hun; simp only [hun, ↓reduceIte]; exact hShiftUnreach (hex ▸ hun)
            · simp only [hex] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
              by_cases hfp : conf.flatPriv = true
              · simp only [hfp, ↓reduceIte]
                cases a with
                | var i =>
                  by_cases hilt : i < c.context.length
                  · simp only [hilt, ↓reduceIte]
                    rw [hex] at hsteps
                    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                    obtain ⟨hheq, hnov⟩ := steps_readAt_allHeapNoPriv (heapVals_of_indexed s) (hval_lt i hilt) hval (hflat hfp) hsteps
                    exact ⟨Priv, hsub_priv, hheq ▸ hbd, hheq ▸ hcl, shift_ownedFields hof,
                      shift_ownedArrays (hheq ▸ hoa), shift_ownedSpines hos,
                      shift_holdersCoverB hnov hhl, fun _ => hheq ▸ hflat hfp⟩
                  · simp only [hilt, ↓reduceIte]; simpa [hfp] using hEmpty
                | _ => simpa [hfp] using hEmpty
              · simp only [hfp, Bool.false_eq_true, ↓reduceIte]
                by_cases hinert : inertTy G c.type = true
                · simp only [hinert, ↓reduceIte]
                  have hni : Inert allC v := hinert_v hinert
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => False.elim h⟩
                · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB_add0 hhl_ext, fun h => False.elim h⟩
          | _ =>
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hex] at hun; simp only [hun, ↓reduceIte]; exact hShiftUnreach (hex ▸ hun)
            · simp only [hex] at hun; simp only [hun, Bool.false_eq_true, ↓reduceIte]
              by_cases hfp : conf.flatPriv = true
              · simp only [hfp, ↓reduceIte]; simpa [hfp] using hEmpty
              · simp only [hfp, Bool.false_eq_true, ↓reduceIte]
                by_cases hinert : inertTy G c.type = true
                · simp only [hinert, ↓reduceIte]
                  have hni : Inert allC v := hinert_v hinert
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => False.elim h⟩
                · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                    shift_holdersCoverB_add0 hhl_ext, fun h => False.elim h⟩
  · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
    · simp only [hun, ↓reduceIte]
      by_cases hfa : (!conf.flatPriv && freshArrCallNormal G images codes sums c node stepK deriv pre && conf.allocPriv.contains l) = true
      · simp only [hfa, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfa
        obtain ⟨⟨hfpF, hfac⟩, _⟩ := hfa
        have hcc : confinedCallNormal G images codes sums c node stepK deriv pre = true := by
          cases hd : deriv with
          | none => rw [hd] at hfac; simp [freshArrCallNormal] at hfac
          | some d =>
            rw [hd] at hfac; simp only [freshArrCallNormal, Bool.and_eq_true] at hfac
            cases he0 : ExpressionEffects.selectedEffect d with
            | none => rw [he0] at hfac; simp at hfac
            | some eff =>
              rw [he0] at hfac; simp only [Bool.and_eq_true] at hfac
              simp only [confinedCallNormal, hfac.1.1, hfac.1.2, he0, hfac.2.1, Bool.true_or, Bool.and_self]
        have hce_fa : canExtend = true := by simp [canExtend, hcc]
        obtain ⟨hkeep_out, hoa_c, hel_v, hcells_v, hclean_v⟩ := hFreshArr hfac
        have hcl_ext : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl hkeep_out
        have hoa_v : OwnedArrays s'.h (push v ρ) (0 :: pre.shift.ownedArr) PrivExt := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun loc hl => .inr (hel_v loc hl), fun loc hl => .inr (hcells_v loc hl), by simpa [push] using hclean_v⟩
          · exact shift_ownedArrays hoa_c x hx
        exact ⟨PrivExt, hsub_ext hce_fa, hbd_ext, hcl_ext, hof_ext, hoa_v, hos_ext, shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
      · simp only [hfa, Bool.false_eq_true, ↓reduceIte]; exact hShiftUnreach hun
    · simp only [hun, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : (!conf.flatPriv && isConfArrElemWrite c.context.length pre node.expression) = true
      · simp only [hcw, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcw
        obtain ⟨hfpF, hcw⟩ := hcw
        have hce_cw : canExtend = true := by simp [canExtend, hcw]
        obtain ⟨hkeep_out, hoa_c, rfl⟩ := hElemWriteKeep hcw
        exact ⟨PrivExt, hsub_ext hce_cw, hbd_ext, closedOut_of_keep_outside s.ok hcl hkeep_out, hof_ext,
          shift_ownedArrays hoa_c, hos_ext, shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
        have hExtraKeep : (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)) = true →
            (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
            OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
          intro hxc
          simp only [Bool.and_eq_true] at hxc
          obtain ⟨hec, hsp_any⟩ := hxc
          cases hxs : extraSpec with
          | none => rw [hxs] at hsp_any; cases hsp_any
          | some sp =>
            rw [hxs] at hsp_any
            simp only [Option.any_some, specConfined] at hsp_any
            cases hconv : specToFootprint sp with
            | none => rw [hconv] at hsp_any; cases hsp_any
            | some Φ =>
              rw [hconv] at hsp_any
              obtain ⟨wp, hholds⟩ := hextra_conf hec sp hxs
              exact frameConfined_sound hsp_any (specToFootprint_post hconv hholds) s.ok s'.ok hof hoa hρ_ok hρ'_ok
        have hCallCase : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
              (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true →
            ∃ Priv' : Nat → Prop,
              (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
              (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
              ClosedOut s'.h Priv' ∧
              OwnedFields (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).owned Priv' ∧
              OwnedArrays s'.h (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedArr Priv' ∧
              OwnedSpines (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedSpines Priv' ∧
              HoldersCoverB (c.context.length + 1) (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).holders Priv' ∧
              (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') := by
          intro hcc0
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcc0
          obtain ⟨hfpF, hcc⟩ := hcc0
          have hce_cc : canExtend = true := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · simp [canExtend, h1]
            · simp [canExtend, h2]
          obtain ⟨hkeep_out, hoa_c⟩ : (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
              OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · exact hCallKeep h1
            · exact hExtraKeep h2
          have hcl_c : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl hkeep_out
          have hoa_sh : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := shift_ownedArrays hoa_c
          by_cases hinert : inertTy G c.type = true
          · simp only [hinert, ↓reduceIte]
            have hni : Inert allC v := hinert_v hinert
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext,
              shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
          · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext,
              shift_holdersCoverB_add0 hhl_ext, fun h => by rw [h] at hfpF; cases hfpF⟩
        have hNplCase : (!conf.flatPriv && noPrivLeakCall G images codes sums c node stepK deriv pre) = true →
            ∃ Priv' : Nat → Prop,
              (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
              (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
              ClosedOut s'.h Priv' ∧
              OwnedFields (push v ρ) (if inertTy G c.type then { pre.shift with ownedArr := [] } else { pre.shift with ownedArr := [], holders := 0 :: pre.shift.holders }).owned Priv' ∧
              OwnedArrays s'.h (push v ρ) (if inertTy G c.type then { pre.shift with ownedArr := [] } else { pre.shift with ownedArr := [], holders := 0 :: pre.shift.holders }).ownedArr Priv' ∧
              OwnedSpines (push v ρ) (if inertTy G c.type then { pre.shift with ownedArr := [] } else { pre.shift with ownedArr := [], holders := 0 :: pre.shift.holders }).ownedSpines Priv' ∧
              HoldersCoverB (c.context.length + 1) (push v ρ) (if inertTy G c.type then { pre.shift with ownedArr := [] } else { pre.shift with ownedArr := [], holders := 0 :: pre.shift.holders }).holders Priv' ∧
              (conf.flatPriv = true → AllHeapNoPriv s'.h Priv') := by
          intro hnpl0
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnpl0
          obtain ⟨hfpF, hnplc⟩ := hnpl0
          have hcl' := hNoPrivLeak hnplc
          by_cases hinert : inertTy G c.type = true
          · simp only [hinert, ↓reduceIte]
            exact ⟨Priv, hsub_priv, fun loc hp => ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩, hcl',
              shift_ownedFields hof, (fun _ hx => by cases hx),
              shift_ownedSpines hos, shift_holdersCoverB (NoPriv.of_inert (hinert_v hinert)) hhl, fun h => by rw [h] at hfpF; cases hfpF⟩
          · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Priv, hsub_priv, fun loc hp => ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩, hcl',
              shift_ownedFields hof, (fun _ hx => by cases hx),
              shift_ownedSpines hos, shift_holdersCoverB_add0 hhl, fun h => by rw [h] at hfpF; cases hfpF⟩
        cases hex : node.expression with
        | writeAt f a b =>
          cases a with
          | var x =>
            cases b with
            | var y =>
              by_cases hwc : (f != arraySpineKey && x < c.context.length && y < c.context.length &&
                  (!pre.holders.contains y || (!conf.flatPriv && pre.owned.contains x))) = true
              · simp only [hwc, ↓reduceIte]
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
                  Bool.not_eq_true', List.contains_iff_mem] at hwc
                obtain ⟨⟨⟨hfne, hxlt⟩, hylt⟩, hy_or_x⟩ := hwc
                rw [hex] at hsteps; simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                have hcond : NoPriv Priv (ρ y) ∨ ∀ loc ∈ fieldLocs (ρ x), Priv loc :=
                  hy_or_x.imp (fun hnm => hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)) (fun h => hof x h.2)
                obtain ⟨hlenw, hcl', -, hsp⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval hfne (hρ_ok x) hcl hcond hsteps
                have hbd' : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < s'.h.length := by
                  intro loc hp; rw [hlenw]; exact hbd loc hp
                have hoa' : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv := by
                  intro z hz
                  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
                  refine ⟨fun loc hl => (hoa z₀ hz₀).1 loc (by simpa [push] using hl), fun loc hl => ?_,
                    by simpa [push] using (hoa z₀ hz₀).2.2⟩
                  have := hsp (ρ z₀) (hρ_ok z₀)
                  exact (hoa z₀ hz₀).2.1 loc (by simpa [push, this] using hl)
                have hflat' : conf.flatPriv = true → AllHeapNoPriv s'.h Priv := by
                  intro hfp
                  have hnoy : NoPriv Priv (ρ y) := by
                    rcases hy_or_x with hnm | ⟨hfpF, _⟩
                    · exact hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)
                    · rw [hfp] at hfpF; cases hfpF
                  exact steps_writeAt_allHeapNoPriv (hval_lt x hxlt) (hval_lt y hylt) hval (hflat hfp) hnoy hsteps
                have hvnul : v = .nul := by
                  have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hx : ρ x = rx at hsteps hvx
                  generalize hy : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ _ _ =>
                      cases hr with
                      | refl => rfl
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                subst hvnul
                exact ⟨Priv, hsub_priv, hbd', hcl', shift_ownedFields hof, hoa', shift_ownedSpines hos,
                  shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl, hflat'⟩
              · simp only [hwc, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
            | _ =>
              by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
                    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
              · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
              · by_cases hnpl : (!conf.flatPriv && noPrivLeakCall G images codes sums c node stepK deriv pre) = true
                · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hNplCase hnpl
                · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hEmpty
          | _ =>
            by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
                  (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
            · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
            · by_cases hnpl : (!conf.flatPriv && noPrivLeakCall G images codes sums c node stepK deriv pre) = true
              · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hNplCase hnpl
              · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hEmpty
        | _ =>
          by_cases hcc : (!conf.flatPriv && (confinedCallNormal G images codes sums c node stepK deriv pre ||
                (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)))) = true
          · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
          · by_cases hnpl : (!conf.flatPriv && noPrivLeakCall G images codes sums c node stepK deriv pre) = true
            · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hNplCase hnpl
            · simpa only [hex, hcc, hnpl, Bool.false_eq_true, ↓reduceIte] using hEmpty

theorem checkNode_sound_normal_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ wp : CallEffects.WorldPreds, sp.Holds wp ρ s.h s'.h) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' :=
  checkNode_sound_normal_with_gen hchk hwl
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    he.1 (fun hinert => inertTy_sound hinert (he'.2 0 c.type rfl))
    hρ_ok hρ'_ok hm₀ htb hconf hval hsteps
    (fun hcc => by
      unfold confinedCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
                (fun x hx => (hconf.2.2.2.1 x hx).2.2)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          rcases Bool.or_eq_true_iff.mp hfc with hfr | hsp
          · have hpf : Post (PromiseCalls.callerFrame eff node.expression) ρ s.h s'.h :=
              PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
            exact frameConfined_sound hfr hpf s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok
          · cases hcs : PromiseCalls.callerSpec eff node.expression with
            | none => rw [hcs] at hsp; cases hsp
            | some sp =>
              rw [hcs] at hsp
              simp only [Option.any_some, specConfined] at hsp
              cases hconv : specToFootprint sp with
              | none => rw [hconv] at hsp; cases hsp
              | some Φ =>
                rw [hconv] at hsp
                have hholds := PromiseCalls.callerSpec_holds hcs hcp
                exact frameConfined_sound hsp (specToFootprint_post hconv hholds) s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok)
    hextra_conf
    (fun hfac => by
      unfold freshArrCallNormal at hfac
      cases hd : deriv with
      | none => rw [hd] at hfac; cases hfac
      | some d =>
        rw [hd] at hfac
        simp only [Bool.and_eq_true] at hfac
        obtain ⟨⟨hdc, hops⟩, hfc_fr⟩ := hfac
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc_fr; cases hfc_fr
        | some eff =>
          rw [heff] at hfc_fr
          simp only [Bool.and_eq_true] at hfc_fr
          obtain ⟨hfc, hfr⟩ := hfc_fr
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_clean hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
                (fun x hx => (hconf.2.2.2.1 x hx).2.2)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf : Post (PromiseCalls.callerFrame eff node.expression) ρ s.h s'.h :=
            PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          obtain ⟨hkeep_out, hoa_c⟩ := frameConfined_sound hfc hpf s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok
          obtain ⟨hel_v, hcells_v, hclean_v⟩ := freshArrResult_owned hfr hsafe hsteps hval hkn
          exact ⟨hkeep_out, hoa_c, hel_v, hcells_v, hclean_v⟩)
    (fun hnpl =>
      noPrivLeakCall_sound hnpl hcodes hsums he hkS
        (fun loc hp => (hconf.1 loc hp).2) hconf.2.1 (by have := hconf.2.2.2.2.2.1; dsimp only at this; rwa [hwl] at this)
        hval href hsteps hkn)

/-- **Single-node soundness of `checkNode`** (normal exits and framed return):
wrapper over `checkNode_sound_normal_with`. -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
        t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h := by
  obtain ⟨Priv, hcw⟩ := hconf
  obtain ⟨h1, h2, _, _, Priv', _, hex⟩ :=
    checkNode_sound_normal_with hchk hcodes hsums hwl he he' hρ_ok hρ'_ok hkS hm₀ htb hcw hval href hsteps hkn
      (fun h => by cases h)
  exact ⟨h1, h2, fun t pushed hmem => ⟨Priv', hex t pushed hmem⟩⟩

/-- **Single-node soundness of `checkNode` on the handler edge** with `Priv = ∅`. -/
theorem checkNode_sound_handler_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h (fun _ => False) := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ho⟩, ha⟩, hs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩ := hchk
  refine ⟨fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_, fun _ => allHeapNoPriv_empty h⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

/-- **Single-node soundness of `checkNode` on the handler edge**: the handler
target's `owned`, `ownedArr`, `ownedSpines` are empty, so `ConfinedAt` holds
at `Priv = ∅` for every heap and environment. -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h :=
  ⟨fun _ => False, checkNode_sound_handler_with hchk hh⟩

/-! ## Entry-old public heap closure and caller-side `@state` framing -/

/-- Entry-old publicness and fresh-field invariant at `(l, ρ, h)`:
1. When `(conf.at l).publicSlots` is non-empty, `OldPublicClosed W₀ h₀ h` holds
   and every slot in `(conf.at l).publicSlots` holds a `DirectOldPublic W₀ h₀` value.
2. Every slot in `(conf.at l).freshFields` has all own field locations (including
   `arraySpineKey`) at or above `h₀.length`. -/
def OldPublicAt {k₀ : Nat} (conf : Table) (l : Nat) (ρ : Env) (W₀ : WorldT k₀) (h₀ h : Heap) : Prop :=
  ((conf.at l).publicSlots ≠ [] →
    ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
    ∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) ∧
  (∀ x ∈ (conf.at l).freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)

theorem oldPublicAt_empty {k₀ : Nat} {conf : Table} {l : Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : (conf.at l).publicSlots = []) (hf : (conf.at l).freshFields = []) : OldPublicAt conf l ρ W₀ h₀ h :=
  ⟨fun hne => absurd he hne, fun _ hx => by rw [hf] at hx; cases hx⟩

theorem oldPublicAt_edge {k₀ : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : post.publicSlots ≠ [] →
      ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
      ∀ x ∈ post.publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x))
    (hfresh : ∀ x ∈ post.freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc) :
    OldPublicAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W₀ h₀ h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hP := he.1.1.1.1.1.2
  have hF := he.1.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨fun hne => ?_, fun x hx fk loc hfl => ?_⟩
  · cases hd : (conf.at t).publicSlots with
    | nil => exact absurd hd hne
    | cons y ys =>
      have hy : y ∈ (conf.at t).publicSlots := by rw [hd]; exact List.mem_cons_self
      have hy_in := (hP y hy).2
      have hne_post : post.publicSlots ≠ [] := fun hp => by rw [hp] at hy_in; cases hy_in
      obtain ⟨hcl, hpub⟩ := hpost hne_post
      refine ⟨hcl, fun x hx => ?_⟩
      simp only [mapEnv, hpush]
      exact hpub _ (hP x (hd ▸ hx)).2
  · simp only [mapEnv, hpush] at hfl
    exact hfresh _ (hF x hx).2 fk loc hfl

/-- Every location selected by a `localRegion owned ownedArr freshF` lies at or
above `m₀`. -/
theorem localRegion_mem_ge {m₀ : Nat} {h : Heap} {ρ : Env} {owned ownedArr freshF : List Nat} {Priv : Nat → Prop}
    (hbd : ∀ l, Priv l → m₀ ≤ l)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → m₀ ≤ loc)
    {r : Region} (hlr : localRegion owned ownedArr freshF r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    m₀ ≤ l := by
  cases r with
  | field x fk =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, beq_iff_eq] at hm
    rcases hlr with hfx | hloc
    · exact hff x hfx fk l (lookup_mem_pair hm)
    · split at hloc
      · rename_i heq
        have hfk : fk = arraySpineKey := by simpa using heq
        subst hfk
        have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
        have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
          cases hρx : ρ x with
          | objAt fs c oid =>
            rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
            simp [HeapKnowledge.elementsOf, hm]
          | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
        exact hbd l ((hoa x hx).1 l hel)
      · rename_i hne
        have hfk : fk ≠ arraySpineKey := by simpa using hne
        have hx : x ∈ owned := List.contains_iff_mem.mp hloc
        have hfl : l ∈ fieldLocs (ρ x) := by
          simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
          exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
        exact hbd l (hof x hx l hfl)
  | fields x =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    rcases hlr with hfx | hox
    · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
      exact hff x hfx fk l' hmem
    · exact hbd l (hof x hox l hm)
  | cells x =>
    simp only [localRegion, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact hbd l ((hoa x hlr).2.1 l hm)
  | spine x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      exact hbd l ((hoa x hlr).1 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | path x p fk =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      rcases hlr with hfx | hloc
      · exact hff x hfx fk l (lookup_mem_pair hm)
      · split at hloc
        · rename_i heq
          have hfk : fk = arraySpineKey := by simpa using heq
          subst hfk
          have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
          have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
            cases hρx : ρ x with
            | objAt fs c oid =>
              rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
              simp [HeapKnowledge.elementsOf, hm]
            | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
          exact hbd l ((hoa x hx).1 l hel)
        · rename_i hne
          have hfk : fk ≠ arraySpineKey := by simpa using hne
          have hx : x ∈ owned := List.contains_iff_mem.mp hloc
          have hfl : l ∈ fieldLocs (ρ x) := by
            simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
            exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
          exact hbd l (hof x hx l hfl)
    | cons _ _ => simp [localRegion] at hlr
  | pathFields x p =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      rcases hlr with hfx | hox
      · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
        exact hff x hfx fk l' hmem
      · exact hbd l (hof x hox l hm)
    | cons _ _ => simp [localRegion] at hlr
  | pathCells x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      exact hbd l ((hoa x hlr).2.1 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | _ => cases hlr

/-- Soundness of `modCallSpec`: recovers `sp.wf` and `sp.Holds (CallEffects.WorldPreds.ofWorld s.W)`. -/
theorem modCallSpec_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {sp : CallEffects.EffectSpec} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hms : modCallSpec G images codes sums c node stepK deriv = some sp)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    sp.wf = true ∧ sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
  unfold modCallSpec at hms
  cases hd : deriv with
  | none => rw [hd] at hms; cases hms
  | some d =>
    rw [hd] at hms
    dsimp only at hms
    by_cases hcond : (derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d) = true
    · simp only [hcond, ↓reduceIte] at hms
      obtain ⟨hdc, hops⟩ := Bool.and_eq_true_iff.mp hcond
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hms; cases hms
      | some eff =>
        rw [heff] at hms
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        dsimp only at hms
        cases hcs : PromiseCalls.callerSpec eff node.expression with
        | some sp' =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          exact ⟨PromiseCalls.callerSpec_wf hcs, PromiseCalls.callerSpec_holds hcs hcp⟩
        | none =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          refine ⟨by simp [CallEffects.EffectSpec.ofFootprint, CallEffects.EffectSpec.wf, CallEffects.EffectRegion.wf], ?_⟩
          exact (CallEffects.EffectSpec.holds_base_keep_iff _ _ _ _ _).mpr
            (PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp))
    · simp only [hcond] at hms; cases hms

/-- `ConfinedClosure` factory invariant at `(l, ρ, W, h)`: every slot in
`(conf.at l).modClosure` holds a factory closure whose direct call from any
heap `h1` at least as long as `h` modifies only locations `loc` with
`isConfined W loc = true`. -/
def ModClosureAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  ∀ x ∈ (conf.at l).modClosure,
    ∀ {k : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
      h.length ≤ h1.length →
      (∀ a ∈ args, isVal a = true) →
      Steps k h1 (.invoke (ρ x) .undef args) h2 u →
      isVal u = true →
      ∀ loc, loc < h1.length → isConfined W loc = false → h2[loc]? = h1[loc]?

theorem modClosureAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (he : (conf.at l).modClosure = []) : ModClosureAt conf l ρ W h := by
  intro x hx; rw [he] at hx; cases hx

private theorem isConfined_false_of_admissible {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') {loc : Nat} (hnc : isConfined s'.W loc = false) :
    isConfined s.W loc = false := by
  cases h : isConfined s.W loc with
  | false => rfl
  | true =>
    exfalso
    simp only [isConfined, Option.any_eq_true] at h
    obtain ⟨r, hr, ho⟩ := h
    have hr' : roleAt s'.W loc = some r := by
      have ht : roleAt (trunc s'.n ha.1 s.W) loc = some r := by rwa [roleAt_trunc]
      exact WExt_roleAt ha.2 ht
    simp [isConfined, hr', ho] at hnc

theorem modClosureAt_transfer_le {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hle : s.h.length ≤ s'.h.length)
    (hmc : ModClosureAt conf l ρ s.W s.h) :
    ModClosureAt conf l ρ s'.W s'.h := by
  intro x hx k h1 h2 u args h1le hargs hst hv loc hlt hnc
  exact hmc x hx (Nat.le_trans hle h1le) hargs hst hv loc hlt (isConfined_false_of_admissible ha hnc)

theorem modClosureAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h) (hmc : ModClosureAt conf l ρ s.W s.h) :
    ModClosureAt conf l ρ s'.W s'.h :=
  modClosureAt_transfer_le ha (by rw [hh]; exact Nat.le_refl _) hmc

theorem modClosureAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modClosure,
      ∀ {k : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
        h.length ≤ h1.length →
        (∀ a ∈ args, isVal a = true) →
        Steps k h1 (.invoke (push v ρ x) .undef args) h2 u →
        isVal u = true →
        ∀ loc, loc < h1.length → isConfined W loc = false → h2[loc]? = h1[loc]?) :
    ModClosureAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.2.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k h1 h2 u args h1le hargs hst hv loc hlt hnc
  simp only [mapEnv, hpush] at hst
  exact hpost _ (hM x hx).2 h1le hargs hst hv loc hlt hnc

omit [DecidableEq ι] in
private theorem instantiateArgs_isVal_of_pureVal {G : NormalGraph ι} {ctx : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n}
    (he : EnvOk G ctx ρ n W) :
    ∀ {args : List Tm}, args.all (isPureValArgLocal ctx.length) = true →
      ∀ a ∈ instantiateArgs 0 ρ args, isVal a = true
  | [], _, _, ha => by cases ha
  | e :: es, hall, a, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [instantiateArgs, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · cases e with
      | var i =>
        simp only [isPureValArgLocal, decide_eq_true_eq] at hall
        obtain ⟨A, hA⟩ : ∃ A, ctx[i]? = some A := ⟨ctx[i], List.getElem?_eq_getElem hall.1⟩
        simpa [instantiate] using (meaning_value (he.2 i A hA)).1
      | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
      | _ => simp [isPureValArgLocal] at hall
    · exact instantiateArgs_isVal_of_pureVal he hall.2 a hmem

protected theorem steps_len_le {k : Nat} {h h' : Heap} {t t' : Tm} (hst : Steps k h t h' t') :
    h.length ≤ h'.length := by
  induction hst with
  | refl => exact Nat.le_refl _
  | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih

/-- Soundness of `modCallSpecWith`: recovers `sp.wf` and `sp.Holds (CallEffects.WorldPreds.ofWorld s.W)`,
discharging `modClosureSpec` from `ModClosureAt`. -/
theorem modCallSpecWith_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {conf : Table} {l : Nat}
    {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {sp : CallEffects.EffectSpec} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    sp.wf = true ∧ sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h := by
  unfold modCallSpecWith at hms
  by_cases hmc : isModClosureCallTerm c.context.length (conf.at l).modClosure node.expression = true
  · simp only [hmc, ↓reduceIte, Option.some.injEq] at hms; subst hms
    refine ⟨rfl, LocalConfinement.steps_len_le hsteps, fun loc u hu => ?_⟩
    cases hex : node.expression with
    | invoke fn recv args =>
      rw [hex] at hmc hsteps
      cases fn with
      | var fi =>
        cases recv with
        | undef =>
          simp only [isModClosureCallTerm, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hmc
          obtain ⟨⟨_, hfimem⟩, hargs_ok⟩ := hmc
          have hargs_v := instantiateArgs_isVal_of_pureVal he hargs_ok
          have hst' : Steps k s.h (.invoke (ρ fi) .undef (instantiateArgs 0 ρ args)) s'.h v := by
            simpa [instantiate] using hsteps
          have hlt : loc < s.h.length := (List.getElem?_eq_some_iff.mp hu).1
          cases hc : isConfined s.W loc with
          | true =>
            have hlt' : loc < s'.h.length := Nat.lt_of_lt_of_le hlt (LocalConfinement.steps_len_le hsteps)
            refine ⟨s'.h[loc]'hlt', List.getElem?_eq_getElem hlt', ?_⟩
            simp [modClosureSpec, CallEffects.EffectSpec.bnd, CallEffects.EffectSpec.cov,
              CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hc,
              CallEffects.maxChanges, Footprints.Change.Holds]
          | false =>
            have hkeep := hmcl fi hfimem (Nat.le_refl _) hargs_v hst' hval loc hlt hc
            refine ⟨u, by rw [hkeep, hu], ?_⟩
            simp [modClosureSpec, CallEffects.EffectSpec.bnd, CallEffects.EffectSpec.cov,
              CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hc,
              Footprints.Change.Holds]
        | _ => simp [isModClosureCallTerm] at hmc
      | _ => simp [isModClosureCallTerm] at hmc
    | _ => rw [hex] at hmc; simp [isModClosureCallTerm] at hmc
  · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hms
    exact modCallSpec_sound hms hcodes hsums he hkS hval href hsteps hkn

theorem callNormalFrame_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {fr : Footprint} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hcf : callNormalFrame G images codes sums c node stepK deriv = some fr)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    Footprints.Post fr ρ s.h s'.h := by
  unfold callNormalFrame at hcf
  cases hd : deriv with
  | none => rw [hd] at hcf; cases hcf
  | some d =>
    rw [hd] at hcf
    dsimp only at hcf
    by_cases hcond : (derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d) = true
    · simp only [hcond, ↓reduceIte] at hcf
      obtain ⟨hdc, hops⟩ := Bool.and_eq_true_iff.mp hcond
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hcf; cases hcf
      | some eff =>
        rw [heff] at hcf
        simp only [Option.some.injEq] at hcf; subst hcf
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        exact PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
    · simp only [hcond] at hcf; cases hcf

/-- Soundness of `callFrameNodes`: every `(l, fr) ∈ conf.callFrameNodes` yields
a valid `FrameSpec.modSpec (EffectSpec.ofFootprint fr) []` for Rule Meet. -/
theorem checkNode_sound_callFrame {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ fr, (l, fr) ∈ conf.callFrameNodes →
      (FrameSpec.modSpec (CallEffects.EffectSpec.ofFootprint fr) []).SupportedIn stepK ρ s.h s'.h := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, hcfOk⟩, _⟩⟩, _⟩, _⟩, _⟩ := hchk
  intro fr hmem
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcfOk
    rcases hcfOk with hno | hall
    · have hany : conf.callFrameNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, fr), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hcf : callNormalFrame G images codes sums c node stepK deriv = some fr := by
        have h1 := List.all_eq_true.mp hall (l, fr) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      have hpost := callNormalFrame_sound hcf hcodes hsums he hkS hval href hsteps hkn
      have hwf : (CallEffects.EffectSpec.ofFootprint fr).wf = true := by
        simp [CallEffects.EffectSpec.ofFootprint, CallEffects.EffectSpec.wf, CallEffects.EffectRegion.wf]
      have hsp := (CallEffects.EffectSpec.holds_base_keep_iff fr (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h).mpr hpost
      intro q hq T hs
      exact specKeepsFootprint_supported_gen hwf hs hsp hkS s.ok hρ_ok
        (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
        (fun _ _ _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h) hq

/-- Soundness of `specKeepsOldPublic`: every `OldPublic W₀ h₀` location keeps
its contents across a call meeting `sp.Holds wp` for any `wp` agreeing
with `isConfined W₀` below `h₀.length`. -/
private theorem specKeepsOldPublic_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {ρ : Env}
    {owned ownedArr freshF : List Nat} {Priv : Nat → Prop} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds}
    (hbd : ∀ loc, Priv loc → h₀.length ≤ loc ∧ loc < s.h.length)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays s.h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)
    (hmod : ∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m)
    (hm₀ : h₀.length ≤ s.h.length)
    (hkop : specKeepsOldPublic owned ownedArr freshF sp = true)
    (hsp : sp.Holds wp ρ s.h h') :
    ∀ m, ModuleOwnership.OldPublic W₀ h₀ m → h'[m]? = s.h[m]? := by
  simp only [specKeepsOldPublic, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hkop
  obtain ⟨hdflt, hall⟩ := hkop
  intro m hm
  have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm.1 hm₀
  obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
  have hnc : wp.modLoc m = false := by
    rw [hmod m hm.1]
    exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hm
  have hcov_keep : ∀ c ∈ sp.cov wp ρ s.h m, c = .keep := by
    intro c hc
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with (hk | rfl) | hloc
    · exact hk
    · simp only [CallEffects.EffectRegion.mem, hnc] at hrm; cases hrm
    · cases R with
      | base r =>
        have hge := localRegion_mem_ge (fun l hp => (hbd l hp).1) hof hoa hff hloc hrm
        exact absurd hm.1 (Nat.not_lt.mpr hge)
      | reach _ _ | modState | fields => simp at hloc
  have hbnd : sp.bnd wp ρ s.h m = .keep := by
    unfold CallEffects.EffectSpec.bnd
    cases hcs : sp.cov wp ρ s.h m with
    | nil => exact hdflt
    | cons c cs =>
      have hmax : CallEffects.maxChanges (c :: cs) ∈ sp.cov wp ρ s.h m := by
        rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
      exact hcov_keep _ hmax
  obtain ⟨u', hu', hch⟩ := hsp.2 m u hu
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  rw [hu', hch, hu]

/-- Soundness of `callRetAliasSlot`: when a checked call's selected effect
establishes a return-alias link to slot `a`, the normal return value equals `ρ a`. -/
theorem callRetAliasSlot_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {c : PointClaim ι} {node : Node} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {a : Nat}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val}
    (hret : callRetAliasSlot G images codes sums c node stepK deriv = some a)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    v = ρ a := by
  unfold callRetAliasSlot at hret
  cases hd : deriv with
  | none => rw [hd] at hret; cases hret
  | some d =>
    rw [hd] at hret; dsimp only at hret
    split at hret
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hdc, hops⟩ := hok
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hret; cases hret
      | some eff =>
        rw [heff] at hret
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        have hsl := PromiseCalls.sameLinks_holds hcp
        obtain ⟨lk, hlk_mem, hlk_some⟩ := List.exists_of_findSome?_eq_some hret
        split at hlk_some
        · rename_i hlt
          simp only [Option.some.injEq] at hlk_some
          have hholds := hsl lk hlk_mem
          -- `sameLinks` produces `⟨0, b + 1, true, .str "", false⟩`, so `lk.cell = 0`, `lk.alias = true`, `lk.value = b + 1`
          have hlk_shape : lk.cell = 0 ∧ lk.alias = true := by
            cases hex : node.expression with
            | invoke fn r args =>
              rw [hex] at hlk_mem
              simp only [PromiseCalls.sameLinks] at hlk_mem
              obtain ⟨F, _, hFm⟩ := List.mem_filterMap.mp hlk_mem
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hFm
              obtain ⟨p, _, b, _, rfl⟩ := hFm
              exact ⟨rfl, rfl⟩
            | _ => rw [hex] at hlk_mem; simp [PromiseCalls.sameLinks] at hlk_mem
          simp only [hlk_shape.1, hlk_shape.2, ↓reduceIte] at hholds
          have hpos_val : lk.value > 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt; exact hlt.1
          have hval_eq : lk.value = a + 1 := by omega
          rw [hval_eq] at hholds
          simpa [push] using hholds
        · cases hlk_some
    · cases hret

/-- Generalized single-node soundness of `publicSlots` and `modOutsideNodes`,
abstracting typing assumptions on `ρ` so both ordinary and masked scoped runs apply. -/
theorem checkNode_sound_oldPublic_extra_gen {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hwrite_inert : ∀ f x y, node.expression = .writeAt f (.var x) (.var y) →
      x < c.context.length → y < c.context.length → inertTy G (c.context.getD y []) = true → Inert allC (ρ y))
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (holdPubCall : oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ s.h → ModuleOwnership.OldPublicClosed W₀ h₀ s'.h)
    (hmodCall : ∀ sp, modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp →
      specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields sp = true →
      sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ wp : CallEffects.WorldPreds, (∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m) ∧ sp.Holds wp ρ s.h s'.h)
    (hretAliasPub : callRetAliasPub G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, hcl_priv, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  have hfreshPost : ∀ x ∈ freshFieldsPostN c.context.length node.expression (conf.at l),
      ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
    have hsh_ff : ∀ x ∈ (conf.at l).freshFields.map (· + 1),
        ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
      intro x hx fk loc hfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hff y hy fk loc (by simpa [push] using hfl)
    unfold freshFieldsPostN
    by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
    · simp only [hinsp, ↓reduceIte]
      by_cases hft : isFreshFieldsTerm c.context.length node.expression = true
      · simp only [hft, ↓reduceIte]
        intro x hx fk loc hfl
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [push] at hfl
          cases hex : node.expression with
          | makeAt cc ns args =>
            rw [hex] at hft hsteps
            cases cc <;> try simp [isFreshFieldsTerm] at hft
            exact Nat.le_trans hm₀ (steps_makeAt_fresh_all hsteps hval fk loc hfl).1
          | letE a b =>
            rw [hex] at hft hsteps
            cases a with
            | arrLit args =>
              cases b with
              | makeAt cc ns bargs =>
                cases cc with
                | absent =>
                  cases ns with
                  | nil => simp [isFreshFieldsTerm] at hft
                  | cons k1 ns' =>
                    cases ns' with
                    | nil => simp [isFreshFieldsTerm] at hft
                    | cons k2 ns'' =>
                      cases ns'' with
                      | cons _ _ => simp [isFreshFieldsTerm] at hft
                      | nil =>
                        cases bargs with
                        | nil => simp [isFreshFieldsTerm] at hft
                        | cons a1 bargs' =>
                          cases bargs' with
                          | nil => simp [isFreshFieldsTerm] at hft
                          | cons a2 bargs'' =>
                            cases bargs'' with
                            | cons _ _ => simp [isFreshFieldsTerm] at hft
                            | nil =>
                              cases a1 with
                              | var z =>
                                cases z with
                                | succ _ => simp [isFreshFieldsTerm] at hft
                                | zero =>
                                  cases a2 with
                                  | var pi =>
                                    simp only [isFreshFieldsTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hft
                                    obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hft
                                    have hpi_not_lt : ¬(pi < 1) := by omega
                                    simp only [instantiate, instantiateArgs, ↓reduceIte,
                                      show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                    exact Nat.le_trans hm₀ (steps_letArrObj_fresh_all hval hsteps fk loc hfl).1
                                  | _ => simp [isFreshFieldsTerm] at hft
                              | _ => simp [isFreshFieldsTerm] at hft
                | _ => simp [isFreshFieldsTerm] at hft
              | _ => simp [isFreshFieldsTerm] at hft
            | _ => simp [isFreshFieldsTerm] at hft
          | _ => rw [hex] at hft; simp [isFreshFieldsTerm] at hft
        · exact hsh_ff x hx fk loc hfl
      · simp only [hft, Bool.false_eq_true, ↓reduceIte]
        cases hex : node.expression with
        | var i =>
          rw [hex] at hsteps
          by_cases hvi : (decide (i < c.context.length) && (conf.at l).freshFields.contains i) = true
          · simp only [hvi, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvi
            intro x hx fk loc hfl
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [push] at hfl
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hv_eq : v = ρ i := by
                generalize hh' : s'.h = h' at hsteps
                cases hsteps with
                | refl => rfl
                | next hs _ => exact absurd hs (value_no_step (hval_lt i hvi.1))
              rw [hv_eq] at hfl; exact hff i hvi.2 fk loc hfl
            · exact hsh_ff x hx fk loc hfl
          · simp only [hvi, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
        | _ => exact hsh_ff
    · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  apply oldPublicAt_edge hedge ?_ hfreshPost
  intro hne_post
  have hne_pre : (conf.at l).publicSlots ≠ [] := by
    intro hemp
    simp only [nodePostN, publicPostN, publicPostNCore, List.isEmpty_iff.mpr hemp, ↓reduceIte] at hne_post
    exact hne_post rfl
  obtain ⟨hcl, hpub⟩ := hold_pub hne_pre
  have hsh_pub : ∀ x ∈ (conf.at l).publicSlots.map (· + 1), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa [push] using hpub y hy
  have hres_inert : inertTy G c.type = true → ModuleOwnership.DirectOldPublic W₀ h₀ v := fun hi =>
    ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
  have hemp_false : (conf.at l).publicSlots.isEmpty = false := by
    cases h : (conf.at l).publicSlots with
    | nil => exact absurd h hne_pre
    | cons _ _ => rfl
  simp only [nodePostN, publicPostN, publicPostNCore, hemp_false, Bool.false_eq_true, ↓reduceIte] at hne_post ⊢
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := LocalConfinement.inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := LocalConfinement.prefix_keep hpref
    have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
      hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀)
    refine ⟨hcl', fun x hx => ?_⟩
    by_cases hres : (inertTy G c.type || resPubExpr c.context.length (conf.at l).publicSlots node.expression) = true
    · simp only [hres, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · change ModuleOwnership.DirectOldPublic W₀ h₀ v
        simp only [Bool.or_eq_true] at hres
        rcases hres with hi | he_case
        · exact hres_inert hi
        · cases hex : node.expression with
          | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
            rw [hex] at hsteps; simp only [instantiate] at hsteps
            rw [PromiseCalls.steps_value (by rfl) hsteps]
            exact ⟨fun _ _ h => by simp [fieldsOf] at h, fun _ h => by simp [HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [spineEntries] at h⟩
          | var i =>
            rw [hex] at he_case hsteps
            simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
            have hv_eq : v = ρ i := by
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step (hval_lt i he_case.1))
            rw [hv_eq]; exact hpub i he_case.2
          | readAt fk e1 =>
            cases e1 with
            | var i =>
              rw [hex] at he_case hsteps
              simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              exact ModuleOwnership.steps_readAt_oldPublic (heapVals_of_indexed s) (hval_lt i he_case.1)
                hval hcl (hpub i he_case.2) hsteps
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | elemAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_elemAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | indexAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_indexAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
      · exact hsh_pub x hx
    · simp only [hres] at hx
      exact hsh_pub x hx
  · simp only [hinsp] at hne_post ⊢
    by_cases hcw : isConfArrElemWrite c.context.length (conf.at l) node.expression = true
    · simp only [hcw, ↓reduceIte]
      have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
      obtain ⟨hkeep, _, rfl⟩ := elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
      have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
        hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀) (fun hp => Nat.not_lt.mpr (hbd m hp).1 hm)
      refine ⟨hcl', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ModuleOwnership.DirectOldPublic.of_nul
      · exact hsh_pub x hx
    · simp only [hcw] at hne_post ⊢
      have hcallBranch :
          (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
             if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
               0 :: (conf.at l).publicSlots.map (· + 1)
             else (conf.at l).publicSlots.map (· + 1)
           else []) ≠ [] →
          ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧
            ∀ x ∈ (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
              if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
                0 :: (conf.at l).publicSlots.map (· + 1)
              else (conf.at l).publicSlots.map (· + 1)
            else []), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
        intro hne_c
        by_cases hkh : (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
            ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
              (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true
        · simp only [hkh, ↓reduceIte]
          have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h := by
            simp only [Bool.or_eq_true] at hkh
            rcases hkh with hcc | hms_any
            · exact holdPubCall hcc hcl
            · cases hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) with
              | none =>
                rw [hms] at hms_any
                cases hes : extraSpec with
                | none => rw [hes] at hms_any; cases hms_any
                | some sp =>
                  rw [hes] at hms_any; simp only [Option.orElse_none, Option.any_some] at hms_any
                  obtain ⟨wp, hmod, hsp⟩ := hextra sp hes
                  exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff hmod hm₀ hms_any hsp)
              | some sp =>
                rw [hms] at hms_any; simp only [Option.orElse_some, Option.any_some] at hms_any
                have hsp := hmodCall sp hms hms_any
                exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff
                  (fun m hm => by simp [CallEffects.WorldPreds.ofWorld, isConfined, hroles m hm]) hm₀ hms_any hsp)
          split
          · rename_i hi
            refine ⟨hcl', fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · rcases Bool.or_eq_true_iff.mp hi with hi | hra
              · exact hres_inert hi
              · exact hretAliasPub hra hpub
            · exact hsh_pub x hx
          · exact ⟨hcl', hsh_pub⟩
        · simp only [hkh] at hne_c; exact absurd rfl hne_c
      cases hex : node.expression with
      | writeAt f e1 e2 =>
        cases e1 with
        | var x =>
          cases e2 with
          | var y =>
            rw [hex] at hne_post hsteps
            dsimp only at hne_post ⊢
            by_cases hwc : (decide (x < c.context.length) && decide (y < c.context.length) &&
                (f != arraySpineKey && (conf.at l).owned.contains x || (conf.at l).freshFields.contains x ||
                  (conf.at l).publicSlots.contains y || inertTy G (c.context.getD y []))) = true
            · simp only [hwc, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
                List.contains_iff_mem] at hwc
              obtain ⟨⟨hxlt, hylt⟩, hcase⟩ := hwc
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hcl_vnul : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧ v = .nul := by
                rcases hcase with ((⟨hfne, hxown⟩ | hxfresh) | hypub) | hyinert
                · obtain ⟨_, _, hkeep, _⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval
                    hfne (hρ_ok x) hcl_priv (.inr fun loc hl => hof x hxown loc hl) hsteps
                  have hvnul : v = .nul := by
                    have hvx := hval_lt x hxlt
                    have hvy := hval_lt y hylt
                    generalize hh' : s'.h = h' at hsteps
                    generalize hrx : ρ x = rx at hsteps hvx
                    generalize hry : ρ y = ry at hsteps hvy
                    cases hsteps with
                    | refl => simp [isVal] at hval
                    | next hs hr =>
                      cases hs with
                      | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                      | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                      | writeField _ _ _ =>
                        cases hr with
                        | refl => rfl
                        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                  refine ⟨hcl.of_keep_below fun m hm => hkeep m fun xl hxl hmeq => ?_, hvnul⟩
                  subst hmeq
                  exact Nat.not_lt.mpr (hbd m (hof x hxown m hxl)).1 hm
                · have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hrx : ρ x = rx at hsteps hvx
                  generalize hry : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ hlk _ =>
                      cases hr with
                      | refl =>
                        have hge := hff x hxfresh f _ (by rw [hrx]; exact lookup_mem_pair hlk)
                        exact ⟨hcl.of_keep_below fun m hm => List.getElem?_set_ne (by omega), rfl⟩
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (hpub y hypub) hsteps
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (ModuleOwnership.DirectOldPublic.of_inert (hwrite_inert f x y hex hxlt hylt hyinert)) hsteps
              obtain ⟨hcl', rfl⟩ := hcl_vnul
              refine ⟨hcl', fun z hz => ?_⟩
              rcases List.mem_cons.mp hz with rfl | hz
              · exact ModuleOwnership.DirectOldPublic.of_nul
              · exact hsh_pub z hz
            · simp only [hwc] at hne_post; exact absurd rfl hne_post
          | _ => rw [hex] at hne_post; exact hcallBranch hne_post
        | _ => rw [hex] at hne_post; exact hcallBranch hne_post
      | _ => rw [hex] at hne_post; exact hcallBranch hne_post

/-- **Single-node soundness of `publicSlots` and `modOutsideNodes`** (normal exits
and `@state`-framed returns): preserves `OldPublicAt` on every normal exit and
discharges `FrameSpec.modSpec` at every `(l, sp) ∈ conf.modOutsideNodes`. -/
theorem checkNode_sound_oldPublic_extra {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (_hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ wp : CallEffects.WorldPreds, (∀ m, m < h₀.length → wp.modLoc m = isConfined W₀ m) ∧ sp.Holds wp ρ s.h s'.h) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  have hchk' := hchk
  simp only [checkNode, Bool.and_eq_true] at hchk'
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, _⟩, _⟩, _⟩, _⟩ := hchk'
  have hconf_orig := hconf
  have hold_orig := hold
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  refine ⟨?_, checkNode_sound_oldPublic_extra_gen hchk
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    (fun hi => inertTy_sound hi (he'.2 0 c.type rfl))
    (fun _ _ y _ _ hylt hyinert => by
      have hget : c.context[y]? = some (c.context.getD y []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hylt]; rfl
      exact inertTy_sound hyinert (he.2 y _ hget))
    hρ_ok hm₀ hroles hconf_orig hold_orig hval hsteps
    (fun hcc hcl => by
      unfold oldPublicCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (CallEffects.WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          refine hcl.of_keep_below fun m hm => ?_
          have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm hm₀
          obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
          obtain ⟨u', hu', hch⟩ := hpf.2 m u hu
          rcases hch with rfl | ⟨⟨r', ch'⟩, hmem', hrm', hch'⟩
          · rw [hu', hu]
          · have h1 := List.all_eq_true.mp hfc (r', ch') hmem'
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with rfl | hlr
            · simp only [Change.Holds] at hch'; rw [hu', hch', hu]
            · exact absurd hm (Nat.not_lt.mpr (localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm')))
    (fun sp hms _ => (modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn).2)
    hextra
    (fun hra hpub => by
      simp only [callRetAliasPub, Bool.and_eq_true] at hra
      cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
      | none => rw [hslot] at hra; cases hra.2
      | some a =>
        rw [hslot] at hra
        have hv_eq := callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn
        rw [hv_eq]
        exact hpub a (List.contains_iff_mem.mp hra.2))⟩
  intro sp hmem hne
  obtain ⟨hcl, hpub⟩ := hold_pub hne
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
  rcases hmodOk with hno | ⟨_, hall⟩
  · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
      List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
    rw [hany] at hno; cases hno
  · have hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
      have h1 := List.all_eq_true.mp hall (l, sp) hmem
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
      exact h1.resolve_left (fun h => h rfl)
    obtain ⟨hwf, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
    intro q hq T hT
    exact specKeepsFootprint_supported_gen hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
      (fun x r loc hpx hr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
      (fun x acc loc hpx _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
      (fun x r r' loc hpx hr hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))
      (fun x acc r' loc hpx hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))
      hq

theorem checkNode_sound_oldPublic {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv none false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h :=
  checkNode_sound_oldPublic_extra hchk hcodes hsums he he' hρ_ok hρ'_ok hkS hm₀ hroles hconf hold hmcl hval href hsteps hkn
    (fun _ h => by cases h)

/-- Handler target has empty `publicSlots` and `freshFields`, so `OldPublicAt` holds vacuously. -/
theorem checkNode_sound_oldPublic_handler {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    OldPublicAt conf t.label ρ W₀ h₀ h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact oldPublicAt_empty hchk.1.2.1.1.1.1.1.2 hchk.1.2.1.1.1.1.2

/-! ## Heap-independent direct-public slots and `@stable` paths -/

/-- Heap-independent direct-public invariant at `(l, ρ)` relative to `(W₀, h₀)`:
whenever `(conf.at l).directPublic` is non-empty, `OldPublicClosed W₀ h₀ h₀`
holds at entry and every slot in `(conf.at l).directPublic` holds a
`DirectOldPublic W₀ h₀` value. -/
def DirectPublicAt {k₀ : Nat} (conf : Table) (l : Nat) (ρ : Env) (W₀ : WorldT k₀) (h₀ : Heap) : Prop :=
  (conf.at l).directPublic ≠ [] →
    ModuleOwnership.OldPublicClosed W₀ h₀ h₀ ∧
    ∀ x ∈ (conf.at l).directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)

theorem directPublicAt_empty {k₀ : Nat} {conf : Table} {l : Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (he : (conf.at l).directPublic = []) : DirectPublicAt conf l ρ W₀ h₀ :=
  fun hne => absurd he hne

theorem directPublicAt_edge {k₀ : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W₀ : WorldT k₀} {h₀ : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : post.directPublic ≠ [] →
      ModuleOwnership.OldPublicClosed W₀ h₀ h₀ ∧
      ∀ x ∈ post.directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x)) :
    DirectPublicAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hD := he.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro hne
  cases hd : (conf.at t).directPublic with
  | nil => exact absurd hd hne
  | cons y ys =>
    have hy : y ∈ (conf.at t).directPublic := by rw [hd]; exact List.mem_cons_self
    have hy_in := (hD y hy).2
    have hne_post : post.directPublic ≠ [] := fun hp => by rw [hp] at hy_in; cases hy_in
    obtain ⟨hcl₀, hdir⟩ := hpost hne_post
    refine ⟨hcl₀, fun x hx => ?_⟩
    simp only [mapEnv, hpush]
    exact hdir _ (hD x (hd ▸ hx)).2

/-- A `@stable` field read along path `p` (`p.length < s.n`) at an entry-old
location `l < h₀.length` has identical contents in `s.h` and `h₀`. -/
private theorem stableField_eq_h0 {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s : TolerantFrames.IndexedHeap}
    {x l : Nat} {p : List String} {f : String} {fs : List (PropKey × Nat)} {cd : CallCode} {o : Nat}
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hst : HeapExpressionRules.stableAtOf G Γ x p f = true)
    (hp_lt : p.length < s.n)
    (hrp : HeapKnowledge.readPath s.h (ρ x) p = some (.objAt fs cd o))
    (hlk : fs.lookup (.str f) = some l)
    (hlt0 : l < h₀.length) :
    s.h[l]? = h₀[l]? := by
  simp only [HeapExpressionRules.stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨_, hst⟩ := hst
  cases hT : HeapExpressionRules.pathTys G Γ x p with
  | none => rw [hT] at hst; cases hst
  | some Us =>
    rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
    obtain ⟨B, hB, hvB⟩ := HeapExpressionRules.pathTys_sound he s.ok (Nat.le_of_lt hp_lt) hT hrp
    obtain hv' | hv' | ⟨flds, oid, hv', hS⟩ := HeapExpressionRules.stableFieldPresent_at (hst.2 B hB) hvB
    · cases hv'
    · cases hv'
    cases hv'
    obtain ⟨c, value, hlk_tr, hc_st⟩ := hS.present hlk
    have hle_tr : s.n - p.length ≤ s.n := Nat.sub_le _ _
    have hpos_tr : 0 < s.n - p.length := by omega
    obtain ⟨c_s, hlk_s, rfl⟩ := lookup_trunc_inv hle_tr s.W l c hlk_tr
    have hc_s_zero : ∀ w u, c_s 0 s.pos w u → u = value :=
      fun w u hu => hc_st 0 hpos_tr w u hu
    obtain ⟨u_s, hu_s, hm_s⟩ := s.ok.1.2 l c_s hlk_s
    have hu_s_eq : u_s = value := hc_s_zero _ u_s (hm_s 0 s.pos)
    have hlen₀ : h₀.length = (entries W₀).length := by simpa using hok₀.1.1
    have hlW₀ : l < (toList W₀).length := by simp [toList_length]; omega
    obtain ⟨c₀, hlk₀⟩ : ∃ c₀, lookup W₀ l = some c₀ :=
      ⟨(toList W₀)[l]'hlW₀, List.getElem?_eq_getElem hlW₀⟩
    have hlk_s' := WExt_lookup hwext (lookup_trunc hle W₀ l c₀ hlk₀)
    rw [hlk_s] at hlk_s'; cases hlk_s'
    obtain ⟨u₀, hu₀, hm₀⟩ := hok₀.1.2 l c₀ hlk₀
    have hu₀_eq : u₀ = value := hc_s_zero _ u₀ (hm₀ 0 (Nat.lt_of_lt_of_le s.pos hle))
    rw [hu_s, hu₀, hu_s_eq, hu₀_eq]

/-- Following a `@stable` path `p` (depth `≤ 2`, with `p.length ≤ s.n` when `p.length ≤ 1` or `2 ≤ s.n`)
from a `DirectOldPublic W₀ h₀` root yields a `DirectOldPublic W₀ h₀` value. -/
theorem stablePath_directOldPublic {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s : TolerantFrames.IndexedHeap}
    {x : Nat} {p : List String} {v : Val}
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hcl₀ : ModuleOwnership.OldPublicClosed W₀ h₀ h₀)
    (hdir : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x))
    (hp_len : p.length ≤ 2) (hsn : p.length ≤ 1 ∨ 2 ≤ s.n)
    (hst : pathAllStable (HeapExpressionRules.stableAtOf G Γ) x [] p = true)
    (hrp : HeapKnowledge.readPath s.h (ρ x) p = some v) :
    ModuleOwnership.DirectOldPublic W₀ h₀ v := by
  have step1 : ∀ {f : String} {u : Val},
      HeapExpressionRules.stableAtOf G Γ x [] f = true →
      HeapKnowledge.readPath s.h (ρ x) [f] = some u →
      ModuleOwnership.DirectOldPublic W₀ h₀ u := by
    intro f u hst1 hr1
    cases hrx : ρ x with
    | objAt fs cd oid =>
      rw [hrx] at hr1
      simp only [HeapKnowledge.readPath] at hr1
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr1
      | some loc =>
        simp only [hlk] at hr1
        have hop : ModuleOwnership.OldPublic W₀ h₀ loc := hdir.1 (.str f) loc (by rw [hrx]; exact lookup_mem_pair hlk)
        have heq := stableField_eq_h0 hok₀ hle hwext he hst1 s.pos
          (hrp := (by simp [HeapKnowledge.readPath, hrx] : HeapKnowledge.readPath s.h (ρ x) [] = some (.objAt fs cd oid)))
          hlk hop.1
        rw [heq] at hr1
        exact hcl₀ loc hop u (by cases hg0 : h₀[loc]? <;> simp [hg0] at hr1 ⊢; exact hr1)
    | _ => rw [hrx] at hr1; simp [HeapKnowledge.readPath] at hr1
  cases p with
  | nil =>
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp; exact hdir
  | cons f1 rest =>
    cases rest with
    | nil =>
      simp only [pathAllStable, Bool.and_true] at hst
      exact step1 hst hrp
    | cons f2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hp_len
      | nil =>
        have hsn2 : 2 ≤ s.n := hsn.resolve_left (by simp)
        simp only [pathAllStable, List.nil_append, Bool.and_true, Bool.and_eq_true] at hst
        obtain ⟨hst1, hst2⟩ := hst
        cases hrx : ρ x with
        | objAt fs1 cd1 oid1 =>
          rw [hrx] at hrp
          simp only [HeapKnowledge.readPath] at hrp
          cases hlk1 : fs1.lookup (.str f1) with
          | none => simp [hlk1] at hrp
          | some l1 =>
            simp only [hlk1] at hrp
            cases hg1 : s.h[l1]? with
            | none => rw [hg1] at hrp; cases hrp
            | some v1 =>
              rw [hg1] at hrp; dsimp only at hrp
              have hr1 : HeapKnowledge.readPath s.h (ρ x) [f1] = some v1 := by
                simp [HeapKnowledge.readPath, hrx, hlk1, hg1]
              have hd1 : ModuleOwnership.DirectOldPublic W₀ h₀ v1 := step1 hst1 hr1
              cases hv1 : v1 with
              | objAt fs2 cd2 oid2 =>
                rw [hv1] at hrp
                simp only [HeapKnowledge.readPath] at hrp
                cases hlk2 : fs2.lookup (.str f2) with
                | none => simp [hlk2] at hrp
                | some l2 =>
                  simp only [hlk2] at hrp
                  have hop2 : ModuleOwnership.OldPublic W₀ h₀ l2 :=
                    hd1.1 (.str f2) l2 (by rw [hv1]; exact lookup_mem_pair hlk2)
                  have heq2 := stableField_eq_h0 hok₀ hle hwext he hst2 (by show 1 < s.n; omega)
                    (hrp := (by rw [hr1, hv1] : HeapKnowledge.readPath s.h (ρ x) [f1] = some (.objAt fs2 cd2 oid2)))
                    hlk2 hop2.1
                  rw [heq2] at hrp
                  exact hcl₀ l2 hop2 v (by cases hg0 : h₀[l2]? <;> simp [hg0] at hrp ⊢; exact hrp)
              | _ => rw [hv1] at hrp; simp [HeapKnowledge.readPath] at hrp
        | _ => rw [hrx] at hrp; simp [HeapKnowledge.readPath] at hrp

/-- Every location selected by `directPublicRegion dpaths` (when every `(x, p) ∈ dpaths`
resolves to a `DirectOldPublic W₀ h₀` value in `s.h`) satisfies `OldPublic W₀ h₀`. -/
theorem oldPublic_of_directPublicRegion {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {dpaths : List (Nat × List String)} {r : Region} {l : Nat}
    (hd : ∀ x p, (x, p) ∈ dpaths → ∀ v, HeapKnowledge.readPath h (ρ x) p = some v →
      ModuleOwnership.DirectOldPublic W₀ h₀ v)
    (hdr : directPublicRegion dpaths r = true)
    (hm : r.mem ρ h l = true) :
    ModuleOwnership.OldPublic W₀ h₀ l := by
  cases r with
  | field x fk =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem, beq_iff_eq] at hm
    exact (hd x [] hdr (ρ x) rfl).1 fk l (lookup_mem_pair hm)
  | fields x =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hm
    obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
    exact (hd x [] hdr (ρ x) rfl).1 fk l' hmem
  | path x p fk =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm; simp only [beq_iff_eq] at hm
      exact (hd x p hdr v hrp).1 fk l (lookup_mem_pair hm)
  | pathFields x p =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm
      simp only [List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
      exact (hd x p hdr v hrp).1 fk l' hmem
  | spine x p =>
    simp only [directPublicRegion, List.contains_iff_mem] at hdr
    simp only [Region.mem] at hm
    cases hrp : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hrp] at hm; cases hm
    | some v =>
      rw [hrp] at hm; simp only [beq_iff_eq] at hm
      cases hv : v with
      | objAt fs cd oid =>
        rw [hv] at hm; simp only [HeapKnowledge.elementsOf] at hm
        cases hlk : fs.lookup arraySpineKey with
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact (hd x p hdr v hrp).1 arraySpineKey l' (by rw [hv]; exact lookup_mem_pair hlk)
        | none =>
          rw [hlk] at hm
          cases cd with
          | view sv fmt len =>
            simp only [Option.some.injEq] at hm; subst hm
            exact (hd x p hdr v hrp).2.1 sv (by rw [hv]; rfl)
          | _ => simp at hm
      | _ => rw [hv] at hm; simp [HeapKnowledge.elementsOf] at hm
  | _ => simp [directPublicRegion] at hdr

/-- **`modOutsideNodes` soundness with `directPathsAt`**, generalized over
optional `extraSpec`/`extraConf`. -/
theorem checkNode_sound_directPublic_mod {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l)).SupportedIn
        stepK ρ s.h s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, ⟨⟨hpathsOk, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  intro sp hmem hne
  cases k with
  | zero =>
    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
    rw [hheq]
    intro _ _ T _ _ _ loc u _ hu
    exact ⟨u, hu, Change.Holds.refl _ _ _⟩
  | succ k' =>
    have hsn2 : 2 ≤ s.n := by omega
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
    rcases hmodOk with hno | ⟨_, hall⟩
    · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hms : modCallSpecWith G images codes sums c node stepK deriv (conf.at l) = some sp := by
        have h1 := List.all_eq_true.mp hall (l, sp) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      obtain ⟨hwf, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
      have hdpaths_ok : ∀ x p, (x, p) ∈ conf.directPathsAt l → ∀ u,
          HeapKnowledge.readPath s.h (ρ x) p = some u → ModuleOwnership.DirectOldPublic W₀ h₀ u := by
        intro x p hxp u hrp
        have hne_dp : conf.directPathsAt l ≠ [] := fun h => by rw [h] at hxp; cases hxp
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hpathsOk
        rcases hpathsOk with hemp | ⟨_, hallp⟩
        · exact absurd hemp hne_dp
        · have h1 := hallp (x, p) hxp
          simp only [decide_eq_true_eq, List.contains_iff_mem] at h1
          obtain ⟨⟨⟨_, hxdir⟩, hplen⟩, hst⟩ := h1
          have hne_dir : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hxdir; cases hxdir
          obtain ⟨hcl₀, hdir⟩ := hdirAt hne_dir
          exact stablePath_directOldPublic hok₀ hle hwext he hcl₀ (hdir x hxdir) hplen (.inr hsn2) hst hrp
      intro q hq T hT
      exact specKeepsFootprint_supported_gen_direct hwf hT hsp hkS s.ok hρ_ok (CallEffects.WorldPreds.fieldOk_ofWorld s.W)
        (fun x r loc hpx hr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
        (fun x acc loc hpx _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          exact ModuleOwnership.oldPublic_not_isConfined hroles
            (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
        (fun x r r' loc hpx hr hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun x acc r' loc hpx hlr _ hm => by
          have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
          have hne_p : pre.publicSlots ≠ [] := fun h => by rw [h] at hx; cases hx
          obtain ⟨hcl, hpub⟩ := hold_pub hne_p
          have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        hq
        (fun r loc hdr _ hm =>
          ModuleOwnership.oldPublic_not_isConfined hroles (oldPublic_of_directPublicRegion hdpaths_ok hdr hm))
        (fun r r' loc hdr hlr _ hm => by
          have hlt0 := (oldPublic_of_directPublicRegion hdpaths_ok hdr hm).1
          cases hrm' : r'.mem ρ s.h loc with
          | false => rfl
          | true =>
            have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
            exact absurd hlt0 (Nat.not_lt.mpr hge))
        (fun _ _ _ h => by simp at h)
        (fun r _ h => by cases r with | spine _ p => cases p <;> simp [publicSpinesRegion] at h | path _ p _ => cases p <;> simp [publicSpinesRegion] at h | _ => simp [publicSpinesRegion] at h)

/-- **Normal-exit propagation of `DirectPublicAt`**, generalized over optional
`extraSpec`/`extraConf` and unmasked environments (`TolerantFramesPoly`). -/
theorem checkNode_sound_directPublic_exits_gen {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hretAliasPub : callRetAliasPub G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v)
    (hreadStable : ∀ f i, node.expression = .readAt (.str f) (.var i) →
      i < c.context.length → i ∈ (conf.at l).directPublic →
      HeapExpressionRules.stableAtOf G c.context i [] f = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ h₀ →
      (∀ y ∈ (conf.at l).directPublic, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ y)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      DirectPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  obtain ⟨hold_pub, _⟩ := hold
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  apply directPublicAt_edge hedge
  intro hne_post
  dsimp only [nodePostN, directPublicPostN] at hne_post ⊢
  cases hde : (conf.at l).directPublic.isEmpty with
  | true => simp [hde] at hne_post
  | false =>
    have hne_pre : (conf.at l).directPublic ≠ [] := fun h => by rw [h] at hde; simp at hde
    obtain ⟨hcl₀, hdir⟩ := hdirAt hne_pre
    refine ⟨hcl₀, fun z hz => ?_⟩
    have hsh_dir : ∀ y ∈ (conf.at l).directPublic.map (· + 1), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ y) := by
      intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      exact hdir y₀ hy₀
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    have hite : ∀ (b : Bool) (a : Nat) (xs : List Nat), z ∈ (if b = true then a :: xs else xs) → (b = true ∧ z = a) ∨ z ∈ xs :=
      fun b _ _ h => by cases b <;> simpa using h
    rcases hite _ _ _ hz with ⟨hadd0, rfl⟩ | hz
    · simp only [Bool.or_eq_true, List.contains_iff_mem] at hadd0
      rcases hadd0 with (hinert | hpub0) | hmatch
      · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hinert)
      · cases hpe : (conf.at l).publicSlots.isEmpty with
          | true => simp [publicPostN, publicPostNCore, hpe] at hpub0
          | false =>
            have hne_p : (conf.at l).publicSlots ≠ [] := fun h => by rw [h] at hpe; simp at hpe
            obtain ⟨hcl, hpub⟩ := hold_pub hne_p
            simp only [publicPostN, publicPostNCore, hpe, Bool.false_eq_true, ↓reduceIte] at hpub0
            by_cases hpi : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
            · simp only [hpi, ↓reduceIte] at hpub0
              split at hpub0
              · rename_i hor
                rcases Bool.or_eq_true_iff.mp hor with hi | hrp
                · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
                · cases hex : node.expression with
                  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
                    rw [hex] at hsteps; simp only [instantiate] at hsteps
                    rw [PromiseCalls.steps_value (by rfl) hsteps]
                    exact ⟨fun _ _ h => by simp [push, fieldsOf] at h, fun _ h => by simp [push, HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [push, spineEntries] at h⟩
                  | var i =>
                    rw [hex] at hrp hsteps
                    simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                    have hv_eq : v = ρ i := by
                      generalize hh' : s'.h = h' at hsteps
                      cases hsteps with
                      | refl => rfl
                      | next hs _ => exact absurd hs (value_no_step (hval_lt i hrp.1))
                    rw [hv_eq]; exact hpub i hrp.2
                  | readAt fk e1 =>
                    cases e1 with
                    | var i =>
                      rw [hex] at hrp hsteps
                      simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                      simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                      exact ModuleOwnership.steps_readAt_oldPublic (heapVals_of_indexed s) (hval_lt i hrp.1)
                        hval hcl (hpub i hrp.2) hsteps
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | elemAt e1 e2 =>
                    cases e1 with
                    | var i =>
                      cases e2 with
                      | var j =>
                        rw [hex] at hrp hsteps
                        simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        exact ModuleOwnership.steps_elemAt_oldPublic (heapVals_of_indexed s)
                          (hval_lt i hrp.1.1) (hval_lt j hrp.1.2) hval hcl (hpub i hrp.2) hsteps
                      | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | indexAt e1 e2 =>
                    cases e1 with
                    | var i =>
                      cases e2 with
                      | var j =>
                        rw [hex] at hrp hsteps
                        simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hrp
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        exact ModuleOwnership.steps_indexAt_oldPublic (heapVals_of_indexed s)
                          (hval_lt i hrp.1.1) (hval_lt j hrp.1.2) hval hcl (hpub i hrp.2) hsteps
                      | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                    | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
                  | _ => rw [hex] at hrp; simp [resPubExpr] at hrp
              · obtain ⟨y, _, hy⟩ := List.mem_map.mp hpub0; omega
            · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hpub0
              by_cases hcw : isConfArrElemWrite c.context.length (conf.at l) node.expression = true
              · simp only [hcw, ↓reduceIte] at hpub0
                have hvnul : v = .nul := by
                  obtain ⟨f, x, rhs, hex, hxlt⟩ :
                      ∃ f x rhs, node.expression = .writeAt f (.var x) rhs ∧ x < c.context.length := by
                    generalize node.expression = e at hcw
                    unfold isConfArrElemWrite at hcw
                    split at hcw
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcw
                      exact ⟨_, _, _, rfl, hcw.1.1.1.2⟩
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcw
                      exact ⟨_, _, _, rfl, hcw.1.1.2⟩
                    · cases hcw
                  rw [hex] at hsteps
                  have hst_w : Steps k s.h (.writeAt f (ρ x) (instantiate 0 ρ rhs)) s'.h v := by
                    simpa [instantiate] using hsteps
                  have hxval := hval_lt x hxlt
                  generalize hrx : ρ x = rx at hst_w hxval
                  have hres : ∀ {j h1 h2 t2}, Steps j h1 (.writeAt f rx t2) h2 v → isVal v = true → v = .nul := by
                    intro j; induction j with
                    | zero => intro _ _ _ h hv0; cases h; simp [isVal] at hv0
                    | succ j' ih =>
                      intro _ _ _ h hv0
                      cases h with
                      | next hs hr =>
                        cases hs with
                        | writeC1 hs' => exact absurd hs' (value_no_step hxval)
                        | writeC2 _ _ => exact ih hr hv0
                        | writeField _ _ _ =>
                          cases hr with
                          | refl => rfl
                          | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                  exact hres hst_w hval
                rw [hvnul]; exact ModuleOwnership.DirectOldPublic.of_nul
              · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hpub0
                have hcall_only : (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                    ((modCallSpecWith G images codes sums c node stepK deriv (conf.at l)).orElse fun _ => extraSpec).any
                      (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields))
                    then if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l))
                         then 0 :: (conf.at l).publicSlots.map (· + 1)
                         else (conf.at l).publicSlots.map (· + 1)
                    else []).contains 0 = true → ModuleOwnership.DirectOldPublic W₀ h₀ v := by
                  intro hc0
                  split at hc0
                  · split at hc0
                    · rename_i hi
                      rcases Bool.or_eq_true_iff.mp hi with hi | hra
                      · exact ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
                      · exact hretAliasPub hra hpub
                    · simp only [List.contains_iff_mem, List.mem_map] at hc0; obtain ⟨_, _, h0⟩ := hc0; omega
                  · simp at hc0
                cases hex : node.expression with
                | writeAt f e1 e2 =>
                  cases e1 with
                  | var x =>
                    cases e2 with
                    | var y =>
                      rw [hex] at hpub0 hsteps
                      dsimp only at hpub0
                      split at hpub0
                      · rename_i hwc
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwc
                        have hvx := hval_lt x hwc.1.1
                        have hvy := hval_lt y hwc.1.2
                        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                        have hvnul : v = .nul := by
                          generalize hh' : s'.h = h' at hsteps
                          generalize hrx : ρ x = rx at hsteps hvx
                          generalize hry : ρ y = ry at hsteps hvy
                          cases hsteps with
                          | refl => simp [isVal] at hval
                          | next hs hr =>
                            cases hs with
                            | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                            | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                            | writeField _ _ _ =>
                              cases hr with
                              | refl => rfl
                              | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                        rw [hvnul]; exact ModuleOwnership.DirectOldPublic.of_nul
                      · cases hpub0
                    | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
                  | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
                | _ => rw [hex] at hpub0; exact hcall_only (List.contains_iff_mem.mpr hpub0)
      · simp only [Bool.and_eq_true] at hmatch
        obtain ⟨⟨_, _⟩, hexp⟩ := hmatch
        cases hex : node.expression with
        | var i =>
          rw [hex] at hexp hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hexp
          simp only [instantiate] at hsteps
          have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hexp.1) hsteps
          subst hveq; exact hdir i hexp.2
        | readAt fk e =>
          cases fk with
          | str f =>
            cases e with
            | var i =>
              rw [hex] at hexp
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hexp
              exact hreadStable f i hex hexp.1.1 hexp.1.2 hexp.2 hcl₀ hdir
            | _ => rw [hex] at hexp; cases hexp
          | _ => rw [hex] at hexp; cases hexp
        | _ => rw [hex] at hexp; cases hexp
    · exact hsh_dir z hz

/-- Helper proving `hreadStable` for `checkNode_sound_directPublic_exits_gen`
when `ρ` is typed under `he : EnvOk G c.context ρ s.n s.W`. -/
theorem readStable_directOldPublic {k₀ : Nat} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {s s' : TolerantFrames.IndexedHeap}
    {k i : Nat} {f : String} {v : Val}
    (hok₀ : HeapOk k₀ W₀ h₀) (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G Γ ρ s.n s.W)
    (hilt : i < Γ.length) (hst : HeapExpressionRules.stableAtOf G Γ i [] f = true)
    (hcl₀ : ModuleOwnership.OldPublicClosed W₀ h₀ h₀)
    (hdiri : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ i))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ (.readAt (.str f) (.var i))) s'.h v) :
    ModuleOwnership.DirectOldPublic W₀ h₀ v := by
  have hvi : isVal (ρ i) = true := (meaning_value (he.2 i (Γ[i]'hilt) (List.getElem?_eq_getElem hilt))).1
  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
  have hres_read : ∀ {h2}, Steps k s.h (.readAt (.str f) (ρ i)) h2 v → ModuleOwnership.DirectOldPublic W₀ h₀ v := by
    intro h2 hst_r
    generalize hri : ρ i = ri at hst_r hvi
    cases hst_r with
    | refl => simp [isVal] at hval
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hvi)
      | readField hlk hget =>
        have hveq := PromiseCalls.steps_value (heapVals_of_indexed s _ _ hget) hr
        subst hveq
        have hrp : HeapKnowledge.readPath s.h (ρ i) [f] = some v := by
          simp [HeapKnowledge.readPath, hri, hlk, hget]
        exact stablePath_directOldPublic hok₀ hle hwext he hcl₀ hdiri (by simp) (.inl (by simp))
          (by simp [pathAllStable, hst]) hrp
      | readProto hmiss hproto _ =>
        simp only [HeapExpressionRules.stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
        cases hT : HeapExpressionRules.pathTys G Γ i [] with
        | none => rw [hT] at hst; cases hst.2
        | some Us =>
          rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
          obtain ⟨B, hB, hvB⟩ := HeapExpressionRules.pathTys_sound he s.ok (Nat.zero_le _) hT
            (show HeapKnowledge.readPath s.h (ρ i) [] = some (ρ i) by rfl)
          obtain hv' | hv' | ⟨_, _, hv', hS⟩ := HeapExpressionRules.stableFieldPresent_at (hst.2.2 B hB) hvB
          · rw [hri] at hv'; cases hv'
          · rw [hri] at hv'; cases hv'
          · rw [hri] at hv'; cases hv'
            simp only [StableAt, hmiss] at hS
            rw [hS] at hproto; cases hproto
      | readMissing _ _ =>
        have hveq : v = .undef := PromiseCalls.steps_value (by rfl : isVal .undef = true) hr
        subst hveq; exact ModuleOwnership.DirectOldPublic.of_undef
  exact hres_read hsteps

/-- **Single-node soundness of `directPublic` and `modOutsidePaths`** (normal exits
and `@state`-framed returns using `FrameSpec.modSpec ... (conf.directPathsAt l)`). -/
theorem checkNode_sound_directPublic {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv none false effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ h₀)
    (hle : s.n ≤ k₀) (hwext : WExt (trunc s.n hle W₀) s.W)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (_hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (_hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hdirAt : DirectPublicAt conf l ρ W₀ h₀)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l)).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      DirectPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ := by
  refine ⟨checkNode_sound_directPublic_mod hchk hcodes hsums hok₀ hle hwext he hρ_ok hkS hroles hconf hold hdirAt hmcl hval href hsteps hkn,
    checkNode_sound_directPublic_exits_gen hchk
      (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
      (fun hi => inertTy_sound hi (he'.2 0 c.type rfl)) hold hdirAt hval hsteps
      (fun hra hpub => by
        simp only [callRetAliasPub, Bool.and_eq_true] at hra
        cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
        | none => rw [hslot] at hra; cases hra.2
        | some a =>
          rw [hslot] at hra
          rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
          exact hpub a (List.contains_iff_mem.mp hra.2))
      (fun f i hex hilt hidir hst hcl₀ hdir =>
        readStable_directOldPublic hok₀ hle hwext he hilt hst hcl₀ (hdir i hidir) hval (hex ▸ hsteps))⟩

theorem checkNode_sound_directPublic_handler {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    DirectPublicAt conf t.label ρ W₀ h₀ := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact directPublicAt_empty hchk.1.2.1.1.1.2

/-! ## Callee-side `ClosedOut` / `NoPriv` preservation (`noPrivLeakParams`) -/

private theorem noAllocInspect_value {v : Tm} (hv : isVal v = true) : noAllocInspect v = true := by
  cases v <;> simp_all [noAllocInspect, isVal]

private theorem noAllocInspect_subst {t a : Tm} {j : Nat}
    (ht : noAllocInspect t = true) (ha : isVal a = true) :
    noAllocInspect (subst j a t) = true := by
  induction t using Tm.induct generalizing j
  case var i =>
    simp only [subst]
    split
    · exact noAllocInspect_value ha
    · split <;> simp [noAllocInspect]
  all_goals
    simp only [noAllocInspect, subst, Bool.and_eq_true] at ht ⊢
  all_goals first
    | (simp_all; done)
    | (simp [isVal] at ht ⊢; done)

private theorem noAllocInspect_instantiate_vals {w : Nat} {t : Tm} {ρ : Env} {d : Nat}
    (hp : noAllocInspect t = true) (hc : ProgramCertificates.checkScope (w + d) t = true)
    (hvals : ∀ i, i < w → isVal (ρ i) = true) : noAllocInspect (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · rfl
    · have hi : i - d < w := by simp [ProgramCertificates.checkScope] at hc; omega
      exact noAllocInspect_value (hvals (i - d) hi)
  all_goals
    simp only [noAllocInspect, instantiate, Bool.and_eq_true, ProgramCertificates.checkScope] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

private theorem closedOut_append_nul {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv) :
    ClosedOut (h ++ [.nul]) Priv := by
  intro m hm hnp v hv
  by_cases hlt : m < h.length
  · rw [List.getElem?_append_left hlt] at hv; exact hcl m hlt hnp v hv
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hv
    have hm0 : m - h.length = 0 := by simp at hm; omega
    rw [hm0] at hv
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv; exact NoPriv.of_inert inert_nul

private theorem noAllocInspect_step {h t h' t'} {Priv : Nat → Prop}
    (hs : Step h t h' t') (hp : noAllocInspect t = true) (hh : HeapVals h) (hcl : ClosedOut h Priv) :
    ClosedOut h' Priv ∧ noAllocInspect t' = true := by
  induction hs
  case letV hval => exact ⟨hcl, noAllocInspect_subst (by simp_all [noAllocInspect]) hval⟩
  case readField _ hl => exact ⟨hcl, noAllocInspect_value (hh _ _ hl)⟩
  case readProto _ _ hl => exact ⟨hcl, by simpa [noAllocInspect] using noAllocInspect_value (hh _ _ hl)⟩
  case indexField _ _ hl => exact ⟨hcl, noAllocInspect_value (hh _ _ hl)⟩
  case indexProto _ _ _ hl => exact ⟨hcl, by simp_all [noAllocInspect, noAllocInspect_value (hh _ _ hl)]⟩
  case elemRead _ hl => exact ⟨hcl, noAllocInspect_value (hh _ _ hl)⟩
  case elemStr => exact ⟨hcl, by unfold codeUnitAt; split <;> simp [noAllocInspect, isVal]⟩
  case testV => exact ⟨hcl, by split <;> simp [noAllocInspect, isVal]⟩
  case arithV hb =>
    refine ⟨hcl, ?_⟩
    rcases (binop_result hb).2.2 with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [noAllocInspect, isVal]
  case arithThrow => exact ⟨closedOut_append_nul hcl, by simp [noAllocInspect, thrownError, isVal]⟩
  case lenStrThrow => exact ⟨closedOut_append_nul hcl, by simp [noAllocInspect, thrownError, isVal]⟩
  all_goals first
    | (simp only [noAllocInspect, Bool.and_eq_true] at hp ⊢; done)
    | (simp only [noAllocInspect, isVal, Bool.false_eq_true] at hp; done)
    | exact ⟨hcl, by simp [noAllocInspect, isVal]⟩
    | (refine ⟨hcl, ?_⟩; simp_all [noAllocInspect, isVal]; done)
    | (rename_i ih; simp only [noAllocInspect, Bool.and_eq_true] at hp ⊢
       obtain ⟨hcl', hq⟩ := ih (by simp_all) hh hcl
       exact ⟨hcl', by simp_all⟩)

private theorem noAllocInspect_steps {Priv : Nat → Prop} : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → noAllocInspect t = true → HeapVals h → ClosedOut h Priv → ClosedOut h' Priv
  | 0, _, _, _, _, .refl, _, _, hcl => hcl
  | _ + 1, _, _, _, _, .next hs hr, hp, hh, hcl =>
    let ⟨hcl₁, hp₁⟩ := noAllocInspect_step hs hp hh hcl
    noAllocInspect_steps hr hp₁ (step_heapVals hs hh) hcl₁

/-- Callee-side non-leaking invariant at node `l` for an arbitrary caller-chosen
private location set `Priv ⊆ [0, h.length)`. Holds vacuously at `throwOnly`
nodes (which can never reach `.ret`). -/
def NoPrivLeakAt (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (h : Heap)
    (Priv : Nat → Prop) : Prop :=
  l ∉ conf.throwOnly →
    (∀ loc, Priv loc → loc < h.length) ∧
    ClosedOut h Priv ∧
    HoldersCoverB (width l) ρ (conf.at l).holders Priv

theorem noPrivLeakAt_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hlt : ∀ loc, Priv loc → loc < h.length)
    (hcl : ClosedOut h Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv) :
    NoPrivLeakAt conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) h Priv := by
  intro _
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hH⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hlt, hcl, fun y hy hnm => ?_⟩
  rcases hH y hy with hm | ⟨hlts, hnp⟩
  · exact absurd hm hnm
  · simp only [mapEnv, hpush]
    exact hhl _ hlts (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnp; cases hnp)

/-- **Callee-side `NoPrivLeakAt` single-node soundness**: when
`conf.noPrivLeakParams.isSome = true`, every checked node preserves `NoPrivLeakAt`
across normal exits and guarantees `ClosedOut s'.h Priv ∧ NoPriv Priv v` on `.ret`. -/
theorem checkNode_sound_noPrivLeak {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hnpl_on : conf.noPrivLeakParams.isSome = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (htb0 : TmRefsBelow 0 node.expression)
    (hnpl : NoPrivLeakAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ s.h Priv)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ t pushed, (t, pushed) ∈ normalExits node →
      NoPrivLeakAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
        t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.h Priv) ∧
    (node.continuation = .ret → ClosedOut s'.h Priv) := by
  let widthFn : Nat → Nat := fun (lbl : Nat) => ((claims[lbl]?).map fun (pc : PointClaim ι) => pc.context.length).getD 0
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, ⟨⟨hthrowOk, _⟩, hnplOk⟩⟩ := hchk
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true :=
    fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
  have hlen : s.h.length ≤ s'.h.length := by
    have key : ∀ {j h₁ h₂ t₁ t₂}, Steps j h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length := by
      intro j h₁ h₂ t₁ t₂ hst
      induction hst with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key hsteps
  by_cases htl : conf.throwOnly.contains l = true
  · simp only [htl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem] at hthrowOk
    obtain ⟨⟨_, hth_expr⟩, _⟩ := hthrowOk
    have hno_norm : ∀ t, node.expression = .throw t → False := by
      intro t hex
      rw [hex] at hsteps; simp only [instantiate] at hsteps
      have hbad : ∀ {j h₁ t₁ h₂}, Steps j h₁ (.throw t₁) h₂ v → False := by
        intro j; induction j with
        | zero => intro _ _ _ hst; cases hst; simp [isVal] at hval
        | succ j ih =>
          intro _ _ _ hst
          cases hst with
          | next hs hr => cases hs with | throwC _ => exact ih hr
      exact hbad hsteps
    rcases hth_expr with hte | ⟨hnotRet, hallTh⟩
    · cases hex : node.expression <;> rw [hex] at hte <;> simp at hte
      exact (hno_norm _ hex).elim
    · refine ⟨fun t pushed hmem hnot => absurd (hallTh (t, pushed) hmem) hnot, fun hret => ?_⟩
      rw [hret] at hnotRet; simp at hnotRet
  · have hl_not_th : l ∉ conf.throwOnly := fun hm => htl (List.contains_iff_mem.mpr hm)
    have htlF : conf.throwOnly.contains l = false := Bool.eq_false_iff.mpr htl
    obtain ⟨hlt, hcl, hhl⟩ := hnpl hl_not_th
    dsimp only at hhl; rw [hwl] at hhl
    have hlt' : ∀ loc, Priv loc → loc < s'.h.length := fun loc hp => Nat.lt_of_lt_of_le (hlt loc hp) hlen
    simp only [hnpl_on, Bool.not_true, Bool.false_or, htlF, Bool.and_eq_true,
      Bool.not_eq_true'] at hnplOk
    obtain ⟨hfpF, hstepOk, _⟩ := hnplOk
    let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect conf.flatPriv
    suffices hstep : ClosedOut s'.h Priv ∧ HoldersCoverB (c.context.length + 1) (push v ρ) postN.holders Priv by
      obtain ⟨hcl', hhl'⟩ := hstep
      exact ⟨fun t pushed hmem =>
        noPrivLeakAt_edge (width := widthFn) (List.all_eq_true.mp hnormOk (t, pushed) hmem) hlt' hcl' hhl',
        fun _ => hcl'⟩
    have hhl_of_unreach : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
        ClosedOut s'.h Priv ∧ HoldersCoverB (c.context.length + 1) (push v ρ) postN.holders Priv := by
      intro hun
      have hhlv : ∀ y, y < c.context.length → y ∉ pre.holders → isVal (ρ y) = true ∧ NoPriv Priv (ρ y) :=
        fun y hy hnm => ⟨hval_lt y hy, hhl y hy hnm⟩
      have hf := freeSlotsNotIn_sound hhlv node.expression 0 hun
      have hroots := instantiate_noPriv_empty (m := 0) (fun _ _ => Nat.zero_le _) htb0 hf
      obtain ⟨_, hcl', hr'⟩ := steps_confined_unreachable (heapVals_of_indexed s) hsteps hlt hcl hroots
      have hnov : NoPriv Priv v := noPriv_of_val hr'
      refine ⟨hcl', ?_⟩
      dsimp only [postN, nodePostN, nodePostNCore]
      simp only [hun, hfpF, Bool.not_false, Bool.true_and, ↓reduceIte]
      split
      · split
        · split
          · exact shift_holdersCoverB_add0 hhl
          · exact shift_holdersCoverB hnov hhl
        · split
          · split
            · exact shift_holdersCoverB_add0 hhl
            · exact shift_holdersCoverB hnov hhl
          · split
            · split
              · exact shift_holdersCoverB_add0 hhl
              · exact shift_holdersCoverB hnov hhl
            · split
              · exact shift_holdersCoverB hnov hhl
              · cases hex : node.expression with
                | var i =>
                  rw [hex] at hun
                  simp only [freeSlotsNotIn, Nat.not_lt_zero, decide_false, Bool.false_or,
                    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.sub_zero] at hun
                  simp only [hun.1, hun.2, Bool.false_eq_true, ↓reduceIte]
                  exact shift_holdersCoverB hnov hhl
                | _ => exact shift_holdersCoverB hnov hhl
      · split
        · exact shift_holdersCoverB_add0 hhl
        · exact shift_holdersCoverB hnov hhl
    by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
    · exact hhl_of_unreach hun
    · have hunF : freeSlotsNotIn c.context.length 0 pre.holders node.expression = false := Bool.eq_false_iff.mpr hun
      have hunF' : freeSlotsNotIn c.context.length 0 (conf.at l).holders node.expression = false := hunF
      simp only [hunF', Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hstepOk
      rcases hstepOk with (⟨hna, hsc⟩ | hwr) | hnplc
      · have hinsp : Purity.inspectTerm node.expression = true := noAllocInspect_inspectTerm hna
        have hna_inst : noAllocInspect (instantiate 0 ρ node.expression) = true :=
          noAllocInspect_instantiate_vals (d := 0) hna (by simpa using hsc) hval_lt
        have hcl' : ClosedOut s'.h Priv := noAllocInspect_steps hsteps hna_inst (heapVals_of_indexed s) hcl
        refine ⟨hcl', ?_⟩
        dsimp only [postN, nodePostN, nodePostNCore]
        have hnoFao : isFreshArrObjTerm c.context.length pre.ownedSpines node.expression = false := by
          cases hex : node.expression <;> rw [hex] at hna <;> simp [isFreshArrObjTerm, noAllocInspect, isVal] at hna ⊢
          case letE a b => cases a <;> simp [noAllocInspect, isVal] at hna ⊢
        have hnoFo : isFreshObjectTerm node.expression = false := by
          cases hex : node.expression <;> rw [hex] at hna <;> simp [isFreshObjectTerm, noAllocInspect, isVal] at hna ⊢
        have hnoAl : isArrLitTerm node.expression = false := by
          cases hex : node.expression <;> rw [hex] at hna <;> simp [isArrLitTerm, noAllocInspect, isVal] at hna ⊢
        simp only [hinsp, hsc, Bool.and_self, ↓reduceIte, hnoFao, hnoFo, hnoAl,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, hfpF, Bool.not_false, Bool.true_and, hunF]
        by_cases hnu : (isNullishTerm node.expression && conf.allocPriv.contains l) = true
        · simp only [hnu, ↓reduceIte]
          have hv_nu : v = .nul ∨ v = .undef := by
            simp only [Bool.and_eq_true] at hnu
            cases hex : node.expression <;> rw [hex] at hnu hsteps <;> simp [isNullishTerm] at hnu
            · exact .inl (PromiseCalls.steps_value rfl hsteps)
            · exact .inr (PromiseCalls.steps_value rfl hsteps)
          have hni : Inert allC v := by rcases hv_nu with rfl | rfl <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
          exact shift_holdersCoverB (NoPriv.of_inert hni) hhl
        · simp only [hnu, Bool.false_eq_true, ↓reduceIte]
          cases hex : node.expression with
          | var i =>
            rw [hex] at hsc hsteps
            have hilt : i < c.context.length := by simpa [ProgramCertificates.checkScope] using hsc
            simp only [hilt, ↓reduceIte]
            by_cases hi : pre.holders.contains i = true
            · simp only [hi, ↓reduceIte]; exact shift_holdersCoverB_add0 hhl
            · simp only [hi, Bool.false_eq_true, ↓reduceIte]
              have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hilt) (by simpa [instantiate] using hsteps)
              subst hveq
              exact shift_holdersCoverB (hhl i hilt (fun hm => hi (List.contains_iff_mem.mpr hm))) hhl
          | _ =>
            by_cases hin : inertTy G c.type = true
            · simp only [hin, ↓reduceIte]
              exact shift_holdersCoverB (NoPriv.of_inert (inertTy_sound hin (he'.2 0 c.type rfl))) hhl
            · simp only [hin, Bool.false_eq_true, ↓reduceIte]
              exact shift_holdersCoverB_add0 hhl
      · cases hex : node.expression <;> rw [hex] at hwr <;> try cases hwr
        rename_i f a b
        cases a <;> try cases hwr
        rename_i x
        cases b <;> try cases hwr
        rename_i y
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hwr
        obtain ⟨⟨⟨hfne, hxlt⟩, hylt⟩, hynh⟩ := hwr
        rw [hex] at hsteps; simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
        have hnoy : NoPriv Priv (ρ y) := hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hynh; cases hynh)
        obtain ⟨_, hcl', -, -⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval hfne (hρ_ok x) hcl (.inl hnoy) hsteps
        have hvnul : v = .nul := by
          have hvx := hval_lt x hxlt; have hvy := hval_lt y hylt
          generalize hh' : s'.h = h' at hsteps
          generalize hx' : ρ x = rx at hsteps hvx
          generalize hy' : ρ y = ry at hsteps hvy
          cases hsteps with
          | refl => simp [isVal] at hval
          | next hs hr =>
            cases hs with
            | writeC1 hs' => exact absurd hs' (value_no_step hvx)
            | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
            | writeField _ _ _ =>
              cases hr with
              | refl => rfl
              | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
        subst hvnul
        refine ⟨hcl', ?_⟩
        dsimp only [postN, nodePostN, nodePostNCore]
        have hinspF : Purity.inspectTerm (.writeAt f (.var x) (.var y)) = false := rfl
        have hcwF : isConfArrElemWrite c.context.length pre (.writeAt f (.var x) (.var y)) = false := rfl
        have hfbne : (f != arraySpineKey) = true := bne_iff_ne.mpr hfne
        have hynh' : pre.holders.contains y = false := hynh
        simp only [hex, hinspF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show freeSlotsNotIn c.context.length 0 pre.holders (.writeAt f (.var x) (.var y)) = false from by
            rw [← hex]; cases hf0 : freeSlotsNotIn c.context.length 0 pre.holders node.expression <;> simp_all,
          hcwF, Bool.and_false, hfbne, hxlt, hylt, decide_true, hynh', Bool.not_false, Bool.true_or, Bool.and_self]
        exact shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl
      · have hcl' := noPrivLeakCall_sound hnplc hcodes hsums he hkS hlt hcl hhl hval href hsteps hkn
        refine ⟨hcl', ?_⟩
        have hinv : ∃ fn r args, node.expression = .invoke (.var fn) r args := by
          unfold noPrivLeakCall at hnplc
          cases hex : node.expression <;> rw [hex] at hnplc <;> try cases hnplc
          rename_i fn r args
          cases fn <;> try cases hnplc
          exact ⟨_, r, args, rfl⟩
        obtain ⟨fn, r, args, hex⟩ := hinv
        dsimp only [postN, nodePostN, nodePostNCore]
        have hinspF : Purity.inspectTerm (.invoke (.var fn) r args) = false := rfl
        have hcwF : isConfArrElemWrite c.context.length pre (.invoke (.var fn) r args) = false := rfl
        simp only [hex, hinspF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show freeSlotsNotIn c.context.length 0 pre.holders (.invoke (.var fn) r args) = false from by
            rw [← hex]; cases hf0 : freeSlotsNotIn c.context.length 0 pre.holders node.expression <;> simp_all,
          hcwF, Bool.and_false, hfpF, Bool.not_false,
          show noPrivLeakCall G images codes sums c node stepK deriv pre = true from hnplc, Bool.and_self]
        split
        · by_cases hin : inertTy G c.type = true
          · simp only [hin, ↓reduceIte]
            exact shift_holdersCoverB (NoPriv.of_inert (inertTy_sound hin (he'.2 0 c.type rfl))) hhl
          · simp only [hin, Bool.false_eq_true, ↓reduceIte]
            exact shift_holdersCoverB_add0 hhl
        · by_cases hin : inertTy G c.type = true
          · simp only [hin, ↓reduceIte]
            exact shift_holdersCoverB (NoPriv.of_inert (inertTy_sound hin (he'.2 0 c.type rfl))) hhl
          · simp only [hin, Bool.false_eq_true, ↓reduceIte]
            exact shift_holdersCoverB_add0 hhl

theorem checkNode_sound_noPrivLeak_handler {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {h' : Heap} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hnpl_on : conf.noPrivLeakParams.isSome = true)
    (hh : node.handler = some t) :
    NoPrivLeakAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ h' Priv := by
  simp only [checkNode, hh, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, ⟨⟨hthrowOk, _⟩, hnplOk⟩⟩ := hchk
  intro hnot
  by_cases htl : conf.throwOnly.contains l = true
  · simp only [htl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at hthrowOk
    exact absurd hthrowOk.2 hnot
  · have htlF : conf.throwOnly.contains l = false := Bool.eq_false_iff.mpr htl
    simp only [hnpl_on, Bool.not_true, Bool.false_or, htlF, Bool.and_eq_true,
      List.contains_iff_mem] at hnplOk
    exact absurd hnplOk.2.2 hnot


end Check

end Verification.LocalConfinement
