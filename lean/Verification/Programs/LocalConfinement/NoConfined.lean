module

public import Verification.Programs.LocalConfinement.Soundness

@[expose] public section

namespace Verification.LocalConfinement

open Verification Footprints HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates CertificateProducer
open Verification.TolerantFrames.Reach
open Verification.Confinement

section Check
variable {ι : Type} [DecidableEq ι]

/-! ## Closed-public (`noConfined`) heap closure and caller-side `@state` framing -/

/-- Heap-independent module-confined slot invariant at `(l, ρ, W)`: every slot
in `(conf.at l).modConfined` has every own field location module-confined in `W`. -/
def ModConfinedAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).modConfined, ∀ k loc, (k, loc) ∈ fieldsOf (ρ x) → isConfined W loc = true

theorem modConfinedAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).modConfined = []) : ModConfinedAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem modConfinedAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hmc : ModConfinedAt conf l ρ s.W) :
    ModConfinedAt conf l ρ s'.W := by
  intro x hx k loc hkl
  have h1 := hmc x hx k loc hkl
  simp only [isConfined] at h1 ⊢
  cases hr : roleAt s.W loc with
  | none => rw [hr] at h1; cases h1
  | some r =>
    rw [hr] at h1
    have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hr]
    rw [WExt_roleAt ha.2 htr]; exact h1

theorem modConfinedAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modConfined, ∀ k loc, (k, loc) ∈ fieldsOf (push v ρ x) → isConfined W loc = true) :
    ModConfinedAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k loc hkl
  simp only [mapEnv, hpush] at hkl
  exact hpost _ (hM x hx).2 k loc hkl

/-- Heap-independent module-confined `let` cell invariant at `(l, ρ, W)`: every
slot in `(conf.at l).modCells` owns `PropKey.str "value"` whose stored value
is always a `PublicValue` in every future extending world and typed heap. -/
def ModCellsAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).modCells,
    ∀ {k' : Nat} (hk' : k' ≤ n) (W' : WorldT k') (h' : Heap),
      WExt (trunc k' hk' W) W' → HeapOk k' W' h' →
      ∃ loc, (fieldsOf (ρ x)).lookup (PropKey.str "value") = some loc ∧
        ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u

theorem modCellsAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).modCells = []) : ModCellsAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem modCellsAt_transfer {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hmc : ModCellsAt conf l ρ s.W) :
    ModCellsAt conf l ρ s'.W := by
  intro x hx k' hk' W' h' hw' hok'
  exact hmc x hx (Nat.le_trans hk' ha.1) W' h'
    (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hk' ha.2) hw') hok'

theorem modCellsAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.modCells,
      ∀ {k' : Nat} (hk' : k' ≤ n) (W' : WorldT k') (h' : Heap),
        WExt (trunc k' hk' W) W' → HeapOk k' W' h' →
        ∃ loc, (fieldsOf (push v ρ x)).lookup (PropKey.str "value") = some loc ∧
          ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u) :
    ModCellsAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hM := he.1.2.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx k' hk' W' h' hw' hok'
  simp only [mapEnv, hpush]
  exact hpost _ (hM x hx).2 hk' W' h' hw' hok'

/-- Closed-public invariant at `(l, ρ, W, h)` extending an entry closed public set
`Cl₀`: whenever `conf.preservesPublicParams` is set or `(conf.at l).noConfined`
is non-empty, there exists a closed set of public locations `Cl ⊇ Cl₀`
(`ClosedPublic W h Cl`) containing all direct references of every slot in
`(conf.at l).noConfined`. -/
def NoConfinedAt {n : Nat} (Cl₀ : Nat → Prop) (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  l ∉ conf.throwOnly →
  (conf.preservesPublicParams.isSome = true ∨ (conf.at l).noConfined ≠ []) →
    ∃ Cl : Nat → Prop, (∀ m, Cl₀ m → Cl m) ∧ ModuleOwnership.ClosedPublic W h Cl ∧
      ∀ x ∈ (conf.at l).noConfined, ModuleOwnership.DirectIn Cl (ρ x)

theorem noConfinedAt_empty {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (hnp : conf.preservesPublicParams = none) (he : (conf.at l).noConfined = []) :
    NoConfinedAt Cl₀ conf l ρ W h := by
  intro _ hne
  rcases hne with h1 | h2
  · rw [hnp] at h1; cases h1
  · exact absurd he h2

theorem noConfinedAt_throwOnly {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (ht : l ∈ conf.throwOnly) :
    NoConfinedAt Cl₀ conf l ρ W h :=
  fun hnot => absurd ht hnot

theorem noConfinedAt_transfer {Cl₀ : Nat → Prop} {conf : Table} {l : Nat} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hnc : NoConfinedAt Cl₀ conf l ρ s.W s.h) :
    NoConfinedAt Cl₀ conf l ρ s'.W s'.h := by
  intro hnt hne
  obtain ⟨Cl, hsub, hcl, hall⟩ := hnc hnt hne
  refine ⟨Cl, hsub, ?_, hall⟩
  rw [hh]
  refine ⟨fun loc hloc => ?_, hcl.2.1, hcl.2.2⟩
  obtain ⟨r, hr, ho⟩ := hcl.1 loc hloc
  have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hr]
  exact ⟨r, WExt_roleAt ha.2 htr, ho⟩

theorem noConfinedAt_edge {n : Nat} {Cl₀ : Nat → Prop} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : (conf.preservesPublicParams.isSome = true ∨ post.noConfined ≠ []) →
      ∃ Cl : Nat → Prop, (∀ m, Cl₀ m → Cl m) ∧ ModuleOwnership.ClosedPublic W h Cl ∧
        ∀ x ∈ post.noConfined, ModuleOwnership.DirectIn Cl (push v ρ x)) :
    NoConfinedAt Cl₀ conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hN := he.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro _ hne
  have hne_post : conf.preservesPublicParams.isSome = true ∨ post.noConfined ≠ [] := by
    rcases hne with h1 | h2
    · exact .inl h1
    · cases hd : (conf.at t).noConfined with
      | nil => exact absurd hd h2
      | cons y ys =>
        have hy : y ∈ (conf.at t).noConfined := by rw [hd]; exact List.mem_cons_self
        have hy_in := (hN y hy).2
        exact .inr fun hp => by rw [hp] at hy_in; cases hy_in
  obtain ⟨Cl, hsub, hcl, hall⟩ := hpost hne_post
  refine ⟨Cl, hsub, hcl, fun x hx => ?_⟩
  simp only [mapEnv, hpush]
  exact hall _ (hN x hx).2

/-- An array value whose own spine location (if any) and every element cell listed
by that spine carry `owner = none` (`isConfined W loc = false`). -/
def PublicCellsVal {n : Nat} (W : WorldT n) (h : Heap) (v : Val) : Prop :=
  ∀ s, (fieldsOf v).lookup arraySpineKey = some s →
    isConfined W s = false ∧
    ∀ ls l, h[s]?.bind spineEntries = some ls → some l ∈ ls → isConfined W l = false

/-- Per-node invariant for `publicCells`. -/
def PublicCellsAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) (h : Heap) : Prop :=
  ∀ x ∈ (conf.at l).publicCells, PublicCellsVal W h (ρ x)

theorem publicCellsAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n} {h : Heap}
    (he : (conf.at l).publicCells = []) : PublicCellsAt conf l ρ W h := by
  intro x hx; rw [he] at hx; cases hx

theorem publicCellsVal_of_inert {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hi : Inert allC v) : PublicCellsVal W h v := by
  intro s hs
  have h0 := hi.1 (.key arraySpineKey)
  simp only [TolerantFrames.Reach.next] at h0
  rw [h0] at hs; cases hs

theorem publicCellsVal_of_publicValue {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hp : ModuleOwnership.PublicValue W h v) : PublicCellsVal W h v := by
  obtain ⟨Cl, ⟨hnc, _, hcl⟩, hdir⟩ := hp
  intro sp hlk
  have hsp_in : Cl sp := hdir.1 arraySpineKey sp (lookup_mem_pair hlk)
  obtain ⟨r, hr, ho⟩ := hnc sp hsp_in
  refine ⟨by simp [isConfined, hr, ho], fun ls loc hget hmem => ?_⟩
  obtain ⟨u, hu, hse⟩ := Option.bind_eq_some_iff.mp hget
  have hloc_in : Cl loc := (hcl sp hsp_in u hu).2.2 ls loc hse hmem
  obtain ⟨rl, hrl, hol⟩ := hnc loc hloc_in
  simp [isConfined, hrl, hol]

theorem publicCellsAt_transfer {conf : Table} {l : Nat} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hp : PublicCellsAt conf l ρ s.W s.h) : PublicCellsAt conf l ρ s'.W s'.h := by
  intro x hx sp hsp
  obtain ⟨hsp_nc, hcells⟩ := hp x hx sp hsp
  have hlt_w : ∀ m, isConfined s.W m = false → m < s.h.length → isConfined s'.W m = false := by
    intro m hm hmlt
    have hlenW : (entries s.W).length = s.h.length := by
      have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    have htr : isConfined (trunc s'.n ha.1 s.W) m = false := by simpa [isConfined_trunc] using hm
    rw [WExt_isConfined ha.2 (by simp [hlenW, hmlt]), htr]
  refine ⟨?_, fun ls loc hget hmem => ?_⟩
  · by_cases hlt : sp < s.h.length
    · exact hlt_w sp hsp_nc hlt
    · have hlenW : (entries s'.W).length = s'.h.length := by
        have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rw [hh] at hlenW
      have hnone : roleAt s'.W sp = none := List.getElem?_eq_none (by rw [roles_length, hlenW]; omega)
      simp [isConfined, hnone]
  · rw [hh] at hget
    have hloc_nc := hcells ls loc hget hmem
    have hloc_lt : loc < s.h.length := (s.ok.entries_cells hget hmem).2
    exact hlt_w loc hloc_nc hloc_lt

theorem publicCellsAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n} {h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.publicCells, PublicCellsVal W h (push v ρ x)) :
    PublicCellsAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hPC := he.2.1
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx
  simp only [mapEnv, hpush]
  exact hpost _ (hPC x hx).2

/-- Monotone world property for `publicSpines`: if `v` has an own array spine
at `s`, then `isConfined W s = false`. -/
def PublicSpinesVal {n : Nat} (W : WorldT n) (v : Val) : Prop :=
  ∀ s, (fieldsOf v).lookup arraySpineKey = some s → isConfined W s = false

/-- Per-node invariant for `publicSpines`. -/
def PublicSpinesAt {n : Nat} (conf : Table) (l : Nat) (ρ : Env) (W : WorldT n) : Prop :=
  ∀ x ∈ (conf.at l).publicSpines, PublicSpinesVal W (ρ x)

theorem publicSpinesAt_empty {n : Nat} {conf : Table} {l : Nat} {ρ : Env} {W : WorldT n}
    (he : (conf.at l).publicSpines = []) : PublicSpinesAt conf l ρ W := by
  intro x hx; rw [he] at hx; cases hx

theorem publicSpinesVal_of_publicCells {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    (hp : PublicCellsVal W h v) : PublicSpinesVal W v :=
  fun sp hlk => (hp sp hlk).1

theorem publicSpinesAt_transfer {conf : Table} {l : Nat} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap}
    (ha : TolerantFrames.Admissible s s') (hh : s'.h = s.h)
    (hp : PublicSpinesAt conf l ρ s.W) : PublicSpinesAt conf l ρ s'.W := by
  intro x hx sp hsp
  have hsp_nc := hp x hx sp hsp
  by_cases hlt : sp < s.h.length
  · have hlenW : (entries s.W).length = s.h.length := by
      have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    have htr : isConfined (trunc s'.n ha.1 s.W) sp = false := by simpa [isConfined_trunc] using hsp_nc
    rw [WExt_isConfined ha.2 (by simp [hlenW, hlt]), htr]
  · have hlenW : (entries s'.W).length = s'.h.length := by
      have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    rw [hh] at hlenW
    have hnone : roleAt s'.W sp = none := List.getElem?_eq_none (by rw [roles_length, hlenW]; omega)
    simp [isConfined, hnone]

theorem publicSpinesAt_edge {n : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W : WorldT n}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : ∀ x ∈ post.publicSpines, PublicSpinesVal W (push v ρ x)) :
    PublicSpinesAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hPS := he.2.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro x hx
  simp only [mapEnv, hpush]
  exact hpost _ (hPS x hx).2

/-- **`modOutsideNodes` soundness with `directPathsAt`, `noConfined`, `publicCells`, and `publicSpines`**,
for non-polymorphic confined runs (`Table.framedFull`). -/
theorem checkNode_sound_mod_nc {k₀ : Nat} {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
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
    (hncAt : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
      NoConfinedAt Cl₀ conf l ρ s.W s.h)
    (hpcells : PublicCellsAt conf l ρ s.W s.h)
    (hpspines : PublicSpinesAt conf l ρ s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∀ sp, (l, sp) ∈ conf.modOutsideNodes →
      let ncList := if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l).noConfined else []
      ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ [] ∨ ncList ≠ [] ∨ (conf.at l).publicCells ≠ [] ∨ (conf.at l).publicSpines ≠ []) →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr
        (conf.at l).freshFields (conf.directPathsAt l) ncList (conf.at l).publicCells (conf.at l).publicSpines).SupportedIn
        stepK ρ s.h s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hmodOk⟩, ⟨⟨hpathsOk, _⟩, ⟨hpcNv, hpsNv⟩⟩⟩, _⟩, _⟩, ⟨hthrowOk, _⟩⟩ := hchk
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  intro sp hmem
  dsimp only
  intro hne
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
        (fun x r loc hnx hr _ hm => by
          have hxm : x ∈ (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then pre.noConfined else []) := List.contains_iff_mem.mp hnx
          cases hmh : conf.modHolders.isSome with
          | false => simp [hmh] at hxm
          | true =>
            cases hme : conf.modConfinedEntry.isEmpty with
            | false => simp [hmh, hme] at hxm
            | true =>
              simp only [hmh, hme, Bool.and_self, ↓reduceIte] at hxm
              have hne_nc : pre.noConfined ≠ [] := fun h => by rw [h] at hxm; cases hxm
              have hnt : l ∉ conf.throwOnly := fun htl => by
                simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.isEmpty_iff] at hthrowOk
                rcases hthrowOk with h1 | h2
                · rw [List.contains_iff_mem.mpr htl] at h1; cases h1
                · exact hne_nc h2.1.1
              obtain ⟨Cl, _, hcl, hnc⟩ := hncAt hmh hme hnt (.inr hne_nc)
              have hr' : ModuleOwnership.rootOf r = some x := by
                cases r <;> first | exact hr | simp [regionRootOf, ModuleOwnership.rootOf] at hr
              exact ModuleOwnership.closedPublic_region_disjoint hcl (hnc x hxm) r hr' hm)
        (fun r loc hpc _ hm => by
          have hcase :
              (∃ x, (x ∈ pre.publicCells ∨ x ∈ pre.publicSpines) ∧ (fieldsOf (ρ x)).lookup arraySpineKey = some loc) ∨
              (∃ x, (x ∈ pre.publicCells ∨ x ∈ pre.publicSpines) ∧ HeapKnowledge.elementsOf (ρ x) = some loc) ∨
              (∃ x ∈ pre.publicCells, some loc ∈ spineCells s.h (ρ x)) := by
            simp only [Bool.or_eq_true] at hpc
            rcases hpc with hpc | hps
            · cases r with
              | field x k =>
                simp only [publicCellsRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpc
                obtain ⟨rfl, hx⟩ := hpc
                simp only [Region.mem, beq_iff_eq] at hm
                exact .inl ⟨x, .inl hx, hm⟩
              | path x p k =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpc
                  obtain ⟨rfl, hx⟩ := hpc
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inl ⟨x, .inl hx, hm⟩
                | cons _ _ => simp [publicCellsRegion] at hpc
              | spine x p =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inr (.inl ⟨x, .inl hpc, hm⟩)
                | cons _ _ => simp [publicCellsRegion] at hpc
              | cells x =>
                simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                simp only [Region.mem, List.contains_iff_mem] at hm
                exact .inr (.inr ⟨x, hpc, hm⟩)
              | pathCells x p =>
                cases p with
                | nil =>
                  simp only [publicCellsRegion, List.contains_iff_mem] at hpc
                  simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
                  exact .inr (.inr ⟨x, hpc, hm⟩)
                | cons _ _ => simp [publicCellsRegion] at hpc
              | _ => simp [publicCellsRegion] at hpc
            · cases r with
              | field x k =>
                simp only [publicSpinesRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hps
                obtain ⟨rfl, hx⟩ := hps
                simp only [Region.mem, beq_iff_eq] at hm
                exact .inl ⟨x, .inr hx, hm⟩
              | path x p k =>
                cases p with
                | nil =>
                  simp only [publicSpinesRegion, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hps
                  obtain ⟨rfl, hx⟩ := hps
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inl ⟨x, .inr hx, hm⟩
                | cons _ _ => simp [publicSpinesRegion] at hps
              | spine x p =>
                cases p with
                | nil =>
                  simp only [publicSpinesRegion, List.contains_iff_mem] at hps
                  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  exact .inr (.inl ⟨x, .inr hps, hm⟩)
                | cons _ _ => simp [publicSpinesRegion] at hps
              | _ => simp [publicSpinesRegion] at hps
          rcases hcase with ⟨x, hx, hlk⟩ | ⟨x, hx, hel⟩ | ⟨x, hx, hsc⟩
          · rcases hx with hx | hx
            · exact (hpcells x hx loc hlk).1
            · exact hpspines x hx loc hlk
          · have hnv : x < c.context.length ∧ nonViewTy G (c.context.getD x []) = true := by
              rcases hx with hx | hx
              · simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hpcNv x hx
              · simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hpsNv x hx
            obtain ⟨A, hA⟩ : ∃ A, c.context[x]? = some A := ⟨c.context[x], List.getElem?_eq_getElem hnv.1⟩
            have hA' : c.context.getD x [] = A := by simp [List.getD_eq_getElem?_getD, hA]
            have hds := nonViewTy_sound (hA' ▸ hnv.2) (he.2 x A hA)
            cases hvx : ρ x with
            | objAt fs cd oid =>
              rw [hvx] at hel hds
              cases hlk : fs.lookup arraySpineKey with
              | some sp =>
                simp only [HeapKnowledge.elementsOf, hlk, Option.some.injEq] at hel
                subst hel
                rcases hx with hx | hx
                · exact (hpcells x hx sp (by simpa [hvx, fieldsOf] using hlk)).1
                · exact hpspines x hx sp (by simpa [hvx, fieldsOf] using hlk)
              | none =>
                cases cd with
                | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds
                | _ => simp [HeapKnowledge.elementsOf, hlk] at hel
            | _ => rw [hvx] at hel; simp [HeapKnowledge.elementsOf] at hel
          · have hnv := List.all_eq_true.mp hpcNv x hx
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hnv
            obtain ⟨A, hA⟩ : ∃ A, c.context[x]? = some A := ⟨c.context[x], List.getElem?_eq_getElem hnv.1⟩
            have hA' : c.context.getD x [] = A := by simp [List.getD_eq_getElem?_getD, hA]
            have hds := nonViewTy_sound (hA' ▸ hnv.2) (he.2 x A hA)
            simp only [spineCells, hds, entriesAt, List.append_nil] at hsc
            cases hlk : (fieldsOf (ρ x)).lookup arraySpineKey with
            | none => rw [hlk] at hsc; simp at hsc
            | some sp =>
              rw [hlk] at hsc
              dsimp only at hsc
              cases hget : s.h[sp]?.bind spineEntries with
              | none => rw [hget] at hsc; cases hsc
              | some ls =>
                rw [hget] at hsc
                exact (hpcells x hx sp hlk).2 ls loc hget hsc)

theorem plainValInNc_isPlainValTerm {width d : Nat} {inNc : Nat → Bool} {t : Tm}
    (h : plainValInNc width inNc d t = true) : ProgramTyping.isPlainValTerm t = true := by
  cases t <;> simp [plainValInNc, ProgramTyping.isPlainValTerm] at h ⊢

theorem plainAllocFlatInNc_isPlainAllocTerm {width : Nat} {inNc : Nat → Bool} :
    ∀ {d : Nat} {t : Tm}, plainAllocFlatInNc width inNc d t = true → ProgramTyping.isPlainAllocTerm t = true := by
  intro d t
  induction t using Tm.induct generalizing d with
  | var _ | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    intro _; rfl
  | read _ a _ =>
    intro h; exact plainValInNc_isPlainValTerm h
  | alloc _ args _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm] at h ⊢
    exact List.all_eq_true.mpr fun a ha => plainValInNc_isPlainValTerm (List.all_eq_true.mp h a ha)
  | arrLit args _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm] at h ⊢
    exact List.all_eq_true.mpr fun a ha => plainValInNc_isPlainValTerm (List.all_eq_true.mp h a ha)
  | setElem a b c iha _ _ =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, plainValInNc_isPlainValTerm (width := width) (inNc := inNc) (d := d) h.1.2⟩,
      plainValInNc_isPlainValTerm (width := width) (inNc := inNc) (d := d) h.2⟩
  | write _ a b _ ihb =>
    intro h; simp only [plainAllocFlatInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, ihb h.2⟩
  | _ => intro h; simp [plainAllocFlatInNc] at h

theorem plainAllocInNc_isPlainAllocTerm {width d : Nat} {inNc : Nat → Bool} {t : Tm}
    (h : plainAllocInNc width inNc d t = true) : ProgramTyping.isPlainAllocTerm t = true := by
  cases t with
  | letE a b =>
    simp only [plainAllocInNc, ProgramTyping.isPlainAllocTerm, Bool.and_eq_true] at h ⊢
    exact ⟨plainAllocFlatInNc_isPlainAllocTerm h.1, plainAllocFlatInNc_isPlainAllocTerm h.2⟩
  | _ => exact plainAllocFlatInNc_isPlainAllocTerm (width := width) (inNc := inNc) (d := d) h

/-- Structurally recursive closed-term invariant for non-`letE` plain allocations/reads/writes. -/
private def PlainClosedFlat (Cl : Nat → Prop) : Tm → Prop
  | .readAt _ a => isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .makeAt .absent _ args => ∀ a ∈ args, isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .arrLit args => ∀ a ∈ args, isVal a = true ∧ ModuleOwnership.DirectIn Cl a
  | .setElem a b c => PlainClosedFlat Cl a ∧ PlainClosedFlat Cl b ∧ PlainClosedFlat Cl c
  | .writeAt _ a b => isVal a = true ∧ PlainClosedFlat Cl b
  | t => isVal t = true ∧ ModuleOwnership.DirectIn Cl t

/-- Closed-term invariant for plain allocations/reads/writes (with top-level `letE`) over `Cl`. -/
private def PlainClosed (Cl : Nat → Prop) : Tm → Prop
  | .letE a b => PlainClosedFlat Cl a ∧
      ∀ Cl', (∀ l, Cl l → Cl' l) → ∀ v, isVal v = true → ModuleOwnership.DirectIn Cl' v →
        PlainClosedFlat Cl' (subst 0 v b)
  | t => PlainClosedFlat Cl t

private theorem PlainClosedFlat.mono {Cl₁ Cl₂ : Nat → Prop} (hsub : ∀ l, Cl₁ l → Cl₂ l) :
    ∀ {t : Tm}, PlainClosedFlat Cl₁ t → PlainClosedFlat Cl₂ t := by
  intro t
  induction t using Tm.induct with
  | read _ _ _ => rintro ⟨hv, hd⟩; exact ⟨hv, hd.mono hsub⟩
  | alloc _ _ _ => intro h a ha; exact ⟨(h a ha).1, (h a ha).2.mono hsub⟩
  | arrLit _ _ => intro h a ha; exact ⟨(h a ha).1, (h a ha).2.mono hsub⟩
  | setElem _ _ _ iha ihb ihc => rintro ⟨ha, hb, hc⟩; exact ⟨iha ha, ihb hb, ihc hc⟩
  | write _ _ _ _ ihb => rintro ⟨ha, hb⟩; exact ⟨ha, ihb hb⟩
  | _ => rintro ⟨hv, hd⟩; exact ⟨hv, hd.mono hsub⟩

private theorem plainClosedFlat_of_isVal {Cl : Nat → Prop} {v : Tm}
    (hv : isVal v = true) (hp : PlainClosedFlat Cl v) : ModuleOwnership.DirectIn Cl v := by
  cases v <;> simp [isVal] at hv
  all_goals exact hp.2

private theorem plainClosed_of_isVal {Cl : Nat → Prop} {v : Tm}
    (hv : isVal v = true) (hp : PlainClosed Cl v) : ModuleOwnership.DirectIn Cl v := by
  cases v <;> simp [isVal] at hv
  all_goals exact hp.2

private theorem plainVal_eval_directIn {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {σ : Env} {d : Nat} {t : Tm}
    (hp : plainValInNc width inNc d t = true)
    (hlo : ∀ i, i < d → isVal (σ i) = true ∧ ModuleOwnership.DirectIn Cl (σ i))
    (hhi : ∀ i, i < width → inNc i = true → isVal (σ (i + d)) = true ∧ ModuleOwnership.DirectIn Cl (σ (i + d))) :
    isVal (instantiate 0 σ t) = true ∧ ModuleOwnership.DirectIn Cl (instantiate 0 σ t) := by
  cases t with
  | var i =>
    simp only [plainValInNc] at hp
    simp only [instantiate, Nat.sub_zero]
    split at hp
    · rename_i hlt; exact hlo i hlt
    · rename_i hge
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have heq : i - d + d = i := by omega
      have h := hhi (i - d) hp.1 hp.2
      rwa [heq] at h
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    refine ⟨rfl, ModuleOwnership.DirectIn.of_inert ?_⟩
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  | _ => simp [plainValInNc] at hp

private theorem isVal_of_plainVal_scope {width : Nat} {σ : Env} {t : Tm}
    (hval : ∀ i, i < width → isVal (σ i) = true)
    (hp : ProgramTyping.isPlainValTerm t = true) (hsc : checkScope width t = true) :
    isVal (instantiate 0 σ t) = true := by
  cases t with
  | var i =>
    simp only [checkScope, decide_eq_true_eq] at hsc
    simpa [instantiate] using hval i hsc
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
  | _ => simp [ProgramTyping.isPlainValTerm] at hp

private theorem plainClosedFlat_of_flat {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {σ : Env} {d : Nat} {t : Tm}
    (hp : plainAllocFlatInNc width inNc d t = true)
    (hval : ∀ i, i < width + d → isVal (σ i) = true)
    (hlo : ∀ i, i < d → isVal (σ i) = true ∧ ModuleOwnership.DirectIn Cl (σ i))
    (hhi : ∀ i, i < width → inNc i = true → isVal (σ (i + d)) = true ∧ ModuleOwnership.DirectIn Cl (σ (i + d))) :
    PlainClosedFlat Cl (instantiate 0 σ t) := by
  induction t using Tm.induct with
  | var i =>
    have h := plainVal_eval_directIn (t := .var i) hp hlo hhi
    cases hv : σ i <;> simp only [instantiate, Nat.sub_zero, hv] at h ⊢
    all_goals first | exact h | simp [isVal] at h
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    exact plainVal_eval_directIn hp hlo hhi
  | read f a _ =>
    simp only [plainAllocFlatInNc] at hp
    simpa only [instantiate, PlainClosedFlat] using plainVal_eval_directIn hp hlo hhi
  | alloc ns args _ =>
    simp only [plainAllocFlatInNc, List.all_eq_true] at hp
    simp only [instantiate, instantiateArgs_eq_map, PlainClosedFlat, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact plainVal_eval_directIn (hp a ha) hlo hhi
  | arrLit args _ =>
    simp only [plainAllocFlatInNc, List.all_eq_true] at hp
    simp only [instantiate, instantiateArgs_eq_map, PlainClosedFlat, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩
    exact plainVal_eval_directIn (hp a ha) hlo hhi
  | setElem a b c iha _ _ =>
    simp only [plainAllocFlatInNc, Bool.and_eq_true] at hp
    have hb := plainVal_eval_directIn hp.1.2 hlo hhi
    have hc := plainVal_eval_directIn hp.2 hlo hhi
    refine ⟨iha hp.1.1, ?_, ?_⟩
    · cases hbe : instantiate 0 σ b <;> simp only [hbe] at hb ⊢
      all_goals first | exact hb | simp [isVal] at hb
    · cases hce : instantiate 0 σ c <;> simp only [hce] at hc ⊢
      all_goals first | exact hc | simp [isVal] at hc
  | write f a b _ ihb =>
    simp only [plainAllocFlatInNc, Bool.and_eq_true] at hp
    exact ⟨isVal_of_plainVal_scope hval hp.1.1 hp.1.2, ihb hp.2⟩
  | _ => simp [plainAllocFlatInNc] at hp

private theorem plainClosed_of_plainAllocInNc {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {ρ : Env} {t : Tm}
    (hp : plainAllocInNc width inNc 0 t = true)
    (hsc : ∀ i, Scoped 0 (ρ i))
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hnc : ∀ i, i < width → inNc i = true → ModuleOwnership.DirectIn Cl (ρ i)) :
    PlainClosed Cl (instantiate 0 ρ t) := by
  cases t with
  | letE a b =>
    simp only [plainAllocInNc, Bool.and_eq_true] at hp
    simp only [instantiate, PlainClosed]
    refine ⟨plainClosedFlat_of_flat (d := 0) hp.1 (by simpa using hval) (fun _ hi => by omega)
        (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩), ?_⟩
    intro Cl' hsub v hv hdv
    rw [instantiate_beta ρ hsc v b 0]
    refine plainClosedFlat_of_flat (d := 1) hp.2 ?_ ?_ ?_
    · intro i hi
      cases i with
      | zero => simpa [push] using hv
      | succ j => simpa [push] using hval j (by omega)
    · intro i hi
      cases i with
      | zero => exact ⟨hv, hdv⟩
      | succ j => omega
    · intro i hi hni
      simpa [push] using ⟨hval i hi, (hnc i hi hni).mono hsub⟩
  | _ =>
    have hf : PlainClosedFlat Cl (instantiate 0 ρ _) :=
      plainClosedFlat_of_flat (d := 0) hp (by simpa using hval) (fun _ hi => by omega)
        (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩)
    cases h : instantiate 0 ρ _ <;> simp only [h] at hf ⊢
    all_goals first | exact hf | (simp [PlainClosedFlat, isVal] at hf)

/-- Extended closed-public location predicate: original `Cl` plus every fresh
location in `[m_base, len)`. -/
private def ExtCl (Cl : Nat → Prop) (m_base len : Nat) : Nat → Prop :=
  fun l => Cl l ∨ (m_base ≤ l ∧ l < len)

private theorem ExtCl.mono {Cl : Nat → Prop} {m_base len₁ len₂ : Nat} (hle : len₁ ≤ len₂) :
    ∀ l, ExtCl Cl m_base len₁ l → ExtCl Cl m_base len₂ l := fun _ h =>
  h.elim .inl (fun ⟨h1, h2⟩ => .inr ⟨h1, Nat.lt_of_lt_of_le h2 hle⟩)

private theorem mem_slots_range {base : Nat} {ns : List PropKey} {k : PropKey} {l : Nat}
    (h : (k, l) ∈ slots base ns) : base ≤ l ∧ l < base + ns.length := by
  induction ns generalizing base with
  | nil => cases h
  | cons f fs ih =>
    simp only [slots, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | htl
    · simp
    · obtain ⟨h1, h2⟩ := ih htl
      simp only [List.length_cons]; omega

private theorem mem_elemSlots_range {base n l : Nat}
    (h : some l ∈ elemSlots base n) : base ≤ l ∧ l < base + n := by
  simp only [elemSlots, List.mem_map, List.mem_range, Option.some.injEq] at h
  obtain ⟨i, hi, rfl⟩ := h
  omega

private theorem mem_placeAt_cases {ls : List (Option Nat)} {k loc l : Nat}
    (h : some l ∈ placeAt ls k loc) : some l ∈ ls ∨ l = loc := by
  unfold placeAt at h
  rcases List.mem_or_eq_of_mem_set h with h1 | h2
  · rcases List.mem_append.mp h1 with hls | hrep
    · exact .inl hls
    · simp [List.mem_replicate] at hrep
  · cases h2; exact .inr rfl

private theorem closedPublic_append_directIn {n : Nat} {W : WorldT n} {h vs : Heap}
    {Cl : Nat → Prop} {m_base : Nat}
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < (h ++ vs).length → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hvs : ∀ v ∈ vs, ModuleOwnership.DirectIn (ExtCl Cl m_base (h ++ vs).length) v) :
    ModuleOwnership.ClosedPublic W (h ++ vs) (ExtCl Cl m_base (h ++ vs).length) := by
  have hle : h.length ≤ (h ++ vs).length := by simp
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl v hv => ?_⟩
  · rcases hl with h1 | ⟨h1, h2⟩
    · exact hcl.1 l (.inl h1)
    · exact hplain l h1 h2
  · rcases hl with h1 | ⟨_, h2⟩
    · exact Nat.lt_of_lt_of_le (hcl.2.1 l (.inl h1)) hle
    · exact h2
  · by_cases hlt : l < h.length
    · rw [List.getElem?_append_left hlt] at hv
      have hl' : ExtCl Cl m_base h.length l := by
        rcases hl with h1 | ⟨h1, _⟩
        · exact .inl h1
        · exact .inr ⟨h1, hlt⟩
      exact (hcl.2.2 l hl' v hv).mono (ExtCl.mono hle)
    · rw [List.getElem?_append_right (Nat.not_lt.mp hlt)] at hv
      exact hvs v (List.mem_of_getElem? hv)

private theorem PlainClosedFlat.toPlainClosed {Cl : Nat → Prop} {t : Tm}
    (hp : PlainClosedFlat Cl t) : PlainClosed Cl t := by
  cases t with
  | letE _ _ => simp [PlainClosedFlat, isVal] at hp
  | _ => exact hp

private theorem step_plainClosedFlat {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base h_end : Nat}
    {h h' : Heap} {t t' : Tm}
    (hst : Step h t h' t')
    (hm : m_base ≤ h.length)
    (hend : h'.length ≤ h_end)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < h_end → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hp : PlainClosedFlat (ExtCl Cl m_base h.length) t) :
    h.length ≤ h'.length ∧
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
    (PlainClosedFlat (ExtCl Cl m_base h'.length) t' ∨ ∃ e, Raises t' e) := by
  induction hst with
  | @makeArg c _ _ _ _ _ _ _ ha _ st _ =>
    cases c with
    | absent => exact absurd st (value_no_step (hp _ (List.mem_of_getElem? ha)).1)
    | _ => simp [PlainClosedFlat, isVal] at hp
  | @makeFields c ns vs h hvs hlen =>
    cases c with
    | absent =>
      have hlen_app : (h ++ vs ++ [Tm.nul]).length = h.length + vs.length + 1 := by simp; omega
      have hle : h.length ≤ (h ++ vs ++ [Tm.nul]).length := by omega
      have hcl' : ModuleOwnership.ClosedPublic W (h ++ (vs ++ [Tm.nul])) (ExtCl Cl m_base (h ++ (vs ++ [Tm.nul])).length) :=
        closedPublic_append_directIn hcl
          (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 (by simp only [List.length_append, List.length_singleton] at hend ⊢; omega)))
          (fun v hv => by
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact (hp v hv1).2.mono (ExtCl.mono (by simp only [List.length_append]; omega))
            · simp only [List.mem_singleton] at hv2; subst hv2; exact ModuleOwnership.DirectIn.of_nul)
      rw [← List.append_assoc] at hcl'
      refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
      refine ⟨fun k l hkl => ?_, fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
        fun _ _ hse => by simp [spineEntries] at hse⟩
      obtain ⟨h1, h2⟩ := mem_slots_range hkl
      exact .inr ⟨Nat.le_trans hm h1, by omega⟩
    | _ => simp [PlainClosedFlat, isVal] at hp
  | readC st _ => exact absurd st (value_no_step hp.1)
  | readField hlk hget =>
    exact ⟨Nat.le_refl _, hcl, .inl (by
      have hval := hhv _ _ hget
      have hd := hcl.2.2 _ (hp.2.1 _ _ (lookup_mem_pair hlk)) _ hget
      cases ‹Tm› <;> first | exact ⟨hval, hd⟩ | simp [isVal] at hval)⟩
  | readProto _ hlk hget =>
    exact ⟨Nat.le_refl _, hcl, .inl ⟨hhv _ _ hget, hcl.2.2 _ (hp.2.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget⟩⟩
  | readMissing _ _ =>
    exact ⟨Nat.le_refl _, hcl, .inl ⟨rfl, ModuleOwnership.DirectIn.of_undef⟩⟩
  | writeC1 st _ => exact absurd st (value_no_step hp.1)
  | writeC2 hva _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2
    refine ⟨hle, hcl', hnext.elim (fun hb' => .inl ⟨hp.1, hb'⟩) (fun ⟨e, hr⟩ => .inr ⟨e, .writeC2 hva hr⟩)⟩
  | @writeField _ _ _ _ l h v hv _ _ =>
    have hcl' : ModuleOwnership.ClosedPublic W (h.set l v) (ExtCl Cl m_base (h.set l v).length) := by
      rw [List.length_set]
      exact hcl.of_set (plainClosedFlat_of_isVal hv hp.2)
    exact ⟨by simp, hcl', .inl ⟨rfl, ModuleOwnership.DirectIn.of_nul⟩⟩
  | arrArg ha _ st _ => exact absurd st (value_no_step (hp _ (List.mem_of_getElem? ha)).1)
  | @arrSpread inits pre post ls vs h hpre _ _ =>
    have hsp : Tm.spread (.arr ls) ∈ inits := by rw [hpre]; simp
    have h := (hp _ hsp).1; simp [isVal] at h
  | @arrAlloc vs h hvs _ =>
    have hle : h.length ≤ (h ++ vs).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun v hv => (hp v hv).2.mono (ExtCl.mono hle))
    refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
    refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
      fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
      fun ls l hse hmem => ?_⟩
    simp only [spineEntries, Option.some.injEq] at hse; subst hse
    obtain ⟨h1, h2⟩ := mem_elemSlots_range hmem
    exact .inr ⟨Nat.le_trans hm h1, by simp; omega⟩
  | @arrAllocThrow _ h _ _ =>
    have hle : h.length ≤ (h ++ [Tm.nul]).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact ModuleOwnership.DirectIn.of_nul)
    exact ⟨hle, hcl', .inr ⟨_, Raises.throwV rfl rfl⟩⟩
  | setC1 _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.1
    refine ⟨hle, hcl', hnext.elim
      (fun ha' => .inl ⟨ha', hp.2.1.mono (ExtCl.mono hle), hp.2.2.mono (ExtCl.mono hle)⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC1 hr⟩)⟩
  | setC2 hva _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2.1
    refine ⟨hle, hcl', hnext.elim
      (fun hb' => .inl ⟨hp.1.mono (ExtCl.mono hle), hb', hp.2.2.mono (ExtCl.mono hle)⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC2 hva hr⟩)⟩
  | setC3 hva hvb _ ih =>
    obtain ⟨hle, hcl', hnext⟩ := ih hm hend hhv hcl hp.2.2
    refine ⟨hle, hcl', hnext.elim
      (fun hc' => .inl ⟨hp.1.mono (ExtCl.mono hle), hp.2.1.mono (ExtCl.mono hle), hc'⟩)
      (fun ⟨e, hr⟩ => .inr ⟨e, .setC3 hva hvb hr⟩)⟩
  | @setPresent _ _ l h v hv _ _ =>
    have hcl' : ModuleOwnership.ClosedPublic W (h.set l v) (ExtCl Cl m_base (h.set l v).length) := by
      rw [List.length_set]
      exact hcl.of_set (plainClosedFlat_of_isVal hv hp.2.2)
    refine ⟨by simp, hcl', .inl ⟨rfl, ?_⟩⟩
    rw [List.length_set]
    exact hp.1.2
  | @setGrow ls b k h v hv _ _ =>
    have hle : h.length ≤ (h ++ [v]).length := by simp
    have hcl' := closedPublic_append_directIn hcl (fun l h1 h2 => hplain l h1 (Nat.lt_of_lt_of_le h2 hend))
      (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact (plainClosedFlat_of_isVal hv hp.2.2).mono (ExtCl.mono hle))
    refine ⟨hle, hcl', .inl ⟨rfl, ?_⟩⟩
    refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
      fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
      fun ls' l hse hmem => ?_⟩
    simp only [spineEntries, Option.some.injEq] at hse; subst hse
    rcases mem_placeAt_cases hmem with h1 | rfl
    · exact ExtCl.mono hle l (hp.1.2.2.2 ls l rfl h1)
    · exact .inr ⟨hm, by simp⟩
  | _ =>
    simp [PlainClosedFlat, isVal] at hp

private theorem step_plainClosed {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base h_end : Nat}
    {h h' : Heap} {t t' : Tm}
    (hst : Step h t h' t')
    (hm : m_base ≤ h.length)
    (hend : h'.length ≤ h_end)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length))
    (hplain : ∀ l, m_base ≤ l → l < h_end → ∃ r, roleAt W l = some r ∧ r.owner = none)
    (hp : PlainClosed (ExtCl Cl m_base h.length) t) :
    h.length ≤ h'.length ∧
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
    (PlainClosed (ExtCl Cl m_base h'.length) t' ∨ ∃ e, Raises t' e) := by
  cases t with
  | letE a b =>
    obtain ⟨ha, hb⟩ := hp
    cases hst with
    | letC st =>
      obtain ⟨hle, hcl', hnext⟩ := step_plainClosedFlat st hm hend hhv hcl hplain ha
      refine ⟨hle, hcl', hnext.elim
        (fun ha' => .inl ⟨ha', fun Cl' hsub => hb Cl' (fun l hl => hsub l (ExtCl.mono hle l hl))⟩)
        (fun ⟨e, hr⟩ => .inr ⟨e, .letC hr⟩)⟩
    | letV hv =>
      exact ⟨Nat.le_refl _, hcl, .inl (hb _ (fun _ h => h) _ hv (plainClosedFlat_of_isVal hv ha)).toPlainClosed⟩
  | _ =>
    obtain ⟨hle, hcl', hnext⟩ := step_plainClosedFlat hst hm hend hhv hcl hplain hp
    exact ⟨hle, hcl', hnext.elim (fun h' => .inl h'.toPlainClosed) .inr⟩

private theorem steps_plainClosed {n : Nat} {W : WorldT n} {Cl : Nat → Prop} {m_base : Nat} :
    ∀ {k : Nat} {h h' : Heap} {t v : Tm},
      Steps k h t h' v → isVal v = true →
      m_base ≤ h.length → HeapVals h →
      ModuleOwnership.ClosedPublic W h (ExtCl Cl m_base h.length) →
      (∀ l, m_base ≤ l → l < h'.length → ∃ r, roleAt W l = some r ∧ r.owner = none) →
      PlainClosed (ExtCl Cl m_base h.length) t →
      ModuleOwnership.ClosedPublic W h' (ExtCl Cl m_base h'.length) ∧
      ModuleOwnership.DirectIn (ExtCl Cl m_base h'.length) v := by
  intro k
  induction k with
  | zero =>
    intro h h' t v hst hv _ _ hcl _ hp
    cases hst
    exact ⟨hcl, plainClosed_of_isVal hv hp⟩
  | succ k ih =>
    intro h h' t v hst hv hm hhv hcl hplain hp
    cases hst with
    | next st rest =>
      have hle_end : _ ≤ h'.length := LocalConfinement.steps_len_le rest
      have hhv1 : HeapVals _ := step_heapVals st hhv
      obtain ⟨hle, hcl1, hnext⟩ := step_plainClosed st hm hle_end hhv hcl hplain hp
      rcases hnext with hp1 | ⟨e, hr⟩
      · exact ih rest hv (Nat.le_trans hm hle) hhv1 hcl1 hplain hp1
      · cases rest with
        | refl => exact absurd hv (by simp [raises_not_val hr])
        | next st2 _ => exact absurd st2 (raises_no_step hr)

/-- Soundness of `specKeepsClosedPublic`: every `Cl` location either keeps its
prior value or holds an `Inert allC` value after a call meeting
`sp.Holds (WorldPreds.ofWorld s.W)`. -/
private theorem specKeepsClosedPublic_closed {G : NormalGraph ι} {Γ : List (Ty ι)}
    {s s' : TolerantFrames.IndexedHeap} {ρ : Env}
    {Cl : Nat → Prop} {mc : List Nat} {sp : CallEffects.EffectSpec}
    (hcl : ModuleOwnership.ClosedPublic s.W s.h Cl)
    (hmc : ∀ x ∈ mc, ∀ k loc, (k, loc) ∈ fieldsOf (ρ x) → isConfined s.W loc = true)
    (he' : EnvOk G Γ ρ s'.n s'.W)
    (hkcp : specKeepsClosedPublic G Γ mc sp = true)
    (hsp : sp.Holds (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s'.h) :
    ∀ l, Cl l → ∀ u', s'.h[l]? = some u' → s.h[l]? = some u' ∨ Inert allC u' := by
  simp only [specKeepsClosedPublic, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hkcp
  obtain ⟨hdflt, hall⟩ := hkcp
  intro l hl u' hu'
  have hlt := hcl.2.1 l hl
  obtain ⟨u, hu⟩ : ∃ u, s.h[l]? = some u := ⟨s.h[l], List.getElem?_eq_getElem hlt⟩
  have hnc : (CallEffects.WorldPreds.ofWorld s.W).modLoc l = false := by
    obtain ⟨r, hr, ho⟩ := hcl.1 l hl
    simp [CallEffects.WorldPreds.ofWorld, isConfined, hr, ho]
  have hnc' : isConfined s.W l = false := hnc
  by_cases hhas_inert : ∃ x k, fieldInertAt G Γ x k = true ∧ (fieldsOf (ρ x)).lookup k = some l
  · obtain ⟨x, k, hfi, hlk⟩ := hhas_inert
    exact .inr (fieldInertAt_sound hfi he' hlk hu')
  · have hcov_keep : ∀ c ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l, c = .keep := by
      intro c hc
      simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc
      rcases hall (R, c') hmem with (hk | rfl) | hmcR
      · exact hk
      · simp only [CallEffects.EffectRegion.mem, hnc] at hrm; cases hrm
      · cases R with
        | base r =>
          cases r with
          | field x k =>
            simp only [Bool.or_eq_true] at hmcR
            simp only [CallEffects.EffectRegion.mem, Region.mem, beq_iff_eq] at hrm
            rcases hmcR with hmx | hfi
            · have hx : x ∈ mc := List.contains_iff_mem.mp hmx
              have hmem_kl : (k, l) ∈ fieldsOf (ρ x) := by
                obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hrm
                rw [hEq]; simp
              have hcf := hmc x hx k l hmem_kl
              rw [hnc'] at hcf; cases hcf
            · exact absurd ⟨x, k, hfi, hrm⟩ hhas_inert
          | path x p k =>
            cases p with
            | nil =>
              simp only [Bool.or_eq_true] at hmcR
              simp only [CallEffects.EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hrm
              rcases hmcR with hmx | hfi
              · have hx : x ∈ mc := List.contains_iff_mem.mp hmx
                have hmem_kl : (k, l) ∈ fieldsOf (ρ x) := by
                  obtain ⟨l₁, l₂, hEq, _⟩ := List.lookup_eq_some_iff.mp hrm
                  rw [hEq]; simp
                have hcf := hmc x hx k l hmem_kl
                rw [hnc'] at hcf; cases hcf
              · exact absurd ⟨x, k, hfi, hrm⟩ hhas_inert
            | cons _ _ => simp at hmcR
          | fields x =>
            have hx : x ∈ mc := List.contains_iff_mem.mp hmcR
            simp only [CallEffects.EffectRegion.mem, Region.mem, fieldLocs, List.contains_iff_mem,
              List.mem_map, List.mem_filter] at hrm
            obtain ⟨⟨k, loc⟩, ⟨hkl, _⟩, rfl⟩ := hrm
            have hcf := hmc x hx k loc hkl
            rw [hnc'] at hcf; cases hcf
          | _ => simp at hmcR
        | _ => simp at hmcR
    have hbnd : sp.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l = .keep := by
      unfold CallEffects.EffectSpec.bnd
      cases hcs : sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l with
      | nil => exact hdflt
      | cons c cs =>
        have hmax : CallEffects.maxChanges (c :: cs) ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h l := by
          rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
        exact hcov_keep _ hmax
    obtain ⟨u'', hu'', hch⟩ := hsp.2 l u hu
    rw [hbnd] at hch
    simp only [Change.Holds] at hch
    rw [hu', Option.some.injEq] at hu''; subst hu''
    exact .inl (hch ▸ hu)

theorem callOperandsInNc_directIn {width : Nat} {inNc : Nat → Bool} {Cl : Nat → Prop}
    {ρ : Env} {e : Tm}
    (hcall : (match e with | .invoke .. | .construct .. => true | _ => false) = true)
    (hop : callOperandsInNc width inNc e = true)
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hnc : ∀ i, i < width → inNc i = true → ModuleOwnership.DirectIn Cl (ρ i)) :
    ModuleOwnership.DirectIn Cl (ExpressionEffects.receiverOf (instantiate 0 ρ e)) ∧
    ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ e), ModuleOwnership.DirectIn Cl a := by
  simp only [callOperandsInNc, Bool.and_eq_true, List.all_eq_true] at hop
  have heval : ∀ t, plainValInNc width inNc 0 t = true → ModuleOwnership.DirectIn Cl (instantiate 0 ρ t) := fun t ht =>
    (plainVal_eval_directIn (d := 0) ht (fun _ hi => by omega) (fun i hi hni => ⟨hval i hi, hnc i hi hni⟩)).2
  cases e with
  | invoke f r args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf,
      List.mem_map] at hop ⊢
    exact ⟨heval r hop.1, fun _ ⟨a, ha, hEq⟩ => hEq ▸ heval a (hop.2 a ha)⟩
  | construct f args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf,
      List.mem_map] at hop ⊢
    exact ⟨ModuleOwnership.DirectIn.of_undef, fun _ ⟨a, ha, hEq⟩ => hEq ▸ heval a (hop.2 a ha)⟩
  | _ => simp at hcall

theorem checkNode_sound_modConfined {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcAt : ModConfinedAt conf l ρ s.W)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModConfinedAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmc' : ModConfinedAt conf l ρ s'.W := modConfinedAt_transfer hadm hmcAt
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect).modConfined,
      ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → isConfined s'.W loc = true := by
    intro x hx fk loc hkl
    simp only [nodePostN, modConfinedPostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            rw [hveq] at hkl
            exact hmc' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) fk loc hkl
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmc' y hy fk loc hkl
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmc' y hy fk loc hkl
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmc' y hy fk loc hkl
  intro t pushed hmem
  exact modConfinedAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modConfined_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModConfinedAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modConfinedAt_empty hchk.1.2.1.2.1

theorem checkNode_sound_modCells {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcAt : ModCellsAt conf l ρ s.W)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModCellsAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmc' : ModCellsAt conf l ρ s'.W := modCellsAt_transfer hadm hmcAt
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect).modCells,
      ∀ {k' : Nat} (hk' : k' ≤ s'.n) (W' : WorldT k') (h' : Heap),
        WExt (trunc k' hk' s'.W) W' → HeapOk k' W' h' →
        ∃ loc, (fieldsOf (push v ρ x)).lookup (PropKey.str "value") = some loc ∧
          ∀ u, h'[loc]? = some u → ModuleOwnership.PublicValue W' h' u := by
    intro x hx k' hk' W' h' hw' hok'
    simp only [nodePostN, modCellsPostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            simp only [push, hveq]
            exact hmc' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) hk' W' h' hw' hok'
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmc' y hy hk' W' h' hw' hok'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmc' y hy hk' W' h' hw' hok'
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmc' y hy hk' W' h' hw' hok'
  intro t pushed hmem
  exact modCellsAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modCells_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModCellsAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modCellsAt_empty hchk.1.2.1.2.2.1

theorem checkNode_sound_modClosure {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ModClosureAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h := by
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hmcl' : ModClosureAt conf l ρ s'.W s'.h := modClosureAt_transfer_le hadm (LocalConfinement.steps_len_le hsteps) hmcl
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv (conf.at l)
      (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect conf.flatPriv).modClosure,
      ∀ {k' : Nat} {h1 h2 : Heap} {u : Tm} {args : List Tm},
        s'.h.length ≤ h1.length →
        (∀ a ∈ args, isVal a = true) →
        Steps k' h1 (.invoke (push v ρ x) .undef args) h2 u →
        isVal u = true →
        ∀ loc, loc < h1.length → isConfined s'.W loc = false → h2[loc]? = h1[loc]? := by
    intro x hx k' h1 h2 u args h1le hargs hst hv loc hlt hnc
    simp only [nodePostN, modClosurePostN] at hx
    split at hx
    · cases hx
    · cases hex : node.expression with
      | var i =>
        simp only [hex] at hx
        split at hx
        · rename_i hi
          rcases List.mem_cons.mp hx with rfl | htl
          · have hlt_i : i < c.context.length := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hi).1
            obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hlt_i⟩
            have hvi : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
            have hveq : v = ρ i := by
              simp only [hex, instantiate] at hsteps
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step hvi)
            simp only [push, hveq] at hst
            exact hmcl' i (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hi).2) h1le hargs hst hv loc hlt hnc
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
            exact hmcl' y hy h1le hargs hst hv loc hlt hnc
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hmcl' y hy h1le hargs hst hv loc hlt hnc
      | _ =>
        simp only [hex] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hmcl' y hy h1le hargs hst hv loc hlt hnc
  intro t pushed hmem
  exact modClosureAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost

theorem checkNode_sound_modClosure_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    ModClosureAt conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact modClosureAt_empty hchk.1.2.1.2.2.2

private theorem steps_throw_not_val :
    ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact steps_throw_not_val hrest hv

/-- Evaluating a field write whose written value is `DirectIn Cl` preserves
`ClosedPublic W h Cl` and returns `.nul`, regardless of whether the target
object is in `Cl`. -/
private theorem steps_writePublicVal_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {f : PropKey} {lhs rhs u : Val}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hdv : ModuleOwnership.DirectIn Cl rhs)
    (hst : Steps k h (.writeAt f lhs rhs) h' u) :
    ModuleOwnership.ClosedPublic W h' Cl ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | writeField =>
      cases hr with
      | refl => exact ⟨ModuleOwnership.ClosedPublic.of_set hcl hdv, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-- Evaluating a write into a module-confined object's own field preserves any
`ClosedPublic` set (which is disjoint from `isConfined W`) and returns `.nul`. -/
private theorem steps_writeModConfined_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {f : PropKey} {lhs rhs u : Val}
    (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hmc : ∀ key loc, (key, loc) ∈ fieldsOf lhs → isConfined W loc = true)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hst : Steps k h (.writeAt f lhs rhs) h' u) :
    (∀ m, Cl m → h'[m]? = h[m]?) ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | @writeField _ _ _ _ loc _ _ _ hlk =>
      cases hr with
      | refl =>
        refine ⟨fun m hm => ?_, rfl⟩
        have hcf : isConfined W loc = true := hmc f loc (lookup_mem_pair hlk)
        have hne : m ≠ loc := by
          intro hEq; subst hEq
          obtain ⟨r, hr', ho⟩ := hcl.1 m hm
          simp [isConfined, hr', ho] at hcf
        exact List.getElem?_set_ne (Ne.symm hne)
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-- Evaluating an in-bounds array element write `a.[] := a.[][i ↦ v]` where
`v` is `DirectIn Cl` preserves `ClosedPublic` (extending `Cl` by any newly
allocated plain cell) and returns `.nul`, regardless of whether `a` is in `Cl`. -/
private theorem steps_boundedWrite_closedPublic {n : Nat} {W : WorldT n}
    {Cl : Nat → Prop} {k : Nat} {h h' : Heap} {va vi vv u : Val}
    (ha : isVal va = true) (hi : isVal vi = true) (hv : isVal vv = true) (hu : isVal u = true)
    (hhv : HeapVals h)
    (hcl : ModuleOwnership.ClosedPublic W h Cl)
    (hdv : ModuleOwnership.DirectIn Cl vv)
    (hplain : ∀ m, h.length ≤ m → m < h'.length → ∃ r, roleAt W m = some r ∧ r.owner = none)
    (hst : Steps k h (.writeAt arraySpineKey va (.setElem (.readAt arraySpineKey va) vi vv)) h' u) :
    ModuleOwnership.ClosedPublic W h' (ExtCl Cl h.length h'.length) ∧ u = .nul := by
  have hcl_ext : ModuleOwnership.ClosedPublic W h (ExtCl Cl h.length h.length) := by
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm x hx => ?_⟩
    · rcases hm with h1 | ⟨h1, h2⟩
      · exact hcl.1 m h1
      · omega
    · rcases hm with h1 | ⟨_, h2⟩
      · exact hcl.2.1 m h1
      · exact h2
    · rcases hm with h1 | ⟨h1, h2⟩
      · exact (hcl.2.2 m h1 x hx).mono fun _ => Or.inl
      · omega
  have hnoOwnFalse : ∀ {m : Nat} {h0 : Heap} {fs : List (PropKey × Nat)} {desc : CallCode} {id : Nat} {e : Tm},
      fs.lookup arraySpineKey = none →
      Steps m h0 (.writeAt arraySpineKey (.objAt fs desc id) e) h' u → False := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ hst; cases hst; simp [isVal] at hu
    | succ m ih =>
      intro h0 fs desc id e hno hst
      cases hst with
      | next s r =>
        cases s with
        | writeC1 st => exact absurd st (value_no_step rfl)
        | writeC2 _ _ => exact ih hno r
        | writeField _ hlk _ => rw [hlk] at hno; cases hno
  cases hst with
  | refl => simp [isVal] at hu
  | next s1 r1 =>
    cases s1 with
    | writeC1 st => exact absurd st (value_no_step ha)
    | writeField hv' _ _ => simp [isVal] at hv'
    | writeC2 _ s1b =>
      cases s1b with
      | setC1 s1c =>
        cases s1c with
        | readC st => exact absurd st (value_no_step ha)
        | readProto hnoOwn _ _ => exact False.elim (hnoOwnFalse hnoOwn r1)
        | readMissing hnoOwn _ => exact False.elim (hnoOwnFalse hnoOwn r1)
        | @readField _ _ _ _ spLoc _ _ hlk hget =>
          cases r1 with
          | refl => simp [isVal] at hu
          | next s2 r2 =>
            cases s2 with
            | writeC1 st => exact absurd st (value_no_step ha)
            | writeField hv' _ _ => simp [isVal] at hv'
            | writeC2 _ s2b =>
              cases s2b with
              | setC1 st => exact absurd st (value_no_step (hhv _ _ hget))
              | setC2 _ st => exact absurd st (value_no_step hi)
              | setC3 _ _ st => exact absurd st (value_no_step hv)
              | @setPresent ls b loc _ _ _ _ _ =>
                cases r2 with
                | refl => simp [isVal] at hu
                | next s3 r3 =>
                  cases s3 with
                  | writeC1 st => exact absurd st (value_no_step ha)
                  | writeC2 _ st => exact absurd st (value_no_step (by rfl : isVal (.arr ls) = true))
                  | @writeField _ _ _ _ spLoc' _ _ _ hlk' =>
                    cases r3 with
                    | refl =>
                      rw [hlk] at hlk'; cases hlk'
                      have hlen : ((h.set loc vv).set spLoc (.arr ls)).length = h.length := by simp
                      rw [hlen]
                      have hcl1 : ModuleOwnership.ClosedPublic W (h.set loc vv) (ExtCl Cl h.length h.length) :=
                        hcl_ext.of_set (hdv.mono fun _ => Or.inl)
                      refine ⟨⟨hcl1.1, fun m hm => by simpa [List.length_set] using hcl1.2.1 m hm, fun m hm x hx => ?_⟩, rfl⟩
                      by_cases hms : m = spLoc
                      · subst hms
                        rw [List.getElem?_set_self (hcl1.2.1 m hm)] at hx
                        cases hx
                        exact hcl_ext.2.2 m hm (.arr ls) hget
                      · rw [List.getElem?_set_ne (Ne.symm hms)] at hx
                        exact hcl1.2.2 m hm x hx
                    | next st _ => exact absurd st (value_no_step (by rfl : isVal .nul = true))
              | @setGrow ls b idx _ _ _ _ _ =>
                cases r2 with
                | refl => simp [isVal] at hu
                | next s3 r3 =>
                  cases s3 with
                  | writeC1 st => exact absurd st (value_no_step ha)
                  | writeC2 _ st => exact absurd st (value_no_step (by rfl : isVal (.arr _) = true))
                  | @writeField _ _ _ _ spLoc' _ _ _ hlk' =>
                    cases r3 with
                    | refl =>
                      rw [hlk] at hlk'; cases hlk'
                      have hlen : ((h ++ [vv]).set spLoc (.arr (placeAt ls idx h.length))).length = (h ++ [vv]).length := by simp
                      rw [hlen]
                      have hcl1 : ModuleOwnership.ClosedPublic W (h ++ [vv]) (ExtCl Cl h.length (h ++ [vv]).length) :=
                        closedPublic_append_directIn hcl_ext (fun l h1 h2 => hplain l h1 (by rw [hlen]; exact h2))
                          (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hdv.mono fun _ => Or.inl)
                      have hsp_lt : spLoc < h.length := (List.getElem?_eq_some_iff.mp hget).1
                      refine ⟨⟨hcl1.1, fun m hm => by simpa [List.length_set] using hcl1.2.1 m hm, fun m hm x hx => ?_⟩, rfl⟩
                      by_cases hms : m = spLoc
                      · subst hms
                        rw [List.getElem?_set_self (hcl1.2.1 m hm)] at hx
                        cases hx
                        have hsp_cl : Cl m := by
                          rcases hm with h1 | ⟨h1, _⟩
                          · exact h1
                          · omega
                        have hdir_ls : ModuleOwnership.DirectIn Cl (.arr ls) := hcl.2.2 m hsp_cl (.arr ls) hget
                        refine ⟨fun _ _ hkl => by simp [fieldsOf] at hkl,
                          fun _ hs => by simp [HeapKnowledge.descriptorSpine] at hs,
                          fun ls' l hse hmem => ?_⟩
                        simp only [spineEntries, Option.some.injEq] at hse; subst hse
                        rcases mem_placeAt_cases hmem with h1 | rfl
                        · exact Or.inl (hdir_ls.2.2 ls l rfl h1)
                        · exact Or.inr ⟨Nat.le_refl _, by simp⟩
                      · rw [List.getElem?_set_ne (Ne.symm hms)] at hx
                        exact hcl1.2.2 m hm x hx
                    | next st _ => exact absurd st (value_no_step (by rfl : isVal .nul = true))
      | setC2 h1 _ => simp [isVal] at h1
      | setC3 h1 _ _ => simp [isVal] at h1

/-- **Single-node soundness of `noConfined` propagation** on normal exits and
(when `conf.preservesPublicParams.isSome`) return exits. -/
theorem checkNode_sound_noConfined {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hncAt : NoConfinedAt Cl₀ conf l ρ s.W s.h)
    (hmcAt : ModConfinedAt conf l ρ s.W)
    (hmcCells : ModCellsAt conf l ρ s.W)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hplain : (noConfinedPlainAlloc G images codes sums c node stepK deriv (conf.at l) effect = true ∨
        noConfinedBoundedWrite G images c node stepK deriv (conf.at l) effect = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hcall : noConfinedCallPreserves G images codes sums c node stepK deriv (conf.at l) = true →
      ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
        ModuleOwnership.PreservesClosedPublic s.W s.h
          (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
          (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression) ++ pad)
          s'.W s'.h v)
    (hcallHeap : noConfinedCallPreservesHeap G images codes sums c node stepK deriv = true →
      ModuleOwnership.PreservesClosedPublicHeap s.W s.h s'.W s'.h)
    (hpubRet : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v)
    (hreseed : conf.preservesPublicParams.isNone = true → ∀ m, ¬ Cl₀ m) :
    (∀ t pushed, (t, pushed) ∈ normalExits node →
      NoConfinedAt Cl₀ conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h) ∧
    (conf.preservesPublicParams.isSome = true → node.continuation = .ret →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
        ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ((conf.preservesPublicParams.map (·.2)).getD false = true → ModuleOwnership.DirectIn Cl' v)) := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, ⟨hthrowOk, hpubCert⟩⟩ := hchk
  by_cases htl : conf.throwOnly.contains l = true
  · simp only [htl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem] at hthrowOk
    rcases hthrowOk.1.2 with hth | ⟨hnret, hexits⟩
    · cases hex : node.expression with
      | throw a =>
        rw [hex] at hsteps
        exact False.elim (steps_throw_not_val hsteps hval)
      | _ => rw [hex] at hth; cases hth
    · refine ⟨fun t pushed hmem => noConfinedAt_throwOnly (hexits (t, pushed) hmem), fun _ hret => ?_⟩
      rw [hret] at hnret; cases hnret
  have htlF : conf.throwOnly.contains l = false := Bool.eq_false_iff.mpr htl
  have hnt : l ∉ conf.throwOnly := fun h => by rw [List.contains_iff_mem.mpr h] at htlF; cases htlF
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hinert_slot : ∀ {Cl : Nat → Prop} {i}, i < c.context.length →
      (pre.noConfined.contains i || inertTy G (c.context.getD i [])) = true →
      (∀ x ∈ pre.noConfined, ModuleOwnership.DirectIn Cl (ρ x)) →
      ModuleOwnership.DirectIn Cl (ρ i) := by
    intro Cl i hi hor hnc
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hor
    rcases hor with hm | hin
    · exact hnc i hm
    · obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
      have hA' : c.context.getD i [] = A := by simp [List.getD_eq_getElem?_getD, hA]
      rw [hA'] at hin
      exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he.2 i A hA))
  have hcl_keep : ∀ {Cl : Nat → Prop},
      ModuleOwnership.ClosedPublic s.W s.h Cl →
      (∀ m, Cl m → s'.h[m]? = s.h[m]?) →
      ModuleOwnership.ClosedPublic s'.W s'.h Cl := by
    intro Cl hcl heq
    refine ⟨fun m hm => ?_, fun m hm => Nat.lt_of_lt_of_le (hcl.2.1 m hm) hadm.length_le,
      fun m hm u hu => hcl.2.2 m hm u (by rwa [← heq m hm])⟩
    obtain ⟨r, hr, ho⟩ := hcl.1 m hm
    have htr : roleAt (trunc s'.n hadm.1 s.W) m = some r := by simp [roleAt_trunc, hr]
    exact ⟨r, WExt_roleAt hadm.2 htr, ho⟩
  have hshift : ∀ {Cl : Nat → Prop},
      (∀ x ∈ pre.noConfined, ModuleOwnership.DirectIn Cl (ρ x)) →
      ∀ x ∈ pre.noConfined.map (· + 1), ModuleOwnership.DirectIn Cl (push v ρ x) := by
    intro Cl hnc x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hnc y hy
  let forceNc := conf.preservesPublicParams.isSome
  have hpostOpt : ∀ ncPost,
      noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect = some ncPost →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧ ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ∀ x ∈ ncPost, ModuleOwnership.DirectIn Cl' (push v ρ x) := by
    intro ncPost hopt
    unfold noConfinedPostNOpt at hopt
    by_cases hskip : (!forceNc && pre.noConfined.isEmpty) = true
    · simp only [hskip, ↓reduceIte] at hopt
      split at hopt
      · rename_i hpr
        simp only [Option.some.injEq] at hopt; subst hopt
        have hnone : conf.preservesPublicParams.isNone = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', forceNc] at hskip
          exact Option.isSome_eq_false_iff.mp hskip.1
        obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
        refine ⟨Cl_ret, fun m hm => False.elim (hreseed hnone m hm), hcl_ret, fun x hx => ?_⟩
        simp only [List.mem_singleton] at hx; subst hx; exact hdv_ret
      · cases hopt
    · simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte] at hopt
      have hactive : forceNc = true ∨ pre.noConfined ≠ [] := by
        by_cases hf : forceNc = true
        · exact .inl hf
        · right
          intro hemp
          apply hskip
          simp [Bool.eq_false_iff.mpr hf, hemp]
      obtain ⟨Cl, hsub₀, hcl, hnc⟩ := hncAt hnt hactive
      by_cases hpa : noConfinedPlainAlloc G images codes sums c node stepK deriv pre effect = true
      · simp only [hpa, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
        have hpn := hplain (.inl hpa)
        have hpa_in : plainAllocInNc c.context.length
            (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) 0 node.expression = true := by
          simp only [noConfinedPlainAlloc, Bool.and_eq_true] at hpa; exact hpa.1.2
        have hpc := plainClosed_of_plainAllocInNc (Cl := ExtCl Cl s.h.length s.h.length) hpa_in he.1 hval_lt
          (fun i hi hni => (hinert_slot hi hni hnc).mono (fun _ h => Or.inl h))
        have hhv_s : HeapVals s.h := fun loc u hu => by
          have hlt : loc < (toList s.W).length := by
            have := (List.getElem?_eq_some_iff.mp hu).1
            have := s.ok.1.1; omega
          obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
          obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
          rw [hu] at hu'; cases hu'
          obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
          have hlt_p : p < s.n := by omega
          exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
        have hcl_ext : ModuleOwnership.ClosedPublic s'.W s.h (ExtCl Cl s.h.length s.h.length) := by
          refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm u hu => ?_⟩
          · rcases hm with h1 | ⟨h1, h2⟩
            · obtain ⟨r, hr, ho⟩ := hcl.1 m h1
              exact ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩
            · omega
          · rcases hm with h1 | ⟨_, h2⟩
            · exact hcl.2.1 m h1
            · exact h2
          · rcases hm with h1 | ⟨h1, h2⟩
            · exact (hcl.2.2 m h1 u hu).mono (fun _ h => Or.inl h)
            · omega
        have hplain_end : ∀ m, s.h.length ≤ m → m < s'.h.length → ∃ r, roleAt s'.W m = some r ∧ r.owner = none := by
          intro m hm1 hm2
          have hlenW : (entries s'.W).length = s'.h.length := by
            have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
          have hltR : m < (roles s'.W).length := by rw [roles_length, hlenW]; exact hm2
          obtain ⟨r, hr⟩ : ∃ r, roleAt s'.W m = some r := ⟨(roles s'.W)[m], List.getElem?_eq_getElem hltR⟩
          exact ⟨r, hr, hpn m hm1 r hr⟩
        obtain ⟨hcl', hdv⟩ := steps_plainClosed hsteps hval (Nat.le_refl _) hhv_s hcl_ext hplain_end hpc
        refine ⟨ExtCl Cl s.h.length s'.h.length, fun m hm => Or.inl (hsub₀ m hm), hcl', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hdv
        · exact (hshift hnc x htl).mono (fun _ h => Or.inl h)
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hopt
        by_cases hwpv : noConfinedWritePublicVal G c pre node.expression = true
        · simp only [hwpv, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
          cases hex : node.expression with
          | writeAt f lhs rhs =>
            cases lhs with
            | var a =>
              rw [hex] at hwpv hsteps
              simp only [noConfinedWritePublicVal, Bool.and_eq_true, decide_eq_true_eq] at hwpv
              obtain ⟨ha_lt, hrhs_ok⟩ := hwpv
              simp only [instantiate, Nat.sub_zero] at hsteps
              have hcl_w' : ModuleOwnership.ClosedPublic s'.W s.h Cl :=
                ⟨fun m hm =>
                   let ⟨r, hr, ho⟩ := hcl.1 m hm
                   ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩,
                 hcl.2.1, hcl.2.2⟩
              have ⟨hrhs_val, hdv⟩ : isVal (instantiate 0 ρ rhs) = true ∧ ModuleOwnership.DirectIn Cl (instantiate 0 ρ rhs) := by
                cases rhs with
                | var v =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrhs_ok
                  exact ⟨hval_lt v hrhs_ok.1, hinert_slot hrhs_ok.1 hrhs_ok.2 hnc⟩
                | undef => exact ⟨rfl, ModuleOwnership.DirectIn.of_undef⟩
                | nul => exact ⟨rfl, ModuleOwnership.DirectIn.of_nul⟩
                | tru | fls | num _ | str _ | bigint _ | sym _ =>
                  exact ⟨rfl, ⟨fun _ _ h => by simp [instantiate, fieldsOf] at h,
                    fun _ h => by simp [instantiate, HeapKnowledge.descriptorSpine] at h,
                    fun _ _ h _ => by simp [instantiate, spineEntries] at h⟩⟩
                | _ => cases hrhs_ok
              obtain ⟨hcl', rfl⟩ := steps_writePublicVal_closedPublic (hval_lt a ha_lt) hrhs_val hval hcl_w' hdv hsteps
              refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ModuleOwnership.DirectIn.of_nul
              · exact hshift hnc x htl
            | _ => rw [hex] at hwpv; cases hwpv
          | _ => rw [hex] at hwpv; cases hwpv
        · simp only [hwpv, Bool.false_eq_true, ↓reduceIte] at hopt
          by_cases hwmc : noConfinedWriteModConfined c.context.length pre node.expression = true
          · simp only [hwmc, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
            cases hex : node.expression with
            | writeAt f a b =>
              cases a with
              | var ia =>
                rw [hex] at hwmc hsteps
                simp only [noConfinedWriteModConfined, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hwmc
                obtain ⟨⟨⟨hia, hmc_ia⟩, hpb⟩, hscb⟩ := hwmc
                have hvb : isVal (instantiate 0 ρ b) = true := by
                  cases b with
                  | var ib =>
                    simp only [checkScope, decide_eq_true_eq] at hscb
                    simpa [instantiate] using hval_lt ib hscb
                  | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                  | _ => simp [ProgramTyping.isPlainValTerm] at hpb
                simp only [instantiate, Nat.sub_zero] at hsteps
                obtain ⟨hkeep_mc, rfl⟩ := steps_writeModConfined_closedPublic (hval_lt ia hia) hvb hval
                  (hmcAt ia hmc_ia) hcl hsteps
                refine ⟨Cl, hsub₀, hcl_keep hcl hkeep_mc, fun x hx => ?_⟩
                rcases List.mem_cons.mp hx with rfl | htl
                · exact ModuleOwnership.DirectIn.of_nul
                · exact hshift hnc x htl
              | _ => rw [hex] at hwmc; simp [noConfinedWriteModConfined] at hwmc
            | _ => rw [hex] at hwmc; simp [noConfinedWriteModConfined] at hwmc
          · simp only [hwmc, Bool.false_eq_true, ↓reduceIte] at hopt
            by_cases hbw : noConfinedBoundedWrite G images c node stepK deriv pre effect = true
            · simp only [hbw, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
              have hpn := hplain (.inr hbw)
              cases heff : effect with
              | none => rw [heff] at hbw; simp [noConfinedBoundedWrite] at hbw
              | some ef =>
                cases ef with
                | boundedWrite ia ii iv sub =>
                  rw [heff] at hbw
                  simp only [noConfinedBoundedWrite, Bool.and_eq_true, decide_eq_true_eq] at hbw
                  obtain ⟨_, ⟨⟨⟨hia, hiv⟩, hv_nc⟩, hbwc⟩⟩ := hbw
                  have hbwc' := hbwc
                  simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbwc'
                  have hex_eq := IndexWrites.boundedSlots_eq hbwc'.1.1.1.1
                  have hii : ii < c.context.length := hbwc'.1.1.1.2
                  rw [hex_eq] at hsteps
                  simp only [instantiate, Nat.sub_zero] at hsteps
                  have hhv_s : HeapVals s.h := fun loc u hu => by
                    have hlt : loc < (toList s.W).length := by
                      have := (List.getElem?_eq_some_iff.mp hu).1
                      have := s.ok.1.1; omega
                    obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
                    obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
                    rw [hu] at hu'; cases hu'
                    obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
                    have hlt_p : p < s.n := by omega
                    exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
                  have hcl_w' : ModuleOwnership.ClosedPublic s'.W s.h Cl :=
                    ⟨fun m hm =>
                       let ⟨r, hr, ho⟩ := hcl.1 m hm
                       ⟨r, WExt_roleAt hadm.2 (by simp [roleAt_trunc, hr]), ho⟩,
                     hcl.2.1, hcl.2.2⟩
                  have hplain_end : ∀ m, s.h.length ≤ m → m < s'.h.length → ∃ r, roleAt s'.W m = some r ∧ r.owner = none := by
                    intro m hm1 hm2
                    have hlenW : (entries s'.W).length = s'.h.length := by
                      have := s'.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
                    have hltR : m < (roles s'.W).length := by rw [roles_length, hlenW]; exact hm2
                    obtain ⟨r, hr⟩ : ∃ r, roleAt s'.W m = some r := ⟨(roles s'.W)[m], List.getElem?_eq_getElem hltR⟩
                    exact ⟨r, hr, hpn m hm1 r hr⟩
                  obtain ⟨hcl', rfl⟩ := steps_boundedWrite_closedPublic (hval_lt ia hia) (hval_lt ii hii) (hval_lt iv hiv)
                    hval hhv_s hcl_w' (hinert_slot hiv hv_nc hnc) hplain_end hsteps
                  refine ⟨ExtCl Cl s.h.length s'.h.length, fun m hm => Or.inl (hsub₀ m hm), hcl', fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact ModuleOwnership.DirectIn.of_nul
                  · exact (hshift hnc x htl).mono fun _ => Or.inl
                | _ => rw [heff] at hbw; simp [noConfinedBoundedWrite] at hbw
            · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hopt
              by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
              · simp only [hinsp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                simp only [Bool.and_eq_true] at hinsp
                have hhv : HeapVals s.h := fun loc u hu => by
                  have hlt : loc < (toList s.W).length := by
                    have := (List.getElem?_eq_some_iff.mp hu).1
                    have := s.ok.1.1; omega
                  obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
                  obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
                  rw [hu] at hu'; cases hu'
                  obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
                  have hlt_p : p < s.n := by omega
                  exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
                have hpref : s.h.IsPrefix s'.h :=
                  LocalConfinement.inspect_steps_prefix hsteps (inspect_instantiate_vals hinsp.1 hinsp.2 hval_lt) hhv
                have hcl' : ModuleOwnership.ClosedPublic s'.W s'.h Cl :=
                  hcl_keep hcl fun m hm => (LocalConfinement.prefix_keep hpref).2 m (hcl.2.1 m hm)
                split
                · rename_i hadd0
                  simp only [Bool.or_eq_true] at hadd0
                  rcases hadd0 with (hin | hres) | hrcell
                  · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | htl
                    · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                    · exact hshift hnc x htl
                  · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | htl
                    · cases hex : node.expression with
                      | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ =>
                        rw [hex] at hsteps; simp only [instantiate] at hsteps
                        rw [PromiseCalls.steps_value (by rfl) hsteps]
                        exact ⟨fun _ _ h => by simp [push, fieldsOf] at h, fun _ h => by simp [push, HeapKnowledge.descriptorSpine] at h, fun _ _ h _ => by simp [push, spineEntries] at h⟩
                      | var i =>
                        rw [hex] at hres hsteps
                        simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                        simp only [instantiate, Nat.sub_zero] at hsteps
                        rw [PromiseCalls.steps_value (hval_lt i (of_decide_eq_true hres.1)) hsteps]
                        exact hnc i hres.2
                      | readAt f a =>
                        cases a with
                        | var i =>
                          rw [hex] at hres hsteps
                          simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                          simp only [instantiate, Nat.sub_zero] at hsteps
                          exact ModuleOwnership.steps_readAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1)) hval hcl (hnc i hres.2) hsteps
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | elemAt a idx =>
                        cases a with
                        | var i =>
                          cases idx with
                          | var j =>
                            rw [hex] at hres hsteps
                            simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                            simp only [instantiate, Nat.sub_zero] at hsteps
                            exact ModuleOwnership.steps_elemAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1.1))
                              (hval_lt j (of_decide_eq_true hres.1.2)) hval hcl (hnc i hres.2) hsteps
                          | _ => rw [hex] at hres; simp [resPubExpr] at hres
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | indexAt a idx =>
                        cases a with
                        | var i =>
                          cases idx with
                          | var j =>
                            rw [hex] at hres hsteps
                            simp only [resPubExpr, Bool.and_eq_true, List.contains_iff_mem] at hres
                            simp only [instantiate, Nat.sub_zero] at hsteps
                            exact ModuleOwnership.steps_indexAt_closedPublic hhv (hval_lt i (of_decide_eq_true hres.1.1))
                              (hval_lt j (of_decide_eq_true hres.1.2)) hval hcl (hnc i hres.2) hsteps
                          | _ => rw [hex] at hres; simp [resPubExpr] at hres
                        | _ => rw [hex] at hres; simp [resPubExpr] at hres
                      | _ => rw [hex] at hres; simp [resPubExpr] at hres
                    · exact hshift hnc x htl
                  · cases hex : node.expression with
                    | readAt f a =>
                      cases a with
                      | var i =>
                        rw [hex] at hrcell hsteps
                        simp only [readModCell, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hrcell
                        obtain ⟨⟨rfl, hlt⟩, him⟩ := hrcell
                        simp only [instantiate, Nat.sub_zero] at hsteps
                        obtain ⟨loc, hlk_cell, hpub_cell⟩ := hmcCells i him (Nat.le_refl _) s.W s.h (by rw [trunc_id]; exact WExt_refl s.W) s.ok
                        have hpub_v : ModuleOwnership.PublicValue s.W s.h v := by
                          have hval_i := hval_lt i hlt
                          generalize hri : ρ i = rv at hsteps hlk_cell hval_i
                          generalize hsh : s.h = h0 at hsteps
                          generalize hs'h : s'.h = h1 at hsteps
                          cases hsteps with
                          | refl => simp [isVal] at hval
                          | next hs hr =>
                            subst hsh
                            cases hs with
                            | readC hs' => exact absurd hs' (value_no_step hval_i)
                            | readField hlk hget =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hlk; cases hlk
                              cases hr with
                              | refl => exact hpub_cell v hget
                              | next hs2 _ => exact absurd hs2 (value_no_step (hhv _ _ hget))
                            | readProto hnone _ _ =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hnone; cases hnone
                            | readMissing hnone _ =>
                              simp only [fieldsOf] at hlk_cell
                              rw [hlk_cell] at hnone; cases hnone
                        obtain ⟨Cl₁, hcl₁, hdir₁⟩ := hpub_v
                        have hcl₁' : ModuleOwnership.ClosedPublic s'.W s'.h Cl₁ :=
                          hcl_keep hcl₁ fun m hm => (LocalConfinement.prefix_keep hpref).2 m (hcl₁.2.1 m hm)
                        refine ⟨fun m => Cl m ∨ Cl₁ m, fun m hm => .inl (hsub₀ m hm), hcl'.union hcl₁', fun x hx => ?_⟩
                        rcases List.mem_cons.mp hx with rfl | htl
                        · exact hdir₁.mono fun _ => .inr
                        · exact (hshift hnc x htl).mono fun _ => .inl
                      | _ => rw [hex] at hrcell; simp [readModCell] at hrcell
                    | _ => rw [hex] at hrcell; simp [readModCell] at hrcell
                · exact ⟨Cl, hsub₀, hcl', hshift hnc⟩
              · simp only [hinsp, Bool.false_eq_true, ↓reduceIte] at hopt
                by_cases hcp : noConfinedCallPreserves G images codes sums c node stepK deriv pre = true
                · simp only [hcp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                  obtain ⟨pad, hpad, hpcp⟩ := hcall hcp
                  have hop : callOperandsInNc c.context.length
                      (fun i => pre.noConfined.contains i || inertTy G (c.context.getD i [])) node.expression = true := by
                    simp only [noConfinedCallPreserves, Bool.and_eq_true] at hcp
                    cases hd : deriv with
                    | none => rw [hd] at hcp; cases hcp.2
                    | some d =>
                      simp only [hd] at hcp
                      cases hse : ExpressionEffects.selectedEffect d with
                      | none => simp only [hse] at hcp; simp at hcp
                      | some eff => simp only [hse, Bool.and_eq_true] at hcp; exact hcp.2.2.2
                  have hinv : (match node.expression with | .invoke .. | .construct .. => true | _ => false) = true := by
                    simp only [noConfinedCallPreserves, Bool.and_eq_true] at hcp; exact hcp.1
                  obtain ⟨hr_nc, hargs_nc⟩ := callOperandsInNc_directIn hinv hop hval_lt (fun i hi hni => hinert_slot hi hni hnc)
                  have hargs_pad : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ node.expression) ++ pad,
                      ModuleOwnership.DirectIn Cl a := fun a ha => by
                    rcases List.mem_append.mp ha with ha1 | ha2
                    · exact hargs_nc a ha1
                    · rw [hpad a ha2]; exact ModuleOwnership.DirectIn.of_undef
                  obtain ⟨Cl', hsub, hcl', hdv⟩ := hpcp Cl hcl hr_nc hargs_pad
                  refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact hdv
                  · exact (hshift hnc x htl).mono hsub
                · simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hopt
                  by_cases hcph : noConfinedCallPreservesHeap G images codes sums c node stepK deriv = true
                  · simp only [hcph, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                    obtain ⟨Cl', hsub, hcl'⟩ := hcallHeap hcph Cl hcl
                    cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
                    | none =>
                      simp only [Bool.or_false]
                      split
                      · rename_i hadd0
                        simp only [Bool.or_eq_true] at hadd0
                        rcases hadd0 with hin | hpr
                        · refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                          · exact (hshift hnc x htl).mono hsub
                        · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                          refine ⟨fun m => Cl' m ∨ Cl_ret m, fun m hm => Or.inl (hsub m (hsub₀ m hm)),
                            ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact hdv_ret.mono (fun _ => Or.inr)
                          · exact (hshift hnc x htl).mono (fun _ h => Or.inl (hsub _ h))
                      · exact ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => (hshift hnc x hx).mono hsub⟩
                    | some a =>
                      dsimp only
                      split
                      · rename_i hadd0
                        simp only [Bool.or_eq_true] at hadd0
                        rcases hadd0 with (hin | hal) | hpr
                        · refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                          · exact (hshift hnc x htl).mono hsub
                        · refine ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | htl
                          · rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
                            exact (hnc a (List.contains_iff_mem.mp hal)).mono hsub
                          · exact (hshift hnc x htl).mono hsub
                        · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                          refine ⟨fun m => Cl' m ∨ Cl_ret m, fun m hm => Or.inl (hsub m (hsub₀ m hm)),
                            ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | htl
                          · exact hdv_ret.mono (fun _ => Or.inr)
                          · exact (hshift hnc x htl).mono (fun _ h => Or.inl (hsub _ h))
                      · exact ⟨Cl', fun m hm => hsub m (hsub₀ m hm), hcl', fun x hx => (hshift hnc x hx).mono hsub⟩
                  · simp only [hcph, Bool.false_eq_true, ↓reduceIte] at hopt
                    cases hms : modCallSpecWith G images codes sums c node stepK deriv pre with
                    | none => simp only [hms] at hopt; cases hopt
                    | some sp =>
                      simp only [hms] at hopt
                      by_cases hkcp : specKeepsClosedPublic G c.context pre.modConfined sp = true
                      · simp only [hkcp, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
                        obtain ⟨_, hsp⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
                        have he'_pre : EnvOk G c.context ρ s'.n s'.W := ⟨fun i => he'.1 (i + 1), fun i A hA => he'.2 (i + 1) A hA⟩
                        have hcl' : ModuleOwnership.ClosedPublic s'.W s'.h Cl := by
                          refine ⟨fun m hm => ?_, fun m hm => Nat.lt_of_lt_of_le (hcl.2.1 m hm) hadm.length_le,
                            fun m hm u hu => ?_⟩
                          · obtain ⟨r, hr, ho⟩ := hcl.1 m hm
                            have htr : roleAt (trunc s'.n hadm.1 s.W) m = some r := by simp [roleAt_trunc, hr]
                            exact ⟨r, WExt_roleAt hadm.2 htr, ho⟩
                          · rcases specKeepsClosedPublic_closed hcl hmcAt he'_pre hkcp hsp m hm u hu with hold | hin
                            · exact hcl.2.2 m hm u hold
                            · exact ModuleOwnership.DirectIn.of_inert hin
                        cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
                        | none =>
                          simp only [Bool.or_false]
                          split
                          · rename_i hadd0
                            simp only [Bool.or_eq_true] at hadd0
                            rcases hadd0 with hin | hpr
                            · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | htl
                              · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                              · exact hshift hnc x htl
                            · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                              refine ⟨fun m => Cl m ∨ Cl_ret m, fun m hm => Or.inl (hsub₀ m hm),
                                ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | htl
                              · exact hdv_ret.mono (fun _ => Or.inr)
                              · exact (hshift hnc x htl).mono (fun _ => Or.inl)
                          · exact ⟨Cl, hsub₀, hcl', hshift hnc⟩
                        | some a =>
                          dsimp only
                          split
                          · rename_i hadd0
                            simp only [Bool.or_eq_true] at hadd0
                            rcases hadd0 with (hin | hal) | hpr
                            · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | htl
                              · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
                              · exact hshift hnc x htl
                            · refine ⟨Cl, hsub₀, hcl', fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | htl
                              · rw [callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn]
                                exact hnc a (List.contains_iff_mem.mp hal)
                              · exact hshift hnc x htl
                            · obtain ⟨Cl_ret, hcl_ret, hdv_ret⟩ := hpubRet hpr
                              refine ⟨fun m => Cl m ∨ Cl_ret m, fun m hm => Or.inl (hsub₀ m hm),
                                ModuleOwnership.ClosedPublic.union hcl' hcl_ret, fun x hx => ?_⟩
                              rcases List.mem_cons.mp hx with rfl | htl
                              · exact hdv_ret.mono (fun _ => Or.inr)
                              · exact (hshift hnc x htl).mono (fun _ => Or.inl)
                          · exact ⟨Cl, hsub₀, hcl', hshift hnc⟩
                      · simp only [hkcp, Bool.false_eq_true, ↓reduceIte] at hopt; cases hopt
  have hpost : (conf.preservesPublicParams.isSome = true ∨
      (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined ≠ []) →
      ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧ ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧
        ∀ x ∈ (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined,
          ModuleOwnership.DirectIn Cl' (push v ρ x) := by
    intro hne_post
    cases hopt : noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect with
    | some ncPost =>
      have hEq : (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf forceNc effect).noConfined = ncPost := by
        simp [nodePostN, noConfinedPostN, hopt]
      rw [hEq]
      exact hpostOpt ncPost hopt
    | none =>
      rcases hne_post with hf | hne
      · have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = none := by
          simpa [pre, forceNc, hf] using hopt
        simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt'] at hpubCert
      · simp only [nodePostN, noConfinedPostN, hopt, Option.getD_none] at hne
        exact absurd rfl hne
  refine ⟨fun t pushed hmem => noConfinedAt_edge (List.all_eq_true.mp hnormOk (t, pushed) hmem) hpost,
    fun hf hret => ?_⟩
  cases hopt : noConfinedPostNOpt G images codes sums node c stepK deriv pre forceNc effect with
  | none =>
    have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = none := by
      simpa [pre, forceNc, hf] using hopt
    simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt'] at hpubCert
  | some ncPost =>
    have hopt' : noConfinedPostNOpt G images codes sums node c stepK deriv (conf.at l) true effect = some ncPost := by
      simpa [pre, forceNc, hf] using hopt
    simp only [hf, Bool.not_true, htlF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hopt', hret] at hpubCert
    obtain ⟨Cl', hsub', hcl', hall'⟩ := hpostOpt ncPost hopt
    refine ⟨Cl', hsub', hcl', fun hnr => ?_⟩
    cases hpp_eq : conf.preservesPublicParams with
    | none => rw [hpp_eq] at hnr; cases hnr
    | some p =>
      obtain ⟨np, nr⟩ := p
      rw [hpp_eq] at hnr hpubCert
      simp only [Option.map_some, Option.getD_some] at hnr
      subst hnr
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at hpubCert
      rcases hpubCert with hin | h0
      · exact ModuleOwnership.DirectIn.of_inert (inertTy_sound hin (he'.2 0 _ rfl))
      · exact hall' 0 h0

theorem checkNode_sound_noConfined_handler {n : Nat} {Cl₀ : Nat → Prop} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    NoConfinedAt Cl₀ conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    List.contains_iff_mem] at hchk
  rcases hchk.1.2.1.1.1.1.1.1.1.1.1 with hnp | htl
  · exact noConfinedAt_empty (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hnp)) hchk.1.2.1.1.2
  · exact noConfinedAt_throwOnly htl

theorem checkNode_sound_publicCells_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    PublicCellsAt conf t.label ρ W h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact publicCellsAt_empty hchk.1.2.2.1

theorem checkNode_sound_publicSpines_handler {n : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool} {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {t : Target} {ρ : Env} {W : WorldT n}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hh : node.handler = some t) :
    PublicSpinesAt conf t.label ρ W := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact publicSpinesAt_empty hchk.1.2.2.2

private theorem publicCellsVal_preserve_spine {s s' : TolerantFrames.IndexedHeap} {v : Val}
    (hadm : TolerantFrames.Admissible s s')
    (href : RefsOk s.W v)
    (hp : PublicCellsVal s.W s.h v)
    (hsp_pres : ∀ sp, (fieldsOf v).lookup arraySpineKey = some sp →
      isConfined s.W sp = false →
      ∀ ls' loc, s'.h[sp]?.bind spineEntries = some ls' → some loc ∈ ls' →
        (∃ ls, s.h[sp]?.bind spineEntries = some ls ∧ some loc ∈ ls) ∨
        (s.h.length ≤ loc ∧ isConfined s'.W loc = false)) :
    PublicCellsVal s'.W s'.h v := by
  have hlenW : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hkeep_nc : ∀ m, m < s.h.length → isConfined s.W m = false → isConfined s'.W m = false := by
    intro m hm hnc
    have htr : isConfined (trunc s'.n hadm.1 s.W) m = false := by simpa [isConfined_trunc] using hnc
    rw [WExt_isConfined hadm.2 (by simp [hlenW, hm]), htr]
  intro sp hlk
  obtain ⟨hsp_nc, hcells⟩ := hp sp hlk
  have hsp_lt : sp < s.h.length := by
    cases v with
    | objAt fs cd oid =>
      have hsr : RefOk s.W (.slot arraySpineKey sp) := href _ (by
        rw [Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r => have := roleAt_lt hro; omega
    | _ => simp [fieldsOf] at hlk
  refine ⟨hkeep_nc sp hsp_lt hsp_nc, fun ls' loc hget' hmem' => ?_⟩
  rcases hsp_pres sp hlk hsp_nc ls' loc hget' hmem' with ⟨ls, hget, hmem⟩ | ⟨_, hnc'⟩
  · have hloc_lt := (s.ok.entries_cells hget hmem).2
    exact hkeep_nc loc hloc_lt (hcells ls loc hget hmem)
  · exact hnc'

private theorem steps_writeNonSpineField_keep {n k : Nat} {W : WorldT n} {h h' : Heap}
    {f : PropKey} {va vb u : Val}
    (hf : f ≠ arraySpineKey) (hva : isVal va = true) (hvb : isVal vb = true) (hu : isVal u = true)
    (href : RefsOk W va)
    (hst : Steps k h (.writeAt f va vb) h' u) :
    (∀ sp o, roleAt W sp = some ⟨.spine .array, o⟩ → h'[sp]? = h[sp]?) ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next st rest =>
    cases st with
    | writeC1 s => exact absurd s (value_no_step hva)
    | writeC2 _ s => exact absurd s (value_no_step hvb)
    | @writeField _ _ _ _ loc _ _ _ hlk =>
      cases rest with
      | refl =>
        refine ⟨fun sp o hsp => ?_, rfl⟩
        have hne : sp ≠ loc := by
          intro heq; subst heq
          have hsr : RefOk W (.slot f sp) := href _ (by
            rw [Kinds.refs_objAt]; exact List.mem_append_left _
              (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(f, sp), lookup_mem_pair hlk, rfl⟩))
          simp only [RefOk, hsp, SlotRole] at hsr
          exact hf hsr
        exact List.getElem?_set_ne (Ne.symm hne)
      | next s2 _ => exact absurd s2 (value_no_step rfl)

private theorem steps_boundedWrite_spines {n k : Nat} {W : WorldT n} {h h' : Heap} {va vi vv u : Val}
    (hok : HeapOk n W h)
    (ha : isVal va = true) (hi : isVal vi = true) (hv : isVal vv = true) (hu : isVal u = true)
    (hhv : HeapVals h)
    (hst : Steps k h (.writeAt arraySpineKey va (.setElem (.readAt arraySpineKey va) vi vv)) h' u) :
    (∀ sp o ls' loc, sp < h.length → roleAt W sp = some ⟨.spine .array, o⟩ →
      h'[sp]?.bind spineEntries = some ls' → some loc ∈ ls' →
      (∃ ls, h[sp]?.bind spineEntries = some ls ∧ some loc ∈ ls) ∨ h.length ≤ loc) ∧
    h.length ≤ h'.length ∧ u = .nul := by
  have hnoOwnFalse : ∀ {m h0 fs desc id e}, fs.lookup arraySpineKey = none →
      Steps m h0 (.writeAt arraySpineKey (.objAt fs desc id) e) h' u → False := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ _ hst; cases hst; simp [isVal] at hu
    | succ m ih =>
      intro h0 fs desc id e hno hst
      cases hst with
      | next s r =>
        cases s with
        | writeC1 st => exact absurd st (value_no_step rfl)
        | writeC2 _ _ => exact ih hno r
        | writeField _ hlk _ => rw [hlk] at hno; cases hno
  cases hst with
  | refl => simp [isVal] at hu
  | next st1 rest1 =>
    cases st1 with
    | writeC1 s => exact absurd s (value_no_step ha)
    | writeField hval _ _ => simp [isVal] at hval
    | writeC2 _ st2 =>
      cases st2 with
      | setC2 _ s => exact absurd s (value_no_step hi)
      | setC3 _ _ s => exact absurd s (value_no_step hv)
      | setC1 st3 =>
        cases st3 with
        | readC s => exact absurd s (value_no_step ha)
        | readProto hnoOwn _ _ => exact False.elim (hnoOwnFalse hnoOwn rest1)
        | readMissing hnoOwn _ => exact False.elim (hnoOwnFalse hnoOwn rest1)
        | @readField _ _ _ _ l1 _ _ hlk1 hget1 =>
          have hlt1 : l1 < h.length := (List.getElem?_eq_some_iff.mp hget1).1
          have hw1 : isVal _ = true := hhv l1 _ hget1
          cases rest1 with
          | refl => simp [isVal] at hu
          | next st4 rest4 =>
            cases st4 with
            | writeC1 s => exact absurd s (value_no_step ha)
            | writeField hval _ _ => simp [isVal] at hval
            | writeC2 _ st5 =>
              cases st5 with
              | setC1 s => exact absurd s (value_no_step hw1)
              | setC2 _ s => exact absurd s (value_no_step hi)
              | setC3 _ _ s => exact absurd s (value_no_step hv)
              | @setPresent ls0 b0 eloc _ _ _ hel _ =>
                cases rest4 with
                | refl => simp [isVal] at hu
                | next st6 rest6 =>
                  cases st6 with
                  | writeC1 s => exact absurd s (value_no_step ha)
                  | writeC2 _ s => exact absurd s (value_no_step rfl)
                  | @writeField _ _ _ _ l2 _ _ _ hlk2 =>
                    cases rest6 with
                    | refl =>
                      rw [hlk1] at hlk2; cases hlk2
                      refine ⟨fun sp o ls' loc hsp_lt hsp_role hget' hmem' => ?_, by simp, rfl⟩
                      by_cases hsp1 : sp = l1
                      · subst hsp1
                        have hlt_s : sp < (h.set eloc vv).length := by simp [hlt1]
                        simp only [List.getElem?_set_self hlt_s, Option.bind_some, spineEntries, Option.some.injEq] at hget'
                        subst hget'
                        exact .inl ⟨ls0, by rw [hget1]; rfl, hmem'⟩
                      · rw [List.getElem?_set_ne (Ne.symm hsp1)] at hget'
                        have hne_e : sp ≠ eloc := by
                          intro heq; subst heq
                          obtain ⟨⟨oe, hre⟩, _⟩ := hok.entries_cells (by rw [hget1]; rfl) (Kinds.elemLoc_mem hel)
                          rw [hsp_role] at hre; cases hre
                        rw [List.getElem?_set_ne (Ne.symm hne_e)] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                    | next s _ => exact absurd s (value_no_step rfl)
              | @setGrow ls0 b0 idx _ _ _ _ _ =>
                cases rest4 with
                | refl => simp [isVal] at hu
                | next st6 rest6 =>
                  cases st6 with
                  | writeC1 s => exact absurd s (value_no_step ha)
                  | writeC2 _ s => exact absurd s (value_no_step rfl)
                  | @writeField _ _ _ _ l2 _ _ _ hlk2 =>
                    cases rest6 with
                    | refl =>
                      rw [hlk1] at hlk2; cases hlk2
                      refine ⟨fun sp o ls' loc hsp_lt hsp_role hget' hmem' => ?_, by simp, rfl⟩
                      by_cases hsp1 : sp = l1
                      · subst hsp1
                        have hlt_a : sp < (h ++ [vv]).length := by simp; omega
                        simp only [List.getElem?_set_self hlt_a, Option.bind_some, spineEntries, Option.some.injEq] at hget'
                        subst hget'
                        rcases mem_placeAt_cases hmem' with hold | rfl
                        · exact .inl ⟨ls0, by rw [hget1]; rfl, hold⟩
                        · exact .inr (Nat.le_refl _)
                      · rw [List.getElem?_set_ne (Ne.symm hsp1), List.getElem?_append_left hsp_lt] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                    | next s _ => exact absurd s (value_no_step rfl)

/-- Normal-exit soundness of `PublicCellsAt`. -/
theorem checkNode_sound_publicCells {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hpcells : PublicCellsAt conf l ρ s.W s.h)
    (hmcl : ModClosureAt conf l ρ s.W s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hplain_pc : (publicCellsBoundedWrite G images c node stepK deriv effect = true ∨
        plainNewPushCall G images codes sums c node stepK deriv = true ∨
        publicCellsFreshArr G images codes sums c node stepK deriv = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hpubRet_pc : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      PublicCellsAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hfreshArr_pc : publicCellsFreshArr G images codes sums c node stepK deriv = true →
      PublicCellsVal s'.W s'.h v := by
    intro hfpa
    have hpn := hplain_pc (.inr (.inr hfpa))
    have hlit : isFreshPlainArrLit c.context.length node.expression = true := by
      simp only [publicCellsFreshArr, Bool.and_eq_true] at hfpa; exact hfpa.1
    unfold isFreshPlainArrLit at hlit
    split at hlit
    · rename_i args k1 k2 pi hex
      rw [hex] at hsteps
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlit
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩, _⟩ := hlit
      have hpi_not_lt : ¬(pi < 1) := by omega
      simp only [instantiate, instantiateArgs, ↓reduceIte,
        show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
      obtain ⟨_, hfe, hfc⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi) (he.1 (pi - 1)) hval hsteps
      intro sp hlk
      have hel : HeapKnowledge.elementsOf v = some sp := by
        cases hv' : v with
        | objAt fs cd oid =>
          rw [hv'] at hlk
          simp only [fieldsOf] at hlk
          simp [HeapKnowledge.elementsOf, hlk]
        | _ => rw [hv'] at hlk; simp [fieldsOf] at hlk
      have hsp_ge : s.h.length ≤ sp := (hfe sp hel).1
      have hnc_of_ge : ∀ loc, s.h.length ≤ loc → isConfined s'.W loc = false := fun loc hge => by
        cases hrl : roleAt s'.W loc with
        | none => simp [isConfined, hrl]
        | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
      refine ⟨hnc_of_ge sp hsp_ge, fun ls loc hget hmem => ?_⟩
      have hsc : some loc ∈ spineCells s'.h v := by
        simp only [spineCells, entriesAt, hlk, hget, List.mem_append]
        exact .inl hmem
      exact hnc_of_ge loc (hfc loc hsc).1
    · cases hlit
  have hhv_s : HeapVals s.h := fun loc u hu => by
    have hlt : loc < (toList s.W).length := by
      have := (List.getElem?_eq_some_iff.mp hu).1
      have := s.ok.1.1; omega
    obtain ⟨ctr, hctr⟩ : ∃ ctr, lookup s.W loc = some ctr := ⟨(toList s.W)[loc], List.getElem?_eq_getElem hlt⟩
    obtain ⟨u', hu', hmem⟩ := s.ok.1.2 loc ctr hctr
    rw [hu] at hu'; cases hu'
    obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt s.pos)
    have hlt_p : p < s.n := by omega
    exact (s.adm.1 loc ctr hctr).2 p hlt_p (trunc p (Nat.le_of_lt hlt_p) s.W) u (hmem p hlt_p)
  have hsp_role_of : ∀ x sp, (fieldsOf (ρ x)).lookup arraySpineKey = some sp →
      sp < s.h.length ∧ ∃ o, roleAt s.W sp = some ⟨.spine .array, o⟩ := by
    intro x sp hlk
    cases hvx : ρ x with
    | objAt fs cd oid =>
      rw [hvx] at hlk
      have hsr : RefOk s.W (.slot arraySpineKey sp) := hρ_ok x _ (by
        rw [hvx, Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r =>
        rw [hro] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine fm =>
            cases fm with
            | array =>
              have hlenW : (entries s.W).length = s.h.length := by
                have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
              exact ⟨by have := roleAt_lt hro; omega, o, rfl⟩
            | view _ _ => simp [SlotRole] at hsr
          | _ => simp [SlotRole] at hsr
    | _ => rw [hvx] at hlk; simp [fieldsOf] at hlk
  have hpost : ∀ x ∈ publicCellsPostN G images codes sums node c stepK deriv pre effect,
      PublicCellsVal s'.W s'.h (push v ρ x) := by
    unfold publicCellsPostN
    by_cases hemp : pre.publicCells.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      split
      · rename_i hpr
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        simp only [Bool.or_eq_true] at hpr
        rcases hpr with hcrp | hfpa
        · exact publicCellsVal_of_publicValue (hpubRet_pc hcrp)
        · exact hfreshArr_pc hfpa
      · intro x hx; cases hx
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hkeep_all : (∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x)) →
          ∀ x ∈ pre.publicCells.map (· + 1), PublicCellsVal s'.W s'.h (push v ρ x) := by
        intro hall x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hall y hy
      by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
      · simp only [hinsp, ↓reduceIte]
        simp only [Bool.and_eq_true] at hinsp
        have hpref : s.h.IsPrefix s'.h :=
          LocalConfinement.inspect_steps_prefix hsteps (inspect_instantiate_vals hinsp.1 hinsp.2 hval_lt) hhv_s
        have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
          publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
            have hlt := (hsp_role_of x sp hlk).1
            rw [(LocalConfinement.prefix_keep hpref).2 sp hlt] at hget'
            exact .inl ⟨ls', hget', hmem'⟩
        by_cases hnul : (isNullishTerm node.expression || publicCellsFreshArr G images codes sums c node stepK deriv) = true
        · simp only [hnul, ↓reduceIte]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · simp only [Bool.or_eq_true] at hnul
            rcases hnul with hnul' | hfpa
            · cases hex : node.expression <;> rw [hex] at hnul' <;> simp [isNullishTerm] at hnul'
              all_goals
                rw [hex] at hsteps; simp only [instantiate] at hsteps
                have hveq : v = .nul ∨ v = .undef := by
                  first | exact .inl (PromiseCalls.steps_value rfl hsteps) | exact .inr (PromiseCalls.steps_value rfl hsteps)
                intro sp hlk
                rcases hveq with rfl | rfl <;> simp [push, fieldsOf] at hlk
            · simpa [push] using hfreshArr_pc hfpa
          · exact hkeep_all hall x htl
        · simp only [hnul, Bool.false_eq_true, ↓reduceIte]
          cases hex : node.expression with
          | var i =>
            simp only
            split
            · rename_i hi_ok
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hi_ok
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · rw [hex] at hsteps; simp only [instantiate, Nat.sub_zero] at hsteps
                have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hi_ok.1) hsteps
                simpa [push, hveq] using hall i hi_ok.2
              · exact hkeep_all hall x htl
            · exact hkeep_all hall
          | _ => exact hkeep_all hall
      · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hwf : publicCellsWriteField c.context.length node.expression = true
        · simp only [hwf, ↓reduceIte]
          cases hex : node.expression with
          | writeAt f lhs rhs =>
            cases lhs with
            | var ia =>
              rw [hex] at hwf hsteps
              simp only [publicCellsWriteField, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hwf
              obtain ⟨⟨⟨hf_ne, hia⟩, hpb⟩, hscb⟩ := hwf
              have hvb : isVal (instantiate 0 ρ rhs) = true := by
                cases rhs with
                | var ib =>
                  simp only [checkScope, decide_eq_true_eq] at hscb
                  simpa [instantiate] using hval_lt ib hscb
                | undef | nul | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                | _ => simp [ProgramTyping.isPlainValTerm] at hpb
              simp only [instantiate, Nat.sub_zero] at hsteps
              obtain ⟨hkeep_sp, rfl⟩ := steps_writeNonSpineField_keep hf_ne (hval_lt ia hia) hvb hval (hρ_ok ia) hsteps
              have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
                publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
                  obtain ⟨_, o, hro⟩ := hsp_role_of x sp hlk
                  rw [hkeep_sp sp o hro] at hget'
                  exact .inl ⟨ls', hget', hmem'⟩
              exact hkeep_all hall
            | _ => rw [hex] at hwf; simp [publicCellsWriteField] at hwf
          | _ => rw [hex] at hwf; simp [publicCellsWriteField] at hwf
        · simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          by_cases hbw : publicCellsBoundedWrite G images c node stepK deriv effect = true
          · simp only [hbw, ↓reduceIte]
            have hpn := hplain_pc (.inl hbw)
            cases heff : effect with
            | none => rw [heff] at hbw; simp [publicCellsBoundedWrite] at hbw
            | some ef =>
              cases ef with
              | boundedWrite ia ii iv sub =>
                rw [heff] at hbw
                simp only [publicCellsBoundedWrite, Bool.and_eq_true, decide_eq_true_eq] at hbw
                obtain ⟨_, ⟨⟨hia, hiv⟩, hbwc⟩⟩ := hbw
                have hbwc' := hbwc
                simp only [IndexWrites.boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbwc'
                have hex_eq := IndexWrites.boundedSlots_eq hbwc'.1.1.1.1
                have hii : ii < c.context.length := hbwc'.1.1.1.2
                rw [hex_eq] at hsteps
                simp only [instantiate, Nat.sub_zero] at hsteps
                obtain ⟨hsp_bw, _, rfl⟩ := steps_boundedWrite_spines s.ok (hval_lt ia hia) (hval_lt ii hii) (hval_lt iv hiv) hval hhv_s hsteps
                have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := fun x hx =>
                  publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun sp hlk _ ls' loc hget' hmem' => by
                    obtain ⟨hlt, o, hro⟩ := hsp_role_of x sp hlk
                    rcases hsp_bw sp o ls' loc hlt hro hget' hmem' with hold | hge
                    · exact .inl hold
                    · right
                      refine ⟨hge, ?_⟩
                      cases hrl : roleAt s'.W loc with
                      | none => simp [isConfined, hrl]
                      | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
                exact hkeep_all hall
              | _ => rw [heff] at hbw; simp [publicCellsBoundedWrite] at hbw
          · simp only [hbw, Bool.false_eq_true, ↓reduceIte]
            by_cases hpush_c : plainNewPushCall G images codes sums c node stepK deriv = true
            · simp only [hpush_c, ↓reduceIte]
              have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := by
                have hpn := hplain_pc (.inr (.inl hpush_c))
                cases k with
                | zero =>
                  have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
                  exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 _ _ ls' loc hget' hmem' =>
                    .inl ⟨ls', by rwa [← hheq], hmem'⟩
                | succ k' =>
                  have hfr_ex : ∃ fr, callNormalFrame G images codes sums c node stepK deriv = some fr ∧
                      frameSpinesExtendOnly fr = true := by
                    simp only [plainNewPushCall, Bool.and_eq_true] at hpush_c
                    cases hd : deriv with
                    | none => rw [hd] at hpush_c; simp at hpush_c
                    | some d =>
                      simp only [hd] at hpush_c
                      cases hse : ExpressionEffects.selectedEffect d with
                      | none => simp only [hse] at hpush_c; simp at hpush_c
                      | some eff =>
                        simp only [hse, Bool.and_eq_true] at hpush_c
                        refine ⟨PromiseCalls.callerFrame eff node.expression, ?_, hpush_c.2.2.2⟩
                        simp [callNormalFrame, hse, hpush_c.2.1.1.1.2, hpush_c.2.1.1.2]
                  obtain ⟨fr, hcf, hfext⟩ := hfr_ex
                  have hpost_fr := callNormalFrame_sound hcf hcodes hsums he hkS hval href hsteps hkn
                  simp only [frameSpinesExtendOnly, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hfext
                  exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 hlk _ ls' loc hget' hmem' => by
                    obtain ⟨hlt, o, hro⟩ := hsp_role_of x s0 hlk
                    obtain ⟨u0, hu0, hsh0⟩ := s.ok.2 s0 _ hro
                    obtain ⟨ls0, rfl⟩ := hsh0.1
                    obtain ⟨u', hu', hal⟩ := hpost_fr.2 s0 (.arr ls0) hu0
                    rw [hu'] at hget'
                    simp only [Option.bind_some] at hget'
                    rcases hal with rfl | ⟨⟨r', d'⟩, hfr_m, hrm', hch⟩
                    · simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                      exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                    · rcases hfext (r', d') hfr_m with (rfl | rfl) | hemp_k
                      · simp only [Change.Holds] at hch; subst hch
                        simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                        exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                      · rcases hch with rfl | hsc | ⟨ls1, more, heq1, rfl, hmore, _⟩
                        · simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                          exact .inl ⟨ls0, by rw [hu0]; rfl, hmem'⟩
                        · exact absurd hsc.2.1 (by simp [isArr])
                        · cases heq1
                          simp only [spineEntries, Option.some.injEq] at hget'; subst hget'
                          rcases List.mem_append.mp hmem' with hold | hnew
                          · exact .inl ⟨ls0, by rw [hu0]; rfl, hold⟩
                          · have hge := hmore loc hnew
                            right
                            refine ⟨hge, ?_⟩
                            cases hrl : roleAt s'.W loc with
                            | none => simp [isConfined, hrl]
                            | some ro => simp [isConfined, hrl, hpn loc hge ro hrl]
                      · obtain ⟨ro', hro', hcont⟩ := Region.bound_sound s.ok hρ_ok r' hlt hrm'
                        rw [hro] at hro'; cases hro'
                        simp [KindSet.isEmpty, KindSet.inter, Footprints.KindSet.arraySpine,
                          KindSet.contains, Role.kind, BaseRole.kind] at hemp_k hcont
                        rw [hcont] at hemp_k; cases hemp_k
              split
              · rename_i hpr
                intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                · exact hkeep_all hall x htl
              · exact hkeep_all hall
            · simp only [hpush_c, Bool.false_eq_true, ↓reduceIte]
              by_cases hsp_c : (modCallSpecWith G images codes sums c node stepK deriv pre).any specKeepsPublicSpines = true
              · simp only [hsp_c, ↓reduceIte]
                have hall : ∀ x ∈ pre.publicCells, PublicCellsVal s'.W s'.h (ρ x) := by
                  cases k with
                  | zero =>
                    have hheq : s'.h = s.h := by generalize hh' : s'.h = h' at hsteps; cases hsteps; rfl
                    exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 _ _ ls' loc hget' hmem' =>
                      .inl ⟨ls', by rwa [← hheq], hmem'⟩
                  | succ k' =>
                    cases hms : modCallSpecWith G images codes sums c node stepK deriv pre with
                    | none => rw [hms] at hsp_c; simp at hsp_c
                    | some sp =>
                      rw [hms] at hsp_c
                      simp only [Option.any_some] at hsp_c
                      obtain ⟨hwf_sp, hsp_holds⟩ := modCallSpecWith_sound hms hcodes hsums he hkS hmcl hval href hsteps hkn
                      exact fun x hx => publicCellsVal_preserve_spine hadm (hρ_ok x) (hpcells x hx) fun s0 hlk hnc ls' loc hget' hmem' => by
                        obtain ⟨hlt, o, hro⟩ := hsp_role_of x s0 hlk
                        obtain ⟨u0, hu0, hsh0⟩ := s.ok.2 s0 _ hro
                        have harr_mem : (Region.cls .arrays).mem ρ s.h s0 = true := by
                          simp only [Region.mem, hu0]
                          obtain ⟨ls0, rfl⟩ := hsh0.1
                          rfl
                        have hbnd : sp.bnd (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0 = .keep := by
                          simp only [specKeepsPublicSpines, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hsp_c
                          obtain ⟨hdflt, hentries⟩ := hsp_c
                          have hall_k : ∀ c' ∈ sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0, c' = .keep := by
                            intro c' hc'
                            simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
                            obtain ⟨⟨R', c''⟩, ⟨hm', hrm'⟩, rfl⟩ := hc'
                            rcases hentries (R', c'') hm' with ((rfl | rfl) | rfl) | hdisj
                            · rfl
                            · simp only [CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hrm'
                              cases hrm'
                            · simp only [CallEffects.EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isFieldLoc, hro] at hrm'
                              cases hrm'
                            · have hwf' : R'.wf = true := List.all_eq_true.mp hwf_sp (R', c'') hm'
                              exact False.elim (CallEffects.EffectRegion.disjointBase_sound s.ok hρ_ok hρ_ok
                                (CallEffects.WorldPreds.fieldOk_ofWorld s.W) hwf' hdisj hlt harr_mem hrm')
                          unfold CallEffects.EffectSpec.bnd
                          cases hcs : sp.cov (CallEffects.WorldPreds.ofWorld s.W) ρ s.h s0 with
                          | nil => exact hdflt
                          | cons c1 cs1 =>
                            dsimp only
                            exact hall_k _ (by rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp))
                        obtain ⟨u', hu', hch⟩ := hsp_holds.2 s0 u0 hu0
                        rw [hbnd] at hch
                        have heq_u : s'.h[s0]? = s.h[s0]? := by rw [hu', hu0, hch]
                        rw [heq_u] at hget'
                        exact .inl ⟨ls', hget', hmem'⟩
                split
                · rename_i hpr
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                  · exact hkeep_all hall x htl
                · exact hkeep_all hall
              · simp only [hsp_c, Bool.false_eq_true, ↓reduceIte]
                split
                · rename_i hpr
                  intro x hx; simp only [List.mem_singleton] at hx; subst hx
                  exact publicCellsVal_of_publicValue (hpubRet_pc hpr)
                · intro x hx; cases hx
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  exact publicCellsAt_edge hedge hpost

private theorem publicSpinesVal_preserve {s s' : TolerantFrames.IndexedHeap} {v : Val}
    (hadm : TolerantFrames.Admissible s s') (href : RefsOk s.W v)
    (hp : PublicSpinesVal s.W v) : PublicSpinesVal s'.W v := by
  have hlenW : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  intro sp hlk
  have hsp_nc := hp sp hlk
  have hsp_lt : sp < s.h.length := by
    cases v with
    | objAt fs cd oid =>
      have hsr : RefOk s.W (.slot arraySpineKey sp) := href _ (by
        rw [Kinds.refs_objAt]; exact List.mem_append_left _
          (by simp only [objRefs, List.mem_cons, List.mem_map]; exact .inr ⟨(arraySpineKey, sp), lookup_mem_pair hlk, rfl⟩))
      simp only [RefOk] at hsr
      cases hro : roleAt s.W sp with
      | none => rw [hro] at hsr; cases hsr
      | some r => have := roleAt_lt hro; omega
    | _ => simp [fieldsOf] at hlk
  have htr : isConfined (trunc s'.n hadm.1 s.W) sp = false := by simpa [isConfined_trunc] using hsp_nc
  rw [WExt_isConfined hadm.2 (by simp [hlenW, hsp_lt]), htr]

/-- Normal-exit soundness of `PublicSpinesAt`. -/
theorem checkNode_sound_publicSpines {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {effect : Option (HeapExpressionRules.StepEvidence ι)}
    {ρ : Env} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf effect = true)
    (hadm : TolerantFrames.Admissible s s')
    (he : EnvOk G c.context ρ s.n s.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hpspines : PublicSpinesAt conf l ρ s.W)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hplain_pc : (publicCellsBoundedWrite G images c node stepK deriv effect = true ∨
        plainNewPushCall G images codes sums c node stepK deriv = true ∨
        publicCellsFreshArr G images codes sums c node stepK deriv = true) →
      ProgramTyping.PlainNew s.h.length s'.W)
    (hpubRet_pc : callReturnsPublic G images codes sums c node stepK deriv = true →
      ModuleOwnership.PublicValue s'.W s'.h v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      PublicSpinesAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hnormOk⟩, _⟩, _⟩ := hchk
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi => by
    obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨c.context[i], List.getElem?_eq_getElem hi⟩
    exact (meaning_value (he.2 i A hA)).1
  have hkeep_all : ∀ x ∈ pre.publicSpines.map (· + 1), PublicSpinesVal s'.W (push v ρ x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact publicSpinesVal_preserve hadm (hρ_ok y) (hpspines y hy)
  have hfreshArr_ps : publicCellsFreshArr G images codes sums c node stepK deriv = true →
      PublicSpinesVal s'.W v := by
    intro hfpa
    have hpn := hplain_pc (.inr (.inr hfpa))
    have hlit : isFreshPlainArrLit c.context.length node.expression = true := by
      simp only [publicCellsFreshArr, Bool.and_eq_true] at hfpa; exact hfpa.1
    unfold isFreshPlainArrLit at hlit
    split at hlit
    · rename_i args k1 k2 pi hex
      rw [hex] at hsteps
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlit
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩, _⟩ := hlit
      have hpi_not_lt : ¬(pi < 1) := by omega
      simp only [instantiate, instantiateArgs, ↓reduceIte,
        show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
      obtain ⟨_, hfe, _⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi) (he.1 (pi - 1)) hval hsteps
      intro sp hlk
      have hel : HeapKnowledge.elementsOf v = some sp := by
        cases hv' : v with
        | objAt fs cd oid =>
          rw [hv'] at hlk; simp only [fieldsOf] at hlk; simp [HeapKnowledge.elementsOf, hlk]
        | _ => rw [hv'] at hlk; simp [fieldsOf] at hlk
      have hsp_ge : s.h.length ≤ sp := (hfe sp hel).1
      cases hrl : roleAt s'.W sp with
      | none => simp [isConfined, hrl]
      | some ro => simp [isConfined, hrl, hpn sp hsp_ge ro hrl]
    · cases hlit
  have hpost : ∀ x ∈ (nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf conf.preservesPublicParams.isSome effect conf.flatPriv).publicSpines,
      PublicSpinesVal s'.W (push v ρ x) := by
    intro x hx
    simp only [nodePostN, publicSpinesPostN] at hx
    have hmem_if : ∀ (b : Bool), x ∈ (if b = true then 0 :: pre.publicSpines.map (· + 1) else pre.publicSpines.map (· + 1)) →
        (b = true ∧ x = 0) ∨ x ∈ pre.publicSpines.map (· + 1) := by
      intro b hb; cases b <;> simpa using hb
    rcases hmem_if _ hx with ⟨hadd0, rfl⟩ | htl
    · simp only [push]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hadd0
      rcases hadd0 with (hpr | hfa) | ⟨⟨_, _⟩, hnul | hvar⟩
      · exact publicSpinesVal_of_publicCells (publicCellsVal_of_publicValue (hpubRet_pc hpr))
      · exact hfreshArr_ps hfa
      · cases hex : node.expression with
        | nul =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => intro s0 hs0; simp [fieldsOf] at hs0
          | next st _ => exact absurd st (value_no_step rfl)
        | undef =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => intro s0 hs0; simp [fieldsOf] at hs0
          | next st _ => exact absurd st (value_no_step rfl)
        | _ => rw [hex] at hnul; simp [isNullishTerm] at hnul
      · cases hex : node.expression with
        | var i =>
          rw [hex] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          generalize hh' : s'.h = h' at hsteps
          cases hsteps with
          | refl => exact publicSpinesVal_preserve hadm (hρ_ok i) (hpspines i hvar.2)
          | next st _ => exact absurd st (value_no_step (hval_lt i hvar.1))
        | _ => rw [hex] at hvar; simp at hvar
    · exact hkeep_all x htl
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  exact publicSpinesAt_edge hedge hpost

end Check


end Verification.LocalConfinement
