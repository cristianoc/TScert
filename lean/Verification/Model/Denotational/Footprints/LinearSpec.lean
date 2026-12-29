module

public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-! # Linear certificates over the integers

The entailment steps of the linear atoms (RFC #115 §4.2): a linear atom
`Σ cᵢ·xᵢ ≤ d` over integer variables, a disequality `Σ cᵢ·xᵢ ≠ d`, and two
step forms, each concluding one atom from atoms already held:

- **combination**: natural multipliers `λⱼ` over premises `aⱼ·x ≤ bⱼ` and a
  divisor `g ≥ 1` give `c·x ≤ d` where `Σⱼ λⱼ·aⱼ = g·c` as linear forms and
  `⌊(Σⱼ λⱼ·bⱼ) / g⌋ ≤ d`; with `g = 1` a nonnegative combination, with
  `g > 1` one rounding, valid because `c·x` is an integer;
- **disequality**: `c·x ≤ d` and `c·x ≠ d` give `c·x ≤ d - 1`.

Steps chain: each conclusion is a premise of later steps. `check_sound`
states that every fact an accepted certificate concludes holds of every
integer valuation meeting the facts it starts from. The steps are
incomplete for integer arithmetic: an implication no chain derives is
refused. -/
namespace Verification.Linear
/-! The variables of a fact are of any type `V` with a decidable equality and
a decidable order, which `normalize` sorts by. -/
variable {V W : Type}


/-- `List.eraseDups` by a hash set of the elements kept: each element once, at
its first occurrence, in time linear in the list (`dedupHash_eq`). -/
def dedupHash {α : Type} [BEq α] [Hashable α] (l : List α) : List α := go l {} []
where
  go : List α → Std.HashSet α → List α → List α
  | [], _, acc => acc.reverse
  | a :: l, s, acc => if s.contains a then go l s acc else go l (s.insert a) (a :: acc)

theorem dedupHash_go {α : Type} [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (l : List α) (s : Std.HashSet α) (acc : List α), (∀ x, s.contains x = acc.any (x == ·)) →
      dedupHash.go l s acc = List.eraseDupsBy.loop (· == ·) l acc := by
  intro l
  induction l with
  | nil => intro s acc _; rfl
  | cons a l ih =>
    intro s acc hs
    simp only [dedupHash.go, List.eraseDupsBy.loop, hs a]
    cases acc.any (a == ·)
    · simp only [Bool.false_eq_true, ite_false]
      refine ih _ _ fun x => ?_
      rw [Std.HashSet.contains_insert, hs x]
      simp only [List.any_cons]
      cases hx : x == a
      · have hne : (a == x) = false := by
          rw [beq_eq_false_iff_ne] at hx ⊢; exact fun h => hx h.symm
        simp [hne]
      · simp_all
    · simp only [ite_true]
      exact ih _ _ hs

/-- **Hash deduplication is `eraseDups`.** -/
theorem dedupHash_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (l : List α) : dedupHash l = l.eraseDups :=
  dedupHash_go l {} [] fun x => by simp

/-- A linear form: coefficients by variable. Two forms with the same value at
every valuation may differ as lists; `normalize` gives one representative. -/
abbrev Form (V : Type) := List (V × Int)

/-- A form's value at an integer valuation. -/
def Form.eval (v : V → Int) : Form V → Int
  | [] => 0
  | (x, c) :: t => c * v x + Form.eval v t

theorem Form.eval_append (v : V → Int) (s t : Form V) : Form.eval v (s ++ t) = Form.eval v s + Form.eval v t := by
  induction s with
  | nil => simp [Form.eval]
  | cons p s ih => obtain ⟨x, c⟩ := p; simp only [List.cons_append, Form.eval, ih]; omega

/-- A form scaled by an integer. -/
def Form.scale (k : Int) (f : Form V) : Form V := f.map fun (x, c) => (x, k * c)

theorem Form.eval_scale (v : V → Int) (k : Int) (f : Form V) : Form.eval v (f.scale k) = k * Form.eval v f := by
  induction f with
  | nil => simp [Form.scale, Form.eval]
  | cons p f ih =>
    obtain ⟨x, c⟩ := p
    simp only [Form.scale, List.map_cons, Form.eval] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

/-- Adds `c` to the coefficient of `x` in a form sorted by variable, keeping
it sorted and free of zero coefficients. -/
def insertTerm [DecidableEq V] [LT V] [DecidableRel (α := V) (· < ·)] (x : V) (c : Int) : Form V → Form V
  | [] => if c = 0 then [] else [(x, c)]
  | (y, d) :: t =>
    if x < y then (if c = 0 then (y, d) :: t else (x, c) :: (y, d) :: t)
    else if x = y then (if c + d = 0 then t else (y, c + d) :: t)
    else (y, d) :: insertTerm x c t

theorem eval_insertTerm [DecidableEq V] [LT V] [DecidableRel (α := V) (· < ·)] (v : V → Int) (x : V) (c : Int) (f : Form V) :
    Form.eval v (insertTerm x c f) = c * v x + Form.eval v f := by
  induction f with
  | nil => simp only [insertTerm]; split <;> simp_all [Form.eval]
  | cons p f ih =>
    obtain ⟨y, d⟩ := p
    simp only [insertTerm]
    split
    · split <;> simp_all [Form.eval]
    · split
      · rename_i hxy; subst hxy
        split
        · rename_i h0; simp only [Form.eval]
          have : c * v x + d * v x = 0 := by rw [← Int.add_mul, h0, Int.zero_mul]
          omega
        · simp only [Form.eval, Int.add_mul]; omega
      · simp only [Form.eval, ih]; omega

/-- The normal form: sorted by variable, one coefficient each, none zero. -/
def normalize [DecidableEq V] [LT V] [DecidableRel (α := V) (· < ·)] (f : Form V) : Form V := f.foldr (fun (x, c) acc => insertTerm x c acc) []

theorem eval_normalize [DecidableEq V] [LT V] [DecidableRel (α := V) (· < ·)] (v : V → Int) (f : Form V) : Form.eval v (normalize f) = Form.eval v f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨x, c⟩ := p
    simp only [normalize, List.foldr_cons] at ih ⊢
    rw [eval_insertTerm, ih]; rfl

/-! ## Facts -/

/-- A linear fact over integer variables: `form ≤ bound`, or `form ≠ bound`. -/
inductive Fact (V : Type) where
  | le (form : Form V) (bound : Int)
  | ne (form : Form V) (bound : Int)
  deriving DecidableEq, Repr, Hashable

def Fact.Holds (v : V → Int) : Fact V → Prop
  | .le f d => Form.eval v f ≤ d
  | .ne f d => Form.eval v f ≠ d

/-- The variables a fact names. -/
def Fact.vars : Fact V → List V
  | .le f _ | .ne f _ => f.map (·.1)

theorem Form.eval_congr {v v' : V → Int} {f : Form V} (h : ∀ x ∈ f.map (·.1), v x = v' x) :
    Form.eval v f = Form.eval v' f := by
  induction f with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨x, c⟩ := p
    simp only [List.map_cons, List.mem_cons] at h
    simp only [Form.eval, h x (.inl rfl), ih (fun y hy => h y (.inr hy))]

/-- A fact reads its variables alone. -/
theorem Fact.holds_congr {v v' : V → Int} {F : Fact V} (h : ∀ x ∈ F.vars, v x = v' x) :
    F.Holds v ↔ F.Holds v' := by
  cases F <;> simp only [Fact.Holds, Fact.vars] at h ⊢ <;> rw [Form.eval_congr h]


/-! ## Renaming -/

/-- A form with each variable renamed by a partial map, where it maps every one. -/
def Form.mapVars (f : V → Option W) : Form V → Option (Form W)
  | [] => some []
  | (x, c) :: t => do
    let y ← f x
    let t' ← Form.mapVars f t
    pure ((y, c) :: t')

theorem Form.eval_mapVars {f : V → Option W} {v : V → Int} {v' : W → Int} :
    ∀ {F : Form V} {F' : Form W}, Form.mapVars f F = some F' → (∀ x ∈ F.map (·.1), ∀ y, f x = some y → v' y = v x) →
      Form.eval v' F' = Form.eval v F := by
  intro F
  induction F with
  | nil => intro F' h _; simp only [Form.mapVars, Option.some.injEq] at h; subst h; rfl
  | cons p t ih =>
    intro F' h hv
    obtain ⟨x, c⟩ := p
    simp only [Form.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, t', ht, rfl⟩ := h
    simp only [Form.eval]
    rw [ih ht (fun x hx y hy => hv x (by simp [hx]) y hy), hv x (by simp) y hy]

theorem Form.mapVars_vars {f : V → Option W} :
    ∀ {F : Form V} {F' : Form W}, Form.mapVars f F = some F' → ∀ y ∈ F'.map (·.1), ∃ x ∈ F.map (·.1), f x = some y := by
  intro F
  induction F with
  | nil => intro F' h; simp only [Form.mapVars, Option.some.injEq] at h; subst h; simp
  | cons p t ih =>
    intro F' h y hy
    obtain ⟨x, c⟩ := p
    simp only [Form.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y', hy', t', ht, rfl⟩ := h
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨x, by simp, hy'⟩
    · obtain ⟨x', hx', hf⟩ := ih ht y hy
      exact ⟨x', by simp [hx'], hf⟩

theorem Form.mapVars_vars_fwd {f : V → Option W} :
    ∀ {F : Form V} {F' : Form W}, Form.mapVars f F = some F' → ∀ x ∈ F.map (·.1), ∃ y ∈ F'.map (·.1), f x = some y := by
  intro F
  induction F with
  | nil => intro F' _ x hx; simp at hx
  | cons p t ih =>
    intro F' h x hx
    obtain ⟨x0, c⟩ := p
    simp only [Form.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y', hy', t', ht, rfl⟩ := h
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨y', by simp, hy'⟩
    · obtain ⟨y, hy, hf⟩ := ih ht x hx
      exact ⟨y, by simp [hy], hf⟩

theorem Form.mapVars_some (f : V → W) : ∀ F : Form V, ∃ F', Form.mapVars (some ∘ f) F = some F'
  | [] => ⟨[], rfl⟩
  | (x, c) :: t => by
    obtain ⟨t', ht⟩ := Form.mapVars_some f t
    exact ⟨(f x, c) :: t', by simp [Form.mapVars, ht]⟩

def Fact.mapVars (f : V → Option W) : Fact V → Option (Fact W)
  | .le F d => (Form.mapVars f F).map (.le · d)
  | .ne F d => (Form.mapVars f F).map (.ne · d)

theorem Fact.holds_mapVars {f : V → Option W} {v : V → Int} {v' : W → Int} {F : Fact V} {F' : Fact W}
    (h : F.mapVars f = some F') (hv : ∀ x ∈ F.vars, ∀ y, f x = some y → v' y = v x) :
    F'.Holds v' ↔ F.Holds v := by
  cases F with
  | le G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    simp only [Fact.Holds, Form.eval_mapVars hG hv]
  | ne G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    simp only [Fact.Holds, Form.eval_mapVars hG hv]

theorem Fact.mapVars_vars_fwd {f : V → Option W} {F : Fact V} {F' : Fact W} (h : F.mapVars f = some F') :
    ∀ x ∈ F.vars, ∃ y ∈ F'.vars, f x = some y := by
  cases F with
  | le G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    exact Form.mapVars_vars_fwd hG
  | ne G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    exact Form.mapVars_vars_fwd hG

theorem Fact.mapVars_some (f : V → W) (F : Fact V) : ∃ F', F.mapVars (some ∘ f) = some F' := by
  cases F with
  | le G d => obtain ⟨G', h⟩ := Form.mapVars_some f G; exact ⟨.le G' d, by simp [Fact.mapVars, h]⟩
  | ne G d => obtain ⟨G', h⟩ := Form.mapVars_some f G; exact ⟨.ne G' d, by simp [Fact.mapVars, h]⟩

theorem Fact.mapVars_vars {f : V → Option W} {F : Fact V} {F' : Fact W} (h : F.mapVars f = some F') :
    ∀ y ∈ F'.vars, ∃ x ∈ F.vars, f x = some y := by
  cases F with
  | le G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    exact Form.mapVars_vars hG
  | ne G d =>
    simp only [Fact.mapVars, Option.map_eq_some_iff] at h
    obtain ⟨G', hG, rfl⟩ := h
    exact Form.mapVars_vars hG


end Verification.Linear
