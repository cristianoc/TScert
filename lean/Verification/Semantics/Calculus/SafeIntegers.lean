module

public import Verification.Semantics.Calculus.IndexNumbers
meta import Verification.Semantics.Calculus.IndexNumbers

@[expose] public section

/-! # Safe integers against the float model

The safe-integer fact of the numeric foundation (TScert #104, decision N):
a double denotes a **safe integer** `i`, `|i| ≤ 2^53 - 1`, where its bits are
those of `i`'s magnitude (`bitsOfNat`), with the sign bit set for a negative
`i`; both zeros denote `0`. Proved against Lean's logical float model
(`Float.Model`): where two doubles denote safe integers `i` and `j` and the
mathematical result is a safe integer, `+`, `-` and `*` compute it exactly
(`add_safe`, `sub_safe`, `mul_safe`), and the order of the doubles is the
order of the integers (`doubleOrder_safe`). -/
namespace Verification.SafeIntegers
open Float.Model Float.Model.UnpackedFloat Verification.IndexNumbers

/-! ## The fact -/

/-- The double `x` denotes the safe integer `i`: `|i| < 2^53`, and `x`'s bits
are the bits of `|i|`, its sign bit set where `i ≤ 0` admits it (so `-0`
denotes `0`). -/
def SafeInt (x : UInt64) (i : Int) : Prop :=
  i.natAbs < 2 ^ 53 ∧
    ((0 ≤ i ∧ x.toNat = (bitsOfNat i.natAbs).toNat) ∨ (i ≤ 0 ∧ x.toNat = (bitsOfNat i.natAbs).toNat + 2 ^ 63))

/-- The magnitude a double's bits would denote as a safe integer: the
quotient of its normal mantissa by the weight of its fractional bits, `0` for
a zero. -/
def magnitudeOfBits (x : UInt64) : Nat :=
  let mag := x.toNat % 2 ^ 63
  if mag = 0 then 0 else (mag % 2 ^ 52 + 2 ^ 52) / 2 ^ (1075 - mag / 2 ^ 52)

/-- The safe integer a double denotes, decided from its bits: the candidate
magnitude, kept where encoding it again gives the bits. -/
def safeIntOfBits (x : UInt64) : Option Int :=
  let n := magnitudeOfBits x
  let neg := decide (2 ^ 63 ≤ x.toNat)
  if n < 2 ^ 53 ∧ x.toNat = (bitsOfNat n).toNat + (if neg then 2 ^ 63 else 0) then
    some (if neg then -(n : Int) else n)
  else none

/-! ## The bits of a natural below `2^53` -/

theorem bitsOfNat_lt {L : Nat} (hL : L < 2 ^ 53) : (bitsOfNat L).toNat < 2 ^ 63 := by
  rcases Nat.eq_zero_or_pos L with rfl | h0
  · show (encodeBits 0 1075).toNat < _
    decide
  · obtain ⟨ht, -, hhi, hlen⟩ := bitsOfNat_toNat h0 hL
    rw [ht]
    have : (1022 + (L.log2 + 1)) * 2 ^ 52 ≤ 1075 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega

theorem bitsOfNat_zero : (bitsOfNat 0).toNat = 0 := by decide

/-- The canonical unpacked form of a positive natural below `2^53`: its
mantissa shifted to 53 bits, at the matching exponent. -/
theorem canon_pos {N : Nat} (h0 : 0 < N) (_hN : N < 2 ^ 53) : 0 < N * 2 ^ (52 - N.log2) :=
  Nat.mul_pos h0 (Nat.two_pow_pos _)

theorem log2_lt53 {N : Nat} (h0 : 0 < N) (hN : N < 2 ^ 53) : N.log2 < 53 :=
  (Nat.log2_lt (by omega)).mpr hN

theorem log2_mul_pow {m : Nat} (hm : 0 < m) (a : Nat) : (m * 2 ^ a).log2 = m.log2 + a := by
  apply (Nat.log2_eq_iff (Nat.mul_ne_zero (by omega) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)))).mpr
  have h1 : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have h2 : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show m.log2 + a + 1 = (m.log2 + 1) + a by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)

/-! ## Exact rounding -/

theorem shiftRight_zero (em : ExtendedMantissa) : em >>> (0 : Nat) = em := rfl

theorem shiftRight_succ (em : ExtendedMantissa) (d : Nat) :
    em >>> (d + 1) = (em >>> d).shiftRightOne := rfl

/-- Shifting out zero bits is exact. -/
theorem shiftRight_exact (q d : Nat) :
    (⟨q * 2 ^ d, false, false⟩ : ExtendedMantissa) >>> d = ⟨q, false, false⟩ := by
  induction d generalizing q with
  | zero => simp [shiftRight_zero]
  | succ d ih =>
    rw [shiftRight_succ, show q * 2 ^ (d + 1) = (q * 2) * 2 ^ d by rw [Nat.pow_succ]; ac_rfl, ih]
    simp [ExtendedMantissa.shiftRightOne]

theorem total_eq {m N : Nat} {e : Int} (hm : 0 < m) (hN0 : 0 < N)
    (hv : m * 2 ^ e.toNat = N * 2 ^ (-e).toNat) : (m.log2 : Int) + e = N.log2 := by
  have := congrArg Nat.log2 hv
  rw [log2_mul_pow hm, log2_mul_pow hN0] at this
  omega

/-- Rounding a 53-bit mantissa, given with `d` zero bits below it, at an
exponent no smaller than the least is exact. -/
theorem roundWithAccuracy_exact (s : Sign) {M d : Nat} {E e : Int} (hM : 0 < M) (hMl : M.log2 = 52)
    (hE : -1074 ≤ E) (hed : e + d = E) :
    roundWithAccuracy .binary64 s (M * 2 ^ d) e .exact = .finite s M E hM := by
  have h1 : totalExponent (M * 2 ^ d) e = E + 53 := by
    simp only [totalExponent]; rw [log2_mul_pow hM, hMl]; omega
  have h2 : Format.targetExponent .binary64 (E + 53) = E := by
    simp only [Format.targetExponent, Format.mantissaBits, Format.minExponent]; omega
  have h3 : (E - e).toNat = d := by omega
  have h5 : totalExponent M E = E + 53 := by simp only [totalExponent, hMl]; omega
  have h6 : e + ((d : Nat) : Int) = E := hed
  have hr : ExtendedMantissa.roundedMantissa ⟨M, false, false⟩ = M := rfl
  have h0 : ExtendedMantissa.ofMantissaAndAccuracy (M * 2 ^ d) .exact = ⟨M * 2 ^ d, false, false⟩ := rfl
  have h0' : ExtendedMantissa.ofMantissaAndAccuracy M .exact = ⟨M, false, false⟩ := rfl
  simp only [roundWithAccuracy, shiftToTargetExponent, shiftToExponent, h1, h2, h3, h0, shiftRight_exact,
    hr, h6, h5, h0', Int.sub_self, Int.toNat_zero, shiftRight_zero, Int.natCast_zero, Int.add_zero]
  rw [dite_eq_right (by omega)]

theorem canon_log2 {N : Nat} (h0 : 0 < N) (hN : N < 2 ^ 53) : (N * 2 ^ (52 - N.log2)).log2 = 52 := by
  rw [log2_mul_pow h0]; have := log2_lt53 h0 hN; omega

/-- Rounding a value that is a natural below `2^53` gives its canonical form. -/
theorem round_exact (s : Sign) {m N : Nat} {e : Int} (hm : 0 < m) (hN0 : 0 < N) (hN : N < 2 ^ 53)
    (hv : m * 2 ^ e.toNat = N * 2 ^ (-e).toNat) :
    round .binary64 s m e = .finite s (N * 2 ^ (52 - N.log2)) ((N.log2 : Int) - 52) (canon_pos hN0 hN) := by
  have hl := log2_lt53 hN0 hN
  have ht := total_eq hm hN0 hv
  have htarget : Format.targetExponent .binary64 (totalExponent m e) = (N.log2 : Int) - 52 := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
    omega
  simp only [round, htarget, decreaseExponent]
  have hcl := canon_log2 hN0 hN
  by_cases he : (N.log2 : Int) - 52 ≤ e
  · -- the exponent is decreased to the target: the mantissa grows
    obtain ⟨d, hd⟩ : ∃ d, d = (e - ((N.log2 : Int) - 52)).toNat := ⟨_, rfl⟩
    rw [← hd]
    have hm' : m <<< d = N * 2 ^ (52 - N.log2) * 2 ^ 0 := by
      rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
      rcases Int.le_total 0 e with h0 | h0
      · have hne : (-e).toNat = 0 := by omega
        rw [hne, Nat.pow_zero, Nat.mul_one] at hv
        have : d = e.toNat + (52 - N.log2) := by omega
        rw [this, Nat.pow_add, ← Nat.mul_assoc, hv]
      · have hne : e.toNat = 0 := by omega
        rw [hne, Nat.pow_zero, Nat.mul_one] at hv
        have : (-e).toNat + d = 52 - N.log2 := by omega
        rw [hv, Nat.mul_assoc, ← Nat.pow_add, this]
    rw [hm']
    exact roundWithAccuracy_exact s (canon_pos hN0 hN) hcl (by omega) (by omega)
  · -- the exponent is below the target: zero bits are shifted out
    have hd0 : (e - ((N.log2 : Int) - 52)).toNat = 0 := by omega
    rw [hd0, Nat.shiftLeft_zero]
    obtain ⟨d, hd⟩ : ∃ d, d = ((N.log2 : Int) - 52 - e).toNat := ⟨_, rfl⟩
    have hne : e.toNat = 0 := by omega
    rw [hne, Nat.pow_zero, Nat.mul_one] at hv
    have hmq : m = (N * 2 ^ (52 - N.log2)) * 2 ^ d := by
      rw [hv, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    rw [hmq]
    exact roundWithAccuracy_exact s (canon_pos hN0 hN) hcl (by omega) (by omega)

/-! ## Unpacking and packing the doubles of safe integers -/

/-- The sign a double's sign bit gives. -/
def signOfBit (neg : Bool) : Sign := if neg then .negative else .positive

theorem unpack_finite (b : BitVec 64)
    (he1 : 1 ≤ b.toNat / 2 ^ 52 % 2 ^ 11) (he2 : b.toNat / 2 ^ 52 % 2 ^ 11 ≤ 2046) :
    ∃ h, UnpackedFloat.unpack .binary64 b =
      .finite (signOfBit (decide (2 ^ 63 ≤ b.toNat))) (b.toNat % 2 ^ 52 + 2 ^ 52)
        ((b.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) h := by
  refine ⟨by omega, ?_⟩
  have hb := b.isLt
  have hsign : Sign.ofBitVec (unpackSign (spec := Format.binary64) b) = signOfBit (decide (2 ^ 63 ≤ b.toNat)) := by
    simp only [Sign.ofBitVec, signOfBit]
    by_cases hs : 2 ^ 63 ≤ b.toNat
    · rw [ite_eq_right (by rw [← BitVec.toNat_inj, unpackSign_toNat]; simp; omega)]; simp [hs]
    · rw [ite_eq_left (by rw [← BitVec.toNat_inj, unpackSign_toNat]; simp; omega)]; simp [hs]
  simp only [UnpackedFloat.unpack, hsign]
  rw [ite_eq_right (by rw [exp_allOnes]; omega), ite_eq_right (by rw [exp_zero]; omega)]
  congr 1
  · rw [BitVec.toNat_append, unpackMantissa_toNat]
    have hm : b.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos 52)
    rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
    simp; omega
  · simp [unpackExponent_toNat, Format.exponentBias]

theorem pack_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m) (hm1 : 2 ^ 52 ≤ m) (hm2 : m < 2 ^ 53)
    (he1 : 1 ≤ e + 1075) (he2 : e + 1075 ≤ 2046) :
    (UnpackedFloat.pack .binary64 (.finite s m e h)).toNat =
      s.toBitVec.toNat * 2 ^ 63 + (e + 1075).toNat * 2 ^ 52 + (m - 2 ^ 52) := by
  have hl : m.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨hm1, hm2⟩
  simp only [UnpackedFloat.pack, hl, Format.exponentBias]
  rw [ite_eq_right (by simp; omega), ite_eq_left (by simp [Format.mantissaBits])]
  rw [packComponents_toNat]
  simp
  omega

theorem signOfBit_toNat (q : Bool) : (signOfBit q).toBitVec.toNat = if q then 1 else 0 := by
  cases q <;> rfl

/-- The fields of the bits of a natural below `2^53`, a sign bit added or not. -/
theorem bitsOfNat_fields {N : Nat} (h0 : 0 < N) (hN : N < 2 ^ 53) (q : Bool) :
    let t := (bitsOfNat N).toNat + (if q then 2 ^ 63 else 0)
    t / 2 ^ 52 % 2 ^ 11 = 1023 + N.log2 ∧ t % 2 ^ 52 + 2 ^ 52 = N * 2 ^ (52 - N.log2) ∧
      (2 ^ 63 ≤ t ↔ q = true) ∧ t < 2 ^ 64 := by
  obtain ⟨ht, hlo, hhi, hlen⟩ := bitsOfNat_toNat h0 hN
  have hk : 53 - (N.log2 + 1) = 52 - N.log2 := by omega
  rw [hk] at ht hlo hhi
  intro t
  generalize hb : N * 2 ^ (52 - N.log2) = b at ht hlo hhi ⊢
  generalize hL : N.log2 = L at ht hlen ⊢
  have hL' : L ≤ 52 := by omega
  have ht' : t = (1023 + L) * 2 ^ 52 + (b - 2 ^ 52) + (if q then 2 ^ 63 else 0) := by
    simp only [t, ht]; omega
  rw [ht']
  cases q <;> simp only [ite_true, ite_false, Bool.false_eq_true, iff_false, iff_true] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem finite_eq {s : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'} (hm : m = m') (he : e = e') :
    UnpackedFloat.finite s m e h = .finite s m' e' h' := by
  subst hm; subst he; rfl

/-- The canonical unpacked form of a nonzero safe integer. -/
def canonical (i : Int) (h : i ≠ 0) (hi : i.natAbs < 2 ^ 53) : UnpackedFloat :=
  .finite (signOfBit (decide (i < 0))) (i.natAbs * 2 ^ (52 - i.natAbs.log2)) ((i.natAbs.log2 : Int) - 52)
    (canon_pos (by omega) hi)

theorem model_safe {x : UInt64} {i : Int} (hx : SafeInt x i) (h : i ≠ 0) :
    (Float.ofBits x).toModel.unpack = canonical i h hx.1 := by
  have h0 : 0 < i.natAbs := by omega
  have hq : ∃ q : Bool, x.toNat = (bitsOfNat i.natAbs).toNat + (if q then 2 ^ 63 else 0) ∧ (q = true ↔ i < 0) := by
    rcases hx.2 with ⟨hi, he⟩ | ⟨hi, he⟩
    · exact ⟨false, by simpa using he, by simp; omega⟩
    · exact ⟨true, by simpa using he, by simp; omega⟩
  obtain ⟨q, hxq, hqi⟩ := hq
  obtain ⟨hE, hM, hS, -⟩ := bitsOfNat_fields h0 hx.1 q
  rw [← hxq] at hE hM hS
  have hl := log2_lt53 h0 hx.1
  obtain ⟨hpos, hu⟩ := unpack_finite x.toBitVec (by simp; omega) (by simp; omega)
  simp only [UInt64.toNat_toBitVec] at hu
  rw [model_unpack, hu]
  have hdec : decide (2 ^ 63 ≤ x.toNat) = decide (i < 0) := by
    by_cases hneg : i < 0
    · simp only [hneg, decide_true, decide_eq_true_eq]; exact hS.mpr (hqi.mpr hneg)
    · simp only [hneg, decide_false, decide_eq_false_iff_not]; exact fun hc => hneg (hqi.mp (hS.mp hc))
  rw [hdec]
  have hp := pack_finite (signOfBit (decide (i < 0))) (x.toNat % 2 ^ 52 + 2 ^ 52)
    ((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) hpos (by omega) (by omega) (by omega) (by omega)
  have hE' : ((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075 + 1075 : Int).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  rw [hE'] at hp
  have hsb : (signOfBit (decide (i < 0))).toBitVec.toNat ≤ 1 := by rw [signOfBit_toNat]; split <;> omega
  obtain ⟨h', hu'⟩ := unpack_finite (UnpackedFloat.pack .binary64
    (.finite (signOfBit (decide (i < 0))) (x.toNat % 2 ^ 52 + 2 ^ 52) ((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) hpos))
    (by rw [hp]; omega) (by rw [hp]; omega)
  rw [hu']
  have hf : ((signOfBit (decide (i < 0))).toBitVec.toNat * 2 ^ 63 + x.toNat / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 +
      (x.toNat % 2 ^ 52 + 2 ^ 52 - 2 ^ 52)) / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  have hm : ((signOfBit (decide (i < 0))).toBitVec.toNat * 2 ^ 63 + x.toNat / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 +
      (x.toNat % 2 ^ 52 + 2 ^ 52 - 2 ^ 52)) % 2 ^ 52 = x.toNat % 2 ^ 52 := by omega
  have hs : decide (2 ^ 63 ≤ (signOfBit (decide (i < 0))).toBitVec.toNat * 2 ^ 63 + x.toNat / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 +
      (x.toNat % 2 ^ 52 + 2 ^ 52 - 2 ^ 52)) = decide (i < 0) := by
    rw [signOfBit_toNat]; by_cases hneg : i < 0 <;> simp [hneg] <;> omega
  simp only [hp, hf, hm, hs, canonical]
  exact finite_eq (by omega) (by omega)

theorem model_safe_zero {x : UInt64} (hx : SafeInt x 0) : ∃ s, (Float.ofBits x).toModel.unpack = .zero s := by
  apply model_zero
  rcases hx.2 with ⟨-, he⟩ | ⟨-, he⟩ <;> simp [bitsOfNat_zero] at he <;> omega

theorem pack_canonical (i : Int) (h : i ≠ 0) (hi : i.natAbs < 2 ^ 53) :
    SafeInt (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (canonical i h hi))) i := by
  have h0 : 0 < i.natAbs := by omega
  have hl := log2_lt53 h0 hi
  have hlo : 2 ^ 52 ≤ i.natAbs * 2 ^ (52 - i.natAbs.log2) := by
    have := (canon_log2 h0 hi); have := Nat.log2_self_le (n := i.natAbs * 2 ^ (52 - i.natAbs.log2)) (by
      have := canon_pos h0 hi; omega)
    simp_all
  have hhi : i.natAbs * 2 ^ (52 - i.natAbs.log2) < 2 ^ 53 := by
    have := canon_log2 h0 hi
    have := (Nat.log2_lt (n := i.natAbs * 2 ^ (52 - i.natAbs.log2)) (k := 53) (by have := canon_pos h0 hi; omega)).mp
      (by omega)
    exact this
  have hp := pack_finite (signOfBit (decide (i < 0))) _ ((i.natAbs.log2 : Int) - 52) (canon_pos h0 hi) hlo hhi
    (by omega) (by omega)
  refine ⟨hi, ?_⟩
  obtain ⟨ht, -, -, -⟩ := bitsOfNat_toNat h0 hi
  have hk : 53 - (i.natAbs.log2 + 1) = 52 - i.natAbs.log2 := by omega
  rw [hk] at ht
  have hE : ((i.natAbs.log2 : Int) - 52 + 1075).toNat = 1022 + (i.natAbs.log2 + 1) := by omega
  simp only [canonical, UInt64.toNat_ofBitVec]
  rw [hp, hE, signOfBit_toNat]
  by_cases hneg : i < 0
  · right; simp [hneg]; omega
  · left; simp [hneg]; omega

theorem pack_zero_safe (s : Sign) : SafeInt (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.zero s))) 0 := by
  refine ⟨by decide, ?_⟩
  simp only [UnpackedFloat.pack, packedZero, UInt64.toNat_ofBitVec, packComponents_toNat]
  rw [show (Int.natAbs 0) = 0 from rfl, bitsOfNat_zero]
  cases s
  · right; simp [Sign.toBitVec]
  · left; simp [Sign.toBitVec]

/-! ## Exact sums and differences -/

/-- The unpacked form of a safe integer's double: a zero, or its canonical form. -/
theorem model_safe_cases {x : UInt64} {i : Int} (hx : SafeInt x i) :
    (i = 0 ∧ ∃ s, (Float.ofBits x).toModel.unpack = .zero s) ∨
      ∃ h, (Float.ofBits x).toModel.unpack = canonical i h hx.1 := by
  by_cases h : i = 0
  · subst h; exact .inl ⟨rfl, model_safe_zero hx⟩
  · exact .inr ⟨h, model_safe hx h⟩

theorem signOfBit_apply (i : Int) (n : Nat) :
    (signOfBit (decide (i < 0))).apply ((i.natAbs * n : Nat) : Int) = i * n := by
  by_cases hn : i < 0
  · simp only [hn, decide_true, signOfBit, ite_true, Sign.apply]
    rw [Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul, Int.neg_neg]
  · simp only [hn, decide_false, signOfBit, Bool.false_eq_true, ite_false, Sign.apply]
    rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]

/-- A canonical mantissa decreased to a smaller exponent `-K` is the integer
times `2^K`. -/
theorem shift_canonical (i : Int) (h : i ≠ 0) (hi : i.natAbs < 2 ^ 53) {K : Nat}
    (hK : (i.natAbs.log2 : Int) - 52 ≥ -(K : Int)) :
    (signOfBit (decide (i < 0))).apply
        (((i.natAbs * 2 ^ (52 - i.natAbs.log2)) <<< ((i.natAbs.log2 : Int) - 52 - -(K : Int)).toNat : Nat) : Int) =
      i * 2 ^ K := by
  have hl := log2_lt53 (by omega) hi
  rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, signOfBit_apply i _]
  have : 52 - i.natAbs.log2 + ((i.natAbs.log2 : Int) - 52 - -(K : Int)).toNat = K := by omega
  rw [this, Int.natCast_pow]; rfl

/-- Normalizing `k * 2^K` at exponent `-K` gives `k`'s double, for a safe `k`. -/
theorem normalize_safe {S k : Int} {K : Nat} (hS : S = k * 2 ^ K) (hk : k.natAbs < 2 ^ 53) :
    SafeInt (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (normalize .binary64 S (-(K : Int)) .positive))) k := by
  have hP : (0 : Int) < 2 ^ K := Int.pow_pos (by decide)
  simp only [normalize]
  rcases Int.lt_trichotomy k 0 with hn | rfl | hp
  · have hSn : S < 0 := by rw [hS]; exact Int.mul_neg_of_neg_of_pos hn hP
    rw [show compare S 0 = .lt from Int.compare_eq_lt.mpr hSn]
    simp only
    have hv : (-S).toNat * 2 ^ (-(K : Int)).toNat = k.natAbs * 2 ^ (- -(K : Int)).toNat := by
      have : (- -(K : Int)).toNat = K := by omega
      rw [this, show (-(K : Int)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
      have : -S = ((k.natAbs * 2 ^ K : Nat) : Int) := by
        rw [hS, Int.natCast_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.natCast_pow, Int.neg_mul]; rfl
      rw [this, Int.toNat_natCast]
    rw [round_exact .negative (by omega) (by omega) hk hv]
    have := pack_canonical k (by omega) hk
    simp only [canonical, show decide (k < 0) = true by simp [hn], signOfBit, ite_true] at this
    exact this
  · have hS0 : S = 0 := by rw [hS]; simp
    rw [show compare S 0 = .eq from Int.compare_eq_eq.mpr hS0]
    exact pack_zero_safe .positive
  · have hSp : 0 < S := by rw [hS]; exact Int.mul_pos hp hP
    rw [show compare S 0 = .gt from Int.compare_eq_gt.mpr hSp]
    simp only
    have hv : S.toNat * 2 ^ (-(K : Int)).toNat = k.natAbs * 2 ^ (- -(K : Int)).toNat := by
      have : (- -(K : Int)).toNat = K := by omega
      rw [this, show (-(K : Int)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
      have : S = ((k.natAbs * 2 ^ K : Nat) : Int) := by
        rw [hS, Int.natCast_mul, Int.natAbs_of_nonneg (by omega), Int.natCast_pow]; rfl
      rw [this, Int.toNat_natCast]
    rw [round_exact .positive (by omega) (by omega) hk hv]
    have := pack_canonical k (by omega) hk
    simp only [canonical, show decide (k < 0) = false by simp; omega, signOfBit, Bool.false_eq_true,
      ite_false] at this
    exact this

theorem arithBits_add (x y : UInt64) :
    arithBits .add x y = UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.add .binary64 (Float.ofBits x).toModel.unpack (Float.ofBits y).toModel.unpack)) := rfl

theorem arithBits_sub (x y : UInt64) :
    arithBits .sub x y = UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.sub .binary64 (Float.ofBits x).toModel.unpack (Float.ofBits y).toModel.unpack)) := rfl

theorem arithBits_mul (x y : UInt64) :
    arithBits .mul x y = UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.mul .binary64 (Float.ofBits x).toModel.unpack (Float.ofBits y).toModel.unpack)) := rfl

/-- **Exact addition.** Doubles of safe integers add to the double of their
sum where the sum is a safe integer. -/
theorem add_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j)
    (hr : (i + j).natAbs < 2 ^ 53) : SafeInt (arithBits .add x y) (i + j) := by
  rw [arithBits_add]
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨h, hu⟩ <;>
    rcases model_safe_cases hy with ⟨rfl, t, hv⟩ | ⟨h', hv⟩ <;> rw [hu, hv]
  · simp only [UnpackedFloat.add]; split <;> exact pack_zero_safe _
  · simp only [Int.zero_add, canonical, UnpackedFloat.add]
    exact pack_canonical j h' hy.1
  · simp only [Int.add_zero, canonical, UnpackedFloat.add]
    exact pack_canonical i h hx.1
  · simp only [canonical, UnpackedFloat.add]
    have hl := log2_lt53 (by omega) hx.1
    have hl' := log2_lt53 (by omega) hy.1
    obtain ⟨K, hK⟩ : ∃ K : Nat, min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52) = -(K : Int) :=
      ⟨(-(min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52))).toNat, by omega⟩
    simp only [decreaseExponent, hK]
    rw [shift_canonical i h hx.1 (by omega), shift_canonical j h' hy.1 (by omega)]
    exact normalize_safe (by rw [Int.add_mul]) hr

/-- **Exact subtraction.** Doubles of safe integers subtract to the double of
their difference where it is a safe integer. -/
theorem sub_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j)
    (hr : (i - j).natAbs < 2 ^ 53) : SafeInt (arithBits .sub x y) (i - j) := by
  rw [arithBits_sub]
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨h, hu⟩ <;>
    rcases model_safe_cases hy with ⟨rfl, t, hv⟩ | ⟨h', hv⟩ <;> rw [hu, hv]
  · simp only [UnpackedFloat.sub]; split <;> exact pack_zero_safe _
  · simp only [Int.zero_sub, canonical, UnpackedFloat.sub]
    have hn := pack_canonical (-j) (by omega) (by simpa using hy.1)
    simp only [canonical, Int.natAbs_neg] at hn
    have hs : -signOfBit (decide (j < 0)) = signOfBit (decide (-j < 0)) := by
      by_cases hj : j < 0
      · simp only [hj, decide_true, show ¬ -j < 0 by omega, decide_false, signOfBit]; rfl
      · simp only [hj, decide_false, show -j < 0 by omega, decide_true, signOfBit]; rfl
    rw [hs]; exact hn
  · simp only [Int.sub_zero, canonical, UnpackedFloat.sub]
    exact pack_canonical i h hx.1
  · simp only [canonical, UnpackedFloat.sub]
    have hl := log2_lt53 (by omega) hx.1
    have hl' := log2_lt53 (by omega) hy.1
    obtain ⟨K, hK⟩ : ∃ K : Nat, min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52) = -(K : Int) :=
      ⟨(-(min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52))).toNat, by omega⟩
    simp only [decreaseExponent, hK]
    rw [shift_canonical i h hx.1 (by omega), shift_canonical j h' hy.1 (by omega)]
    exact normalize_safe (by rw [Int.sub_mul]) hr

/-- Rounding an already normalized mantissa agrees with exact integer rounding. -/
theorem roundWithAccuracy_large (s : Sign) {m N : Nat} {e : Int}
    (hm : 2 ^ 52 ≤ m) (hN0 : 0 < N) (hN : N < 2 ^ 53)
    (hv : m * 2 ^ e.toNat = N * 2 ^ (-e).toNat) :
    roundWithAccuracy .binary64 s m e .exact =
      .finite s (N * 2 ^ (52 - N.log2)) ((N.log2 : Int) - 52) (canon_pos hN0 hN) := by
  have hl : 52 ≤ m.log2 := by
    have hlt := Nat.lt_log2_self (n := m)
    by_cases h : 52 ≤ m.log2
    · exact h
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : m.log2 + 1 ≤ 52)
    omega
  have ht : e ≤ Format.targetExponent .binary64 (totalExponent m e) := by
    simp only [Format.targetExponent, totalExponent, Format.mantissaBits, Format.minExponent]
    omega
  have hd : (e - Format.targetExponent .binary64 (totalExponent m e)).toNat = 0 := by omega
  have hr := round_exact s (by omega : 0 < m) hN0 hN hv
  simpa only [round, decreaseExponent, hd, Nat.shiftLeft_zero, Int.natCast_zero, Int.sub_zero] using hr

/-- Safe integer multiplication is exact when the product is a safe integer. -/
theorem mul_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j)
    (hr : (i * j).natAbs < 2 ^ 53) : SafeInt (arithBits .mul x y) (i * j) := by
  rw [arithBits_mul]
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨h, hu⟩ <;>
    rcases model_safe_cases hy with ⟨rfl, t, hv⟩ | ⟨h', hv⟩ <;> rw [hu, hv]
  · simp only [UnpackedFloat.mul, Int.zero_mul]; exact pack_zero_safe _
  · simp only [canonical, UnpackedFloat.mul, Int.zero_mul]; exact pack_zero_safe _
  · simp only [canonical, UnpackedFloat.mul, Int.mul_zero]; exact pack_zero_safe _
  · simp only [canonical, UnpackedFloat.mul]
    have hi := log2_lt53 (by omega) hx.1
    have hj := log2_lt53 (by omega) hy.1
    have hn : i * j ≠ 0 := Int.mul_ne_zero h h'
    have hs : signOfBit (decide (i < 0)) * signOfBit (decide (j < 0)) =
        signOfBit (decide (i * j < 0)) := by
      by_cases hi : i < 0 <;> by_cases hj : j < 0
      · have hp := Int.mul_pos_of_neg_of_neg hi hj
        simp [hi, hj, show ¬ i * j < 0 by omega, signOfBit]; rfl
      · have hp := Int.mul_neg_of_neg_of_pos hi (by omega : 0 < j)
        simp [hi, hj, hp, signOfBit]; rfl
      · have hp := Int.mul_neg_of_pos_of_neg (by omega : 0 < i) hj
        simp [hi, hj, hp, signOfBit]; rfl
      · have hp := Int.mul_pos (by omega : 0 < i) (by omega : 0 < j)
        simp [hi, hj, show ¬ i * j < 0 by omega, signOfBit]; rfl
    rw [hs]
    have hm1 := (IndexNumbers.bitsOfNat_toNat (by omega : 0 < i.natAbs) hx.1).2.1
    have hm2 := (IndexNumbers.bitsOfNat_toNat (by omega : 0 < j.natAbs) hy.1).2.1
    have hm1' : 2 ^ 52 ≤ i.natAbs * 2 ^ (52 - i.natAbs.log2) := by
      simpa only [show 53 - (i.natAbs.log2 + 1) = 52 - i.natAbs.log2 by omega] using hm1
    have hm2' : 2 ^ 52 ≤ j.natAbs * 2 ^ (52 - j.natAbs.log2) := by
      simpa only [show 53 - (j.natAbs.log2 + 1) = 52 - j.natAbs.log2 by omega] using hm2
    have hm : 2 ^ 52 ≤ (i.natAbs * 2 ^ (52 - i.natAbs.log2)) * (j.natAbs * 2 ^ (52 - j.natAbs.log2)) :=
      Nat.le_trans hm1' (Nat.le_mul_of_pos_right _ (by omega))
    rw [roundWithAccuracy_large _ hm
      (by omega : 0 < (i * j).natAbs) hr ?_]
    · exact pack_canonical (i * j) hn hr
    · have he : ((i.natAbs.log2 : Int) - 52 + ((j.natAbs.log2 : Int) - 52)).toNat = 0 := by omega
      have he' : (-((i.natAbs.log2 : Int) - 52 + ((j.natAbs.log2 : Int) - 52))).toNat =
          (52 - i.natAbs.log2) + (52 - j.natAbs.log2) := by omega
      rw [he, he', Nat.pow_zero, Nat.mul_one, Int.natAbs_mul, Nat.pow_add]
      ac_rfl

/-! ## Decoding -/

/-- **Decoding.** The safe integer `safeIntOfBits` decodes is the one the
double denotes. -/
theorem safeIntOfBits_sound {x : UInt64} {i : Int} (h : safeIntOfBits x = some i) : SafeInt x i := by
  simp only [safeIntOfBits] at h
  by_cases hc : magnitudeOfBits x < 2 ^ 53 ∧
      x.toNat = (bitsOfNat (magnitudeOfBits x)).toNat + (if decide (2 ^ 63 ≤ x.toNat) then 2 ^ 63 else 0)
  · rw [ite_eq_left hc] at h
    cases h
    by_cases hn : 2 ^ 63 ≤ x.toNat
    · simp only [hn, decide_true, ite_true] at hc ⊢
      refine ⟨by simpa using hc.1, .inr ⟨by omega, by simpa using hc.2⟩⟩
    · simp only [hn, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] at hc ⊢
      refine ⟨by simpa using hc.1, .inl ⟨by omega, by simpa using hc.2⟩⟩
  · rw [ite_eq_right hc] at h; cases h

theorem magnitudeOfBits_safe {x : UInt64} {i : Int} (hx : SafeInt x i) : magnitudeOfBits x = i.natAbs := by
  simp only [magnitudeOfBits]
  have hb := bitsOfNat_lt hx.1
  rcases Nat.eq_zero_or_pos i.natAbs with h0 | h0
  · have hz : (bitsOfNat i.natAbs).toNat = 0 := by rw [h0]; exact bitsOfNat_zero
    have : x.toNat % 2 ^ 63 = 0 := by rcases hx.2 with ⟨-, he⟩ | ⟨-, he⟩ <;> omega
    rw [ite_eq_left this, h0]
  · have hq : ∃ q : Bool, x.toNat = (bitsOfNat i.natAbs).toNat + (if q then 2 ^ 63 else 0) := by
      rcases hx.2 with ⟨-, he⟩ | ⟨-, he⟩
      · exact ⟨false, by simpa using he⟩
      · exact ⟨true, by simpa using he⟩
    obtain ⟨q, hxq⟩ := hq
    obtain ⟨hE, hM, -, -⟩ := bitsOfNat_fields h0 hx.1 q
    rw [← hxq] at hE hM
    have hl := log2_lt53 h0 hx.1
    have hmag : x.toNat % 2 ^ 63 = (bitsOfNat i.natAbs).toNat := by cases q <;> simp at hxq <;> omega
    have hne : x.toNat % 2 ^ 63 ≠ 0 := by
      rw [hmag]; obtain ⟨ht, -, -, -⟩ := bitsOfNat_toNat h0 hx.1; omega
    rw [ite_eq_right hne]
    have h1 : x.toNat % 2 ^ 63 / 2 ^ 52 = 1023 + i.natAbs.log2 := by omega
    have h2 : x.toNat % 2 ^ 63 % 2 ^ 52 + 2 ^ 52 = i.natAbs * 2 ^ (52 - i.natAbs.log2) := by omega
    rw [h1, h2, show 1075 - (1023 + i.natAbs.log2) = 52 - i.natAbs.log2 by omega]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

/-- **Decoding is complete.** The double of a safe integer decodes to it. -/
theorem safeIntOfBits_complete {x : UInt64} {i : Int} (hx : SafeInt x i) : safeIntOfBits x = some i := by
  simp only [safeIntOfBits, magnitudeOfBits_safe hx]
  have hb := bitsOfNat_lt hx.1
  rcases hx.2 with ⟨hi, he⟩ | ⟨hi, he⟩
  · by_cases hz : i = 0
    · subst hz
      have h0 : x.toNat = 0 := by simpa [bitsOfNat_zero] using he
      rw [ite_eq_left ⟨by decide, by simp [h0, bitsOfNat_zero]⟩]; simp [h0]
    · have hn : ¬ 2 ^ 63 ≤ x.toNat := by omega
      rw [ite_eq_left ⟨hx.1, by simp [he]; omega⟩]
      simp [hn]; omega
  · have hn : 2 ^ 63 ≤ x.toNat := by omega
    rw [ite_eq_left ⟨hx.1, by simp [he]⟩]
    simp [hn]; omega

/-! ## Order and equality -/

/-- The canonical forms of two positive safe integers compare as they do. -/
theorem compare_canonical_pos {i j : Int} (hi : 0 < i) (hj : 0 < j) (h : i ≠ 0) (h' : j ≠ 0)
    (ha : i.natAbs < 2 ^ 53) (hb : j.natAbs < 2 ^ 53) :
    (canonical i h ha).compare (canonical j h' hb) = some (compare i j) := by
  have hx : SafeInt (bitsOfNat i.natAbs) i := ⟨ha, .inl ⟨by omega, rfl⟩⟩
  have hy : SafeInt (bitsOfNat j.natAbs) j := ⟨hb, .inl ⟨by omega, rfl⟩⟩
  have hc := compare_denotes (denotes_bitsOfNat ha) (denotes_bitsOfNat hb)
  rw [model_safe hx h, model_safe hy h'] at hc
  rw [hc]
  congr 1
  rcases Int.lt_trichotomy i j with hl | rfl | hl
  · rw [Int.compare_eq_lt.mpr hl, Nat.compare_eq_lt.mpr (by omega)]
  · rw [Int.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Int.compare_eq_gt.mpr hl, Nat.compare_eq_gt.mpr (by omega)]

theorem canonical_neg {i : Int} (hi : i < 0) (h : i ≠ 0) (ha : i.natAbs < 2 ^ 53) :
    ∃ m e hm, canonical i h ha = .finite .negative m e hm ∧
      canonical (-i) (by omega) (by simpa using ha) = .finite .positive m e hm := by
  refine ⟨i.natAbs * 2 ^ (52 - i.natAbs.log2), (i.natAbs.log2 : Int) - 52, canon_pos (by omega) ha, ?_, ?_⟩
  · simp [canonical, hi, signOfBit]
  · simp only [canonical, Int.natAbs_neg, show ¬ -i < 0 by omega, decide_false, signOfBit,
      Bool.false_eq_true, ite_false]

theorem canonical_pos' {i : Int} (hi : 0 < i) (h : i ≠ 0) (ha : i.natAbs < 2 ^ 53) :
    ∃ m e hm, canonical i h ha = .finite .positive m e hm :=
  ⟨i.natAbs * 2 ^ (52 - i.natAbs.log2), (i.natAbs.log2 : Int) - 52, canon_pos (by omega) ha,
    by simp [canonical, show ¬ i < 0 by omega, signOfBit]⟩

/-- The unpacked forms of two safe integers' doubles compare as the integers. -/
theorem compare_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j) :
    (Float.ofBits x).toModel.unpack.compare (Float.ofBits y).toModel.unpack = some (compare i j) := by
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨h, hu⟩ <;>
    rcases model_safe_cases hy with ⟨rfl, t, hv⟩ | ⟨h', hv⟩ <;> rw [hu, hv]
  · rfl
  · rcases Int.lt_or_gt_of_ne h' with hn | hp
    · obtain ⟨m, e, hm, he, -⟩ := canonical_neg hn h' hy.1
      rw [he, Int.compare_eq_gt.mpr hn]; rfl
    · obtain ⟨m, e, hm, he⟩ := canonical_pos' hp h' hy.1
      rw [he, Int.compare_eq_lt.mpr hp]; rfl
  · rcases Int.lt_or_gt_of_ne h with hn | hp
    · obtain ⟨m, e, hm, he, -⟩ := canonical_neg hn h hx.1
      rw [he, Int.compare_eq_lt.mpr hn]; rfl
    · obtain ⟨m, e, hm, he⟩ := canonical_pos' hp h hx.1
      rw [he, Int.compare_eq_gt.mpr hp]; rfl
  · rcases Int.lt_or_gt_of_ne h with hn | hp <;> rcases Int.lt_or_gt_of_ne h' with hn' | hp'
    · obtain ⟨m, e, hm, he, hpe⟩ := canonical_neg hn h hx.1
      obtain ⟨m', e', hm', he', hpe'⟩ := canonical_neg hn' h' hy.1
      have hc := compare_canonical_pos (i := -i) (j := -j) (by omega) (by omega) (by omega) (by omega)
        (by simpa using hx.1) (by simpa using hy.1)
      rw [hpe, hpe'] at hc
      rw [he, he']
      simp only [UnpackedFloat.compare] at hc ⊢
      rw [Option.some.injEq] at hc
      rw [hc]
      congr 1
      rcases Int.lt_trichotomy i j with hl | rfl | hl
      · rw [Int.compare_eq_lt.mpr hl, Int.compare_eq_gt.mpr (by omega)]; rfl
      · rw [Int.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]; rfl
      · rw [Int.compare_eq_gt.mpr hl, Int.compare_eq_lt.mpr (by omega)]; rfl
    · obtain ⟨m, e, hm, he, -⟩ := canonical_neg hn h hx.1
      obtain ⟨m', e', hm', he'⟩ := canonical_pos' hp' h' hy.1
      rw [he, he', Int.compare_eq_lt.mpr (by omega)]; rfl
    · obtain ⟨m, e, hm, he⟩ := canonical_pos' hp h hx.1
      obtain ⟨m', e', hm', he', -⟩ := canonical_neg hn' h' hy.1
      rw [he, he', Int.compare_eq_gt.mpr (by omega)]; rfl
    · exact compare_canonical_pos hp hp' h h' hx.1 hy.1

/-- **Order.** Two doubles of safe integers are ordered as the integers. -/
theorem doubleOrder_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j) :
    doubleOrder x y = some (compare i j) := by
  have hxy := compare_safe hx hy
  have hyx := compare_safe hy hx
  simp only [doubleOrder]
  rcases Int.lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_left ((float_lt_iff _ _).mpr (by rw [hxy, Int.compare_eq_lt.mpr h])), Int.compare_eq_lt.mpr h]
  · rw [ite_eq_right (by rw [float_lt_iff, hxy, Int.compare_eq_eq.mpr rfl]; simp),
      ite_eq_left ((float_beq_iff _ _).mpr (by rw [hxy, Int.compare_eq_eq.mpr rfl])), Int.compare_eq_eq.mpr rfl]
  · rw [ite_eq_right (by rw [float_lt_iff, hxy, Int.compare_eq_gt.mpr h]; simp),
      ite_eq_right (by rw [float_beq_iff, hxy, Int.compare_eq_gt.mpr h]; simp),
      ite_eq_left ((float_lt_iff _ _).mpr (by rw [hyx, Int.compare_eq_lt.mpr h])), Int.compare_eq_gt.mpr h]

/-! ## Witnesses against JavaScript

Each line states what Node v26 computes for the same doubles: `5`, `-0`,
`-7`, `0.5`, `2 ** 53`, NaN and `Infinity` decode as `Number.isSafeInteger`
answers, and `(2 ** 53 - 1) + 2` is `2 ** 53`, no safe integer, so no atom
states that sum. -/

#guard safeIntOfBits (bitsOfNat 5) = some 5
#guard safeIntOfBits 0x8000000000000000 = some 0
#guard safeIntOfBits ((7.0 : Float).neg.toBits) = some (-7)
#guard safeIntOfBits ((0.5 : Float).toBits) = none
#guard safeIntOfBits (bitsOfNat (2 ^ 53)) = none
#guard safeIntOfBits (bitsOfNat (2 ^ 53 - 1)) = some (2 ^ 53 - 1)
#guard safeIntOfBits ((0.0 / 0.0 : Float).toBits) = none
/-- Two doubles denoting safe integers are equal by `Number::equal` only where
the integers are: equal bits denote one integer, and two zeros denote `0`. -/
theorem numberEqual_safe {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j)
    (he : numberEqual x y = true) : i = j := by
  simp only [numberEqual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
  rcases he.2 with rfl | ⟨hx0, hy0⟩
  · have := (safeIntOfBits_complete hx).symm.trans (safeIntOfBits_complete hy)
    exact Option.some.inj this
  · have zero : ∀ {z : UInt64} {k : Int}, SafeInt z k → z &&& 0x7fffffffffffffff = 0 → k = 0 := by
      intro z k hz h0
      have hm := magnitudeOfBits_safe hz
      have h0' := congrArg UInt64.toNat h0
      rw [IndexNumbers.magnitude_toNat] at h0'
      simp only [magnitudeOfBits, UInt64.toNat_zero] at hm h0'
      rw [ite_eq_left h0'] at hm
      omega
    rw [zero hx hx0, zero hy hy0]

/-- A safe integer's bits lie below exponent field `1076`. -/
theorem bitsOfNat_finite {L : Nat} (hL : L < 2 ^ 53) : (bitsOfNat L).toNat < 1076 * 2 ^ 52 := by
  rcases Nat.eq_zero_or_pos L with rfl | h0
  · rw [bitsOfNat_zero]; omega
  · obtain ⟨ht, -, hhi, hlen⟩ := IndexNumbers.bitsOfNat_toNat h0 hL
    rw [ht]
    have : (1022 + (L.log2 + 1)) * 2 ^ 52 ≤ 1075 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The bits of a safe integer have an exponent field other than `0x7ff`,
which every NaN and infinity has. -/
theorem exponent_safe {x : UInt64} {i : Int} (hx : SafeInt x i) :
    (x &&& 0x7ff0000000000000) ≠ 0x7ff0000000000000 := by
  intro h
  have hb := bitsOfNat_finite hx.1
  have hm := congrArg UInt64.toNat h
  rw [UInt64.toNat_and] at hm
  have hmod : (x.toNat &&& (0x7ff0000000000000 : UInt64).toNat) % 2 ^ 63 =
      x.toNat % 2 ^ 63 &&& (0x7ff0000000000000 : UInt64).toNat % 2 ^ 63 := Nat.and_mod_two_pow
  rw [hm] at hmod
  have hle : x.toNat % 2 ^ 63 &&& (0x7ff0000000000000 : UInt64).toNat % 2 ^ 63 ≤ x.toNat % 2 ^ 63 :=
    Nat.and_le_left
  rw [← hmod] at hle
  have hc : (0x7ff0000000000000 : UInt64).toNat = 2047 * 2 ^ 52 := by decide
  rw [hc] at hle
  rcases hx.2 with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

/-- Two doubles denoting the same safe integer are equal by `Number::equal`:
neither is NaN, and they are the same bits or two zeros. -/
theorem numberEqual_of_safe {x y : UInt64} {i : Int} (hx : SafeInt x i) (hy : SafeInt y i) :
    numberEqual x y = true := by
  have nx := exponent_safe hx
  have hxy : x = y ∨ (x.toNat = 0 ∨ x.toNat = 2 ^ 63) ∧ (y.toNat = 0 ∨ y.toNat = 2 ^ 63) := by
    have h0 := bitsOfNat_zero
    rcases hx.2 with ⟨hi, he⟩ | ⟨hi, he⟩ <;> rcases hy.2 with ⟨hi', he'⟩ | ⟨hi', he'⟩
    · exact .inl (UInt64.toNat_inj.mp (by omega))
    · by_cases hz : i = 0
      · subst hz; simp only [Int.natAbs_zero, h0] at he he'; exact .inr ⟨by omega, by omega⟩
      · omega
    · by_cases hz : i = 0
      · subst hz; simp only [Int.natAbs_zero, h0] at he he'; exact .inr ⟨by omega, by omega⟩
      · omega
    · exact .inl (UInt64.toNat_inj.mp (by omega))
  have bx : ((x &&& 0x7ff0000000000000) == 0x7ff0000000000000) = false := by simpa using nx
  have zero : ∀ z : UInt64, (z.toNat = 0 ∨ z.toNat = 2 ^ 63) → z = 0 ∨ z = 0x8000000000000000 := by
    intro z hz
    rcases hz with hz | hz
    · exact .inl (UInt64.toNat_inj.mp (by simp [hz]))
    · exact .inr (UInt64.toNat_inj.mp (by rw [hz]; decide))
  unfold numberEqual
  rcases hxy with rfl | ⟨hx0, hy0⟩
  · simp [bx]
  · rcases zero x hx0 with rfl | rfl <;> rcases zero y hy0 with rfl | rfl <;> decide

#guard safeIntOfBits ((1.0 / 0.0 : Float).toBits) = none
#guard safeIntOfBits (arithBits .add (bitsOfNat (2 ^ 53 - 1)) (bitsOfNat 2)) = none
#guard safeIntOfBits (arithBits .sub (bitsOfNat 3) (bitsOfNat 10)) = some (-7)

/-- **`ToInt32` lands in the signed 32-bit range.** -/
theorem toInt32_range (x : UInt64) : -2 ^ 31 ≤ toInt32 x ∧ toInt32 x < 2 ^ 31 := by
  unfold toInt32
  dsimp only
  split
  · decide
  · split <;> split <;> omega

/-- The double `int32Bits i` denotes the safe integer `i`. -/
theorem safeInt_int32Bits {i : Int} (hi : i.natAbs < 2 ^ 53) : SafeInt (int32Bits i) i := by
  have hlt := bitsOfNat_lt hi
  refine ⟨hi, ?_⟩
  by_cases hn : i < 0
  · refine .inr ⟨by omega, ?_⟩
    have he : (-i).toNat = i.natAbs := by omega
    simp only [int32Bits, ite_eq_left hn, he, UInt64.toNat_or]
    have hor := Nat.two_pow_add_eq_or_of_lt hlt 1
    rw [Nat.mul_one] at hor
    rw [show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl, Nat.or_comm, ← hor]
    omega
  · refine .inl ⟨by omega, ?_⟩
    simp only [int32Bits, ite_eq_right hn]
    congr 3
    omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
/-- **`ToInt32` of a safe integer** is the integer modulo `2^32`, read as
signed. -/
theorem toInt32_safe {x : UInt64} {i : Int} (hx : SafeInt x i) : toInt32 x = wrapInt32 i := by
  by_cases hz : i = 0
  · subst i
    rcases hx.2 with ⟨_, he⟩ | ⟨_, he⟩ <;>
      simp only [Int.natAbs_zero, bitsOfNat_zero] at he <;>
      simp only [toInt32, expo_toNat, frac_toNat, sign_toNat, he] <;> decide
  have hp : 0 < i.natAbs := by omega
  have hl : i.natAbs.log2 < 53 := log2_lt53 hp hx.1
  obtain ⟨q, heq, hq⟩ : ∃ q : Bool, x.toNat = (bitsOfNat i.natAbs).toNat + (if q then 2 ^ 63 else 0) ∧
      (q = true ↔ i < 0) := by
    rcases hx.2 with ⟨h0, he⟩ | ⟨h0, he⟩
    · exact ⟨false, by simpa using he, by simp; omega⟩
    · exact ⟨true, by simpa using he, by simp; omega⟩
  obtain ⟨hE, hM, hS, -⟩ := bitsOfNat_fields hp hx.1 q
  rw [← heq] at hE hM hS
  have he0 : (1023 + i.natAbs.log2 == 0) = false := by simp
  have heInf : (1023 + i.natAbs.log2 == 2047) = false := by simp; omega
  have h32 : ¬32 ≤ (1023 + (i.natAbs.log2 : Int)) - 1075 := by omega
  have hmag : (if 0 ≤ (1023 + (i.natAbs.log2 : Int)) - 1075 then
      (x.toNat % 2 ^ 52 + 2 ^ 52) * 2 ^ ((1023 + (i.natAbs.log2 : Int)) - 1075).toNat
      else (x.toNat % 2 ^ 52 + 2 ^ 52) / 2 ^ (-((1023 + (i.natAbs.log2 : Int)) - 1075)).toNat) = i.natAbs := by
    rw [hM]
    split
    · have h52 : i.natAbs.log2 = 52 := by omega
      rw [h52]; simp
    · rw [show (-((1023 + (i.natAbs.log2 : Int)) - 1075)).toNat = 52 - i.natAbs.log2 by omega,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold toInt32 wrapInt32
  simp only [expo_toNat, frac_toNat, sign_toNat, hE, he0, heInf, Bool.false_eq_true, ite_false,
    Int.natCast_add, show ((1023 : Nat) : Int) = 1023 from rfl, h32, hmag]
  cases q
  · have hn : ¬ 2 ^ 63 ≤ x.toNat := by simp at hS; omega
    simp only [decide_eq_true_eq, hn, ite_false]
    have : 0 ≤ i := by simp at hq; omega
    split <;> split <;> omega
  · have hn : 2 ^ 63 ≤ x.toNat := hS.mpr rfl
    simp only [decide_eq_true_eq, hn, ite_true]
    have : i < 0 := hq.mp rfl
    split <;> split <;> omega

/-- `ToInt32` of a safe integer in the signed 32-bit range is itself. -/
theorem toInt32_small {x : UInt64} {i : Int} (hx : SafeInt x i) (hlo : -2 ^ 31 ≤ i) (hhi : i < 2 ^ 31) :
    toInt32 x = i := by
  rw [toInt32_safe hx]; unfold wrapInt32; dsimp only; split <;> omega

/-- **A safe integer is no NaN**: its biased exponent is below all ones. -/
theorem SafeInt.expo_lt {x : UInt64} {i : Int} (hx : SafeInt x i) : x.toNat / 2 ^ 52 % 2 ^ 11 < 2047 := by
  by_cases hz : i = 0
  · subst hz
    rcases hx.2 with ⟨_, he⟩ | ⟨_, he⟩ <;> simp only [Int.natAbs_zero, bitsOfNat_zero] at he <;> omega
  · have hp : 0 < i.natAbs := by omega
    have hl : i.natAbs.log2 < 53 := log2_lt53 hp hx.1
    rcases hx.2 with ⟨_, he⟩ | ⟨_, he⟩
    · obtain ⟨hE, -, -, -⟩ := bitsOfNat_fields hp hx.1 false
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hE
      rw [← he] at hE; omega
    · obtain ⟨hE, -, -, -⟩ := bitsOfNat_fields hp hx.1 true
      simp only [ite_true] at hE
      rw [← he] at hE; omega

/-! ## The sum `2^53`, past the safe integers -/

/-- The double `2^53`, the least integer past the safe integers: biased
exponent `1076`, mantissa bits `0`. -/
def pastSafeBits : UInt64 := 0x4340000000000000

/-- Rounding `2^53`, given as `2^53 · 2^K` at exponent `-K`, is exact: the
finite `2^52 · 2^1`. -/
theorem round_two53 (K : Nat) :
    round .binary64 .positive (2 ^ 53 * 2 ^ K) (-(K : Int)) = .finite .positive (2 ^ 52) 1 (by decide) := by
  have hl : (2 ^ 53 * 2 ^ K : Nat).log2 = 53 + K := by
    rw [log2_mul_pow (by decide), show (2 ^ 53 : Nat).log2 = 53 from Nat.log2_two_pow]
  have ht : Format.targetExponent .binary64 (totalExponent (2 ^ 53 * 2 ^ K) (-(K : Int))) = 1 := by
    simp only [Format.targetExponent, totalExponent, hl, Format.mantissaBits, Format.minExponent]
    omega
  simp only [round, ht, decreaseExponent]
  rw [show (-(K : Int) - 1).toNat = 0 by omega, Nat.shiftLeft_zero,
    show (2 ^ 53 * 2 ^ K : Nat) = 2 ^ 52 * 2 ^ (K + 1) by rw [Nat.pow_succ 2 K, show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide]; ac_rfl]
  exact roundWithAccuracy_exact .positive (by decide) (by decide) (by decide) (by push_cast; omega)

/-- Normalizing `2^53 · 2^K` at exponent `-K` gives the double `2^53`. -/
theorem normalize_two53 {S : Int} {K : Nat} (hS : S = 2 ^ 53 * 2 ^ K) :
    UInt64.ofBitVec (UnpackedFloat.pack .binary64 (normalize .binary64 S (-(K : Int)) .positive)) = pastSafeBits := by
  have hP : (0 : Int) < 2 ^ K := Int.pow_pos (by decide)
  have hSp : 0 < S := by rw [hS]; exact Int.mul_pos (by decide) hP
  simp only [normalize]
  rw [show compare S 0 = .gt from Int.compare_eq_gt.mpr hSp]
  simp only
  rw [show S.toNat = 2 ^ 53 * 2 ^ K by rw [hS]; exact_mod_cast Int.toNat_natCast (2 ^ 53 * 2 ^ K), round_two53 K]
  have hp := pack_finite .positive (2 ^ 52) 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_ofBitVec, hp]
  rfl

/-- **The sum `2^53`.** Doubles of safe integers whose sum is `2^53` add to
the double `2^53`. -/
theorem add_two53 {x y : UInt64} {i j : Int} (hx : SafeInt x i) (hy : SafeInt y j)
    (hr : i + j = 2 ^ 53) : arithBits .add x y = pastSafeBits := by
  rw [arithBits_add]
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨h, hu⟩
  · have := hy.1; omega
  rcases model_safe_cases hy with ⟨rfl, t, hv⟩ | ⟨h', hv⟩
  · have := hx.1; omega
  rw [hu, hv]
  simp only [canonical, UnpackedFloat.add]
  have hl := log2_lt53 (by omega) hx.1
  have hl' := log2_lt53 (by omega) hy.1
  obtain ⟨K, hK⟩ : ∃ K : Nat, min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52) = -(K : Int) :=
    ⟨(-(min ((i.natAbs.log2 : Int) - 52) ((j.natAbs.log2 : Int) - 52))).toNat, by omega⟩
  simp only [decreaseExponent, hK]
  rw [shift_canonical i h hx.1 (by omega), shift_canonical j h' hy.1 (by omega)]
  exact normalize_two53 (by rw [← Int.add_mul, hr])

/-- The double `2^53` is no safe integer. -/
theorem pastSafe_not_safe (i : Int) : ¬ SafeInt pastSafeBits i := by
  intro hx
  have hb := bitsOfNat_finite hx.1
  have hv : pastSafeBits.toNat = 1076 * 2 ^ 52 := rfl
  rcases hx.2 with ⟨-, he⟩ | ⟨-, he⟩ <;> omega

theorem safeIntOfBits_pastSafe : safeIntOfBits pastSafeBits = none := by
  cases h : safeIntOfBits pastSafeBits with
  | none => rfl
  | some i => exact absurd (safeIntOfBits_sound h) (pastSafe_not_safe i)

/-- A safe integer in `[0, 2^32 − 1)` is the array index its double denotes. -/
theorem indexOfBits_safe {b : UInt64} {j : Int} (hb : SafeInt b j) (h0 : 0 ≤ j)
    (h1 : j < maxArrayLength) : indexOfBits b = some j.toNat := by
  rcases hb.2 with ⟨-, he⟩ | ⟨hle, he⟩
  · have : b = bitsOfNat j.natAbs := UInt64.toNat_inj.mp he
    have hm : ((maxArrayLength : Nat) : Int) = 4294967295 := rfl
    have h1' : j < 4294967295 := by omega
    rw [this, indexOfBits_bitsOfNat (by omega)]
    congr 1; omega
  · have hj : j = 0 := by omega
    subst hj
    have : b = 0x8000000000000000 := UInt64.toNat_inj.mp (by rw [he]; simp [bitsOfNat_zero])
    subst this; rfl

/-- A safe integer in `[0, 2^32 − 1]` is the array length its double denotes. -/
theorem lengthOfBits_safe {b : UInt64} {j : Int} (hb : SafeInt b j) (h0 : 0 ≤ j)
    (h1 : j ≤ maxArrayLength) : lengthOfBits b = some j.toNat := by
  rcases hb.2 with ⟨-, he⟩ | ⟨hle, he⟩
  · have : b = bitsOfNat j.natAbs := UInt64.toNat_inj.mp he
    rw [this, lengthOfBits_bitsOfNat (by omega)]
    congr 1; omega
  · have hj : j = 0 := by omega
    subst hj
    have : b = 0x8000000000000000 := UInt64.toNat_inj.mp (by rw [he]; simp [bitsOfNat_zero])
    subst this; rfl

/-! ## Floor, ceil, trunc decoders and exact integer-boundary division -/

/-- Exact mathematical floor of a finite IEEE-754 binary64 double when it fits
in the safe-integer range `|z| < 2^53`; `none` for NaN, infinities, or values
whose floor lies outside `(-2^53, 2^53)`. -/
def floorIntOfBits (x : UInt64) : Option Int :=
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  if e == 0x7ff then none
  else
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed := if negative then -mant else mant
    let shift : Int := (if e == 0 then 1 else (e : Int)) - 1075
    let z : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)
    if z.natAbs < 2 ^ 53 then some z else none

/-- Exact mathematical ceiling of a finite IEEE-754 binary64 double when it fits
in the safe-integer range `|z| < 2^53`. -/
def ceilIntOfBits (x : UInt64) : Option Int :=
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  if e == 0x7ff then none
  else
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed := if negative then -mant else mant
    let shift : Int := (if e == 0 then 1 else (e : Int)) - 1075
    let z : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))
    if z.natAbs < 2 ^ 53 then some z else none

/-- Exact mathematical truncation toward zero of a finite IEEE-754 binary64
double when it fits in the safe-integer range `|z| < 2^53`. -/
def truncIntOfBits (x : UInt64) : Option Int :=
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  if e == 0x7ff then none
  else
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed := if negative then -mant else mant
    let shift : Int := (if e == 0 then 1 else (e : Int)) - 1075
    let z : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)
    if z.natAbs < 2 ^ 53 then some z else none

theorem floorIntOfBits_range {x : UInt64} {z : Int} (h : floorIntOfBits x = some z) :
    z.natAbs < 2 ^ 53 := by
  unfold floorIntOfBits at h
  dsimp only at h
  by_cases he : (((x >>> 52 &&& 0x7ff).toNat == 0x7ff) = true)
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    let e := ((x >>> 52) &&& 0x7ff).toNat
    let m := (x &&& 0xfffffffffffff).toNat
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if x >>> 63 == 1 then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    let z0 : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)
    change (if z0.natAbs < 2 ^ 53 then some z0 else none) = some z at h
    by_cases hz : z0.natAbs < 2 ^ 53
    · rw [ite_eq_left hz] at h; injection h with h; subst h; exact hz
    · rw [ite_eq_right hz] at h; cases h

theorem ceilIntOfBits_range {x : UInt64} {z : Int} (h : ceilIntOfBits x = some z) :
    z.natAbs < 2 ^ 53 := by
  unfold ceilIntOfBits at h
  dsimp only at h
  by_cases he : (((x >>> 52 &&& 0x7ff).toNat == 0x7ff) = true)
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    let e := ((x >>> 52) &&& 0x7ff).toNat
    let m := (x &&& 0xfffffffffffff).toNat
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if x >>> 63 == 1 then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    let z0 : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))
    change (if z0.natAbs < 2 ^ 53 then some z0 else none) = some z at h
    by_cases hz : z0.natAbs < 2 ^ 53
    · rw [ite_eq_left hz] at h; injection h with h; subst h; exact hz
    · rw [ite_eq_right hz] at h; cases h

theorem truncIntOfBits_range {x : UInt64} {z : Int} (h : truncIntOfBits x = some z) :
    z.natAbs < 2 ^ 53 := by
  unfold truncIntOfBits at h
  dsimp only at h
  by_cases he : (((x >>> 52 &&& 0x7ff).toNat == 0x7ff) = true)
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    let e := ((x >>> 52) &&& 0x7ff).toNat
    let m := (x &&& 0xfffffffffffff).toNat
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if x >>> 63 == 1 then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    let z0 : Int := if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)
    change (if z0.natAbs < 2 ^ 53 then some z0 else none) = some z at h
    by_cases hz : z0.natAbs < 2 ^ 53
    · rw [ite_eq_left hz] at h; injection h with h; subst h; exact hz
    · rw [ite_eq_right hz] at h; cases h

private theorem ediv_mul_le_self {s d : Int} (hd : 0 < d) : s / d * d ≤ s := by
  have h1 := Int.emod_add_mul_ediv s d
  have h2 := Int.emod_nonneg s (by omega : d ≠ 0)
  rw [Int.mul_comm] at h1
  omega

private theorem lt_ediv_add_one_mul_self {s d : Int} (hd : 0 < d) : s < (s / d + 1) * d := by
  have h1 := Int.emod_add_mul_ediv s d
  have h2 := Int.emod_lt_of_pos s hd
  rw [Int.mul_comm] at h1
  rw [Int.add_mul, Int.one_mul]
  omega

private theorem ediv_unique_of_bounds {s d z : Int} (hd : 0 < d) (hlo : z * d ≤ s) (hhi : s < (z + 1) * d) :
    s / d = z := by
  have h1 := ediv_mul_le_self (s := s) hd
  have h2 := lt_ediv_add_one_mul_self (s := s) hd
  have h3 : z * d < (s / d + 1) * d := Int.lt_of_le_of_lt hlo h2
  have h4 : s / d * d < (z + 1) * d := Int.lt_of_le_of_lt h1 hhi
  have h5 : z < s / d + 1 := (Int.mul_lt_mul_right hd).mp h3
  have h6 : s / d < z + 1 := (Int.mul_lt_mul_right hd).mp h4
  omega

private theorem tdiv_of_ediv_nonneg {s d : Int} (hs : 0 ≤ s) : s.tdiv d = s / d :=
  Int.tdiv_eq_ediv_of_nonneg hs

private theorem tdiv_of_ediv_nonpos {s d : Int} (hs : s ≤ 0) : s.tdiv d = -((-s) / d) := by
  have h1 : (-s).tdiv d = (-s) / d := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [Int.neg_tdiv] at h1
  omega

theorem floorIntOfBits_of_doubleIntOrder {x : UInt64} {z : Int} (hz : z.natAbs < 2 ^ 53)
    (hlo : doubleIntOrder x z = some .eq ∨ doubleIntOrder x z = some .gt)
    (hhi : doubleIntOrder x (z + 1) = some .lt) :
    floorIntOfBits x = some z := by
  unfold floorIntOfBits
  unfold doubleIntOrder at hlo hhi
  dsimp only at hlo hhi ⊢
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  by_cases he : ((e == 0x7ff) = true)
  · rw [ite_eq_left he] at hlo hhi
    by_cases hm : ((m != 0) = true)
    · rw [ite_eq_left hm] at hhi; cases hhi
    · rw [ite_eq_right hm] at hlo hhi
      by_cases hn : (negative = true)
      · rw [ite_eq_left hn] at hlo; rcases hlo with h | h <;> cases h
      · rw [ite_eq_right hn] at hhi; cases hhi
  · rw [ite_eq_right he] at hlo hhi ⊢
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if negative then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)) else none) = some z
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .eq ∨
        (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .gt at hlo
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) (z + 1))
        else some (compare signed ((z + 1) * 2 ^ (-shift).toNat))) = some .lt at hhi
    by_cases hsh : 0 ≤ shift
    · rw [ite_eq_left hsh] at hlo hhi ⊢
      have hge : z ≤ signed * 2 ^ shift.toNat := by
        rcases hlo with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_gt] at h; omega
      rw [Option.some.injEq, Int.compare_eq_lt] at hhi
      have heq : signed * 2 ^ shift.toNat = z := by omega
      rw [heq, ite_eq_left hz]
    · rw [ite_eq_right hsh] at hlo hhi ⊢
      have hd : (0 : Int) < (2 : Int) ^ (-shift).toNat := Int.pow_pos (by decide)
      have hge : z * 2 ^ (-shift).toNat ≤ signed := by
        rcases hlo with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_gt] at h; omega
      rw [Option.some.injEq, Int.compare_eq_lt] at hhi
      have hf := ediv_unique_of_bounds hd hge hhi
      rw [hf, ite_eq_left hz]

theorem ceilIntOfBits_of_doubleIntOrder {x : UInt64} {z : Int} (hz : z.natAbs < 2 ^ 53)
    (hlo : doubleIntOrder x (z - 1) = some .gt)
    (hhi : doubleIntOrder x z = some .eq ∨ doubleIntOrder x z = some .lt) :
    ceilIntOfBits x = some z := by
  unfold ceilIntOfBits
  unfold doubleIntOrder at hlo hhi
  dsimp only at hlo hhi ⊢
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  by_cases he : ((e == 0x7ff) = true)
  · rw [ite_eq_left he] at hlo hhi
    by_cases hm : ((m != 0) = true)
    · rw [ite_eq_left hm] at hlo; cases hlo
    · rw [ite_eq_right hm] at hlo hhi
      by_cases hn : (negative = true)
      · rw [ite_eq_left hn] at hlo; cases hlo
      · rw [ite_eq_right hn] at hhi; rcases hhi with h | h <;> cases h
  · rw [ite_eq_right he] at hlo hhi ⊢
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if negative then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))) else none) = some z
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) (z - 1))
        else some (compare signed ((z - 1) * 2 ^ (-shift).toNat))) = some .gt at hlo
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .eq ∨
        (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .lt at hhi
    by_cases hsh : 0 ≤ shift
    · rw [ite_eq_left hsh] at hlo hhi ⊢
      rw [Option.some.injEq, Int.compare_eq_gt] at hlo
      have hle : signed * 2 ^ shift.toNat ≤ z := by
        rcases hhi with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_lt] at h; omega
      have heq : signed * 2 ^ shift.toNat = z := by omega
      rw [heq, ite_eq_left hz]
    · rw [ite_eq_right hsh] at hlo hhi ⊢
      have hd : (0 : Int) < (2 : Int) ^ (-shift).toNat := Int.pow_pos (by decide)
      rw [Option.some.injEq, Int.compare_eq_gt] at hlo
      have hle : signed ≤ z * 2 ^ (-shift).toNat := by
        rcases hhi with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_lt] at h; omega
      have h1 : (-z) * 2 ^ (-shift).toNat ≤ -signed := by rw [Int.neg_mul]; omega
      have h2 : -signed < (-z + 1) * 2 ^ (-shift).toNat := by
        have : (z - 1) * (2 : Int) ^ (-shift).toNat = -((-z + 1) * (2 : Int) ^ (-shift).toNat) := by
          rw [← Int.neg_mul]; congr 1; omega
        omega
      have hf := ediv_unique_of_bounds hd h1 h2
      rw [hf, Int.neg_neg, ite_eq_left hz]

theorem truncIntOfBits_of_doubleIntOrder_nonneg {x : UInt64} {z : Int} (hz : z.natAbs < 2 ^ 53)
    (h0 : 0 ≤ z)
    (hlo : doubleIntOrder x z = some .eq ∨ doubleIntOrder x z = some .gt)
    (hhi : doubleIntOrder x (z + 1) = some .lt) :
    truncIntOfBits x = some z := by
  have hfl := floorIntOfBits_of_doubleIntOrder hz hlo hhi
  unfold truncIntOfBits
  unfold floorIntOfBits at hfl
  unfold doubleIntOrder at hlo
  dsimp only at hfl hlo ⊢
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  by_cases he : ((e == 0x7ff) = true)
  · rw [ite_eq_left he] at hfl; cases hfl
  · rw [ite_eq_right he] at hfl hlo ⊢
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if negative then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)) else none) = some z
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed / (2 ^ (-shift).toNat : Int)) else none) = some z at hfl
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .eq ∨
        (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .gt at hlo
    by_cases hsh : 0 ≤ shift
    · rw [ite_eq_left hsh] at hfl ⊢; exact hfl
    · rw [ite_eq_right hsh] at hfl hlo ⊢
      have hd : (0 : Int) < (2 : Int) ^ (-shift).toNat := Int.pow_pos (by decide)
      have hs : 0 ≤ signed := by
        have hzd : 0 ≤ z * (2 : Int) ^ (-shift).toNat := Int.mul_nonneg h0 (by omega)
        rcases hlo with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_gt] at h; omega
      rw [tdiv_of_ediv_nonneg hs]
      exact hfl

theorem truncIntOfBits_of_doubleIntOrder_nonpos {x : UInt64} {z : Int} (hz : z.natAbs < 2 ^ 53)
    (h0 : z ≤ 0)
    (hlo : doubleIntOrder x (z - 1) = some .gt)
    (hhi : doubleIntOrder x z = some .eq ∨ doubleIntOrder x z = some .lt) :
    truncIntOfBits x = some z := by
  have hcl := ceilIntOfBits_of_doubleIntOrder hz hlo hhi
  unfold truncIntOfBits
  unfold ceilIntOfBits at hcl
  unfold doubleIntOrder at hhi
  dsimp only at hcl hhi ⊢
  let e := ((x >>> 52) &&& 0x7ff).toNat
  let m := (x &&& 0xfffffffffffff).toNat
  let negative := x >>> 63 == 1
  by_cases he : ((e == 0x7ff) = true)
  · rw [ite_eq_left he] at hcl; cases hcl
  · rw [ite_eq_right he] at hcl hhi ⊢
    let mant : Int := if e == 0 then m else m + 2 ^ 52
    let signed : Int := if negative then -mant else mant
    let shift : Int := (if e == 0 then (1 : Int) else (e : Int)) - 1075
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else signed.tdiv (2 ^ (-shift).toNat : Int)) else none) = some z
    change (if (if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))).natAbs < 2 ^ 53
        then some (if 0 ≤ shift then signed * 2 ^ shift.toNat else -((-signed) / (2 ^ (-shift).toNat : Int))) else none) = some z at hcl
    change (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .eq ∨
        (if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) z)
        else some (compare signed (z * 2 ^ (-shift).toNat))) = some .lt at hhi
    by_cases hsh : 0 ≤ shift
    · rw [ite_eq_left hsh] at hcl ⊢; exact hcl
    · rw [ite_eq_right hsh] at hcl hhi ⊢
      have hd : (0 : Int) < (2 : Int) ^ (-shift).toNat := Int.pow_pos (by decide)
      have hs : signed ≤ 0 := by
        have hzd : z * (2 : Int) ^ (-shift).toNat ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h0 (by omega)
        rcases hhi with h | h <;> rw [Option.some.injEq] at h
        · rw [Int.compare_eq_eq] at h; omega
        · rw [Int.compare_eq_lt] at h; omega
      rw [tdiv_of_ediv_nonpos hs]
      exact hcl

theorem arithBits_div (x y : UInt64) :
    arithBits .div x y = UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.div .binary64 (Float.ofBits x).toModel.unpack (Float.ofBits y).toModel.unpack)) := rfl

private theorem uint64_shr_toNat (x : UInt64) (k : Nat) (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight]
  have hk1 : (UInt64.ofNat k).toNat % 64 = k := by
    have hlt : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
    have h1 : (UInt64.ofNat k).toNat = k % 2 ^ 64 := by
      change (OfNat.ofNat k : UInt64).toNat = k % 2 ^ 64
      exact UInt64.toNat_ofNat
    rw [h1, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
  rw [hk1, Nat.shiftRight_eq_div_pow]

private theorem doubleIntOrder_of_packed_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m)
    (hm1 : 2 ^ 52 ≤ m) (hm2 : m < 2 ^ 53) (he1 : 1 ≤ e + 1075) (he2 : e + 1075 ≤ 2046)
    (he0 : e ≤ 0) (n : Int) :
    doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.finite s m e h))) n =
      some (compare (if s == .negative then -(m : Int) else (m : Int)) (n * 2 ^ (-e).toNat)) := by
  have hp := pack_finite s m e h hm1 hm2 he1 he2
  let x := UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.finite s m e h))
  have hx : x.toNat = s.toBitVec.toNat * 2 ^ 63 + (e + 1075).toNat * 2 ^ 52 + (m - 2 ^ 52) := by
    simp only [x, UInt64.toNat_ofBitVec, hp]
  have hsBit : s.toBitVec.toNat = if s == .negative then 1 else 0 := by cases s <;> rfl
  have hE : ((x >>> 52) &&& 0x7ff).toNat = (e + 1075).toNat := by
    rw [UInt64.toNat_and, show (52 : UInt64) = UInt64.ofNat 52 from rfl, uint64_shr_toNat x 52 (by decide),
      show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx, hsBit]
    cases s <;> simp <;> omega
  have hM : (x &&& 0xfffffffffffff).toNat = m - 2 ^ 52 := by
    rw [UInt64.toNat_and, show (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hx, hsBit]
    cases s <;> simp <;> omega
  have hNeg : (x >>> 63 == 1) = (s == .negative) := by
    have hshr : (x >>> 63).toNat = s.toBitVec.toNat := by
      rw [show (63 : UInt64) = UInt64.ofNat 63 from rfl, uint64_shr_toNat x 63 (by decide), hx, hsBit]
      cases s <;> simp <;> omega
    cases s with
    | positive =>
      have h0 : (x >>> 63).toNat = 0 := by rw [hshr]; rfl
      have hne : x >>> 63 ≠ 1 := fun hc => by rw [hc] at h0; exact absurd h0 (by decide)
      have hsf : (Sign.positive == Sign.negative) = false := rfl
      simp [hne, hsf]
    | negative =>
      have h1 : (x >>> 63).toNat = 1 := by rw [hshr]; rfl
      have heq : x >>> 63 = 1 := UInt64.toNat_inj.mp h1
      simp [heq]
  unfold doubleIntOrder
  change (let e' := ((x >>> 52) &&& 0x7ff).toNat; let m' := (x &&& 0xfffffffffffff).toNat;
    let negative := x >>> 63 == 1;
    if e' == 0x7ff then if m' != 0 then none else some (if negative then .lt else .gt)
    else let mant : Int := if e' == 0 then m' else m' + 2 ^ 52;
      let signed := if negative then -mant else mant;
      let shift : Int := (if e' == 0 then 1 else (e' : Int)) - 1075;
      if 0 ≤ shift then some (compare (signed * 2 ^ shift.toNat) n)
      else some (compare signed (n * 2 ^ (-shift).toNat))) = _
  simp only [hE, hM, hNeg]
  have hne1 : ((e + 1075).toNat == 0x7ff) = false := by simp; omega
  have hne0 : ((e + 1075).toNat == 0) = false := by simp; omega
  simp only [hne1, hne0, Bool.false_eq_true, ite_false]
  have hshift : ((e + 1075).toNat : Int) - 1075 = e := by omega
  have hm' : ((m - 2 ^ 52 : Nat) : Int) + 2 ^ 52 = (m : Int) := by omega
  rw [hshift, hm']
  by_cases hz : e = 0
  · subst hz
    simp only [Int.le_refl, ite_true, Int.toNat_zero, Int.neg_zero, Int.pow_zero, Int.mul_one]
  · have hlt : ¬ (0 ≤ e) := by omega
    rw [ite_eq_right hlt]

private theorem accuracyOfFraction_scale (r b k : Nat) :
    accuracyOfFraction (r * 2 ^ k) (b * 2 ^ k) = accuracyOfFraction r b := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold accuracyOfFraction
  by_cases hr : r = 0
  · subst hr; simp
  · have hne : r * 2 ^ k ≠ 0 := Nat.mul_ne_zero hr (by omega)
    rw [ite_eq_right hne, ite_eq_right hr]
    congr 1
    rcases Nat.lt_trichotomy (2 * r) b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h hp)]
    · rw [Nat.compare_eq_eq.mpr h, Nat.compare_eq_eq.mpr (by rw [← Nat.mul_assoc, h])]
    · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h hp)]

private theorem shiftRightOne_accuracy_div (q r b : Nat) (hr : r < b) :
    (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r b) >>> 1).accuracy =
      accuracyOfFraction (q % 2 * b + r) (2 * b) := by
  have hb : 0 < b := by omega
  change (ExtendedMantissa.shiftRightOne (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction r b))).accuracy = _
  by_cases hq : q % 2 = 0
  · by_cases hr0 : r = 0
    · subst hr0
      simp [accuracyOfFraction, ExtendedMantissa.ofMantissaAndAccuracy, ExtendedMantissa.shiftRightOne,
        ExtendedMantissa.accuracy, hq]
    · have hlt : 2 * r < 2 * b := by omega
      have hacc : accuracyOfFraction (q % 2 * b + r) (2 * b) = .inexact .lt := by
        simp [accuracyOfFraction, hq, hr0, Nat.compare_eq_lt.mpr hlt]
      rw [hacc]
      have hlhs : accuracyOfFraction r b = .inexact (compare (2 * r) b) := by
        simp [accuracyOfFraction, hr0]
      rw [hlhs]
      cases compare (2 * r) b <;>
        simp [ExtendedMantissa.ofMantissaAndAccuracy, ExtendedMantissa.shiftRightOne,
          ExtendedMantissa.accuracy, hq]
  · have hq1 : q % 2 = 1 := by omega
    by_cases hr0 : r = 0
    · subst hr0
      have hacc : accuracyOfFraction (q % 2 * b + 0) (2 * b) = .inexact .eq := by
        rw [accuracyOfFraction, hq1, Nat.one_mul, Nat.add_zero, ite_eq_right (by omega : b ≠ 0),
          Nat.compare_eq_eq.mpr rfl]
      rw [hacc]
      simp [accuracyOfFraction, ExtendedMantissa.ofMantissaAndAccuracy, ExtendedMantissa.shiftRightOne,
        ExtendedMantissa.accuracy, hq1]
    · have hgt : 2 * b < 2 * (b + r) := by omega
      have hacc : accuracyOfFraction (q % 2 * b + r) (2 * b) = .inexact .gt := by
        rw [accuracyOfFraction, hq1, Nat.one_mul, ite_eq_right (by omega : b + r ≠ 0),
          Nat.compare_eq_gt.mpr hgt]
      rw [hacc]
      have hlhs : accuracyOfFraction r b = .inexact (compare (2 * r) b) := by
        simp [accuracyOfFraction, hr0]
      rw [hlhs]
      cases compare (2 * r) b <;>
        simp [ExtendedMantissa.ofMantissaAndAccuracy, ExtendedMantissa.shiftRightOne,
          ExtendedMantissa.accuracy, hq1]

private theorem roundToNearestEven_bounds (u : Nat) (acc : Accuracy) :
    u ≤ acc.roundToNearestEven u ∧ acc.roundToNearestEven u ≤ u + 1 := by
  cases acc with
  | exact => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | inexact o =>
    cases o with
    | lt => exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    | eq => unfold Accuracy.roundToNearestEven; dsimp only; exact ⟨Nat.le_add_right _ _, by omega⟩
    | gt => exact ⟨Nat.le_succ _, Nat.le_refl _⟩

private theorem div_round_compare_nat {a b k : Nat} (ha : a < 2 ^ 53) (hb : 0 < b)
    (hu1 : 2 ^ 52 ≤ a * 2 ^ k / b) (N : Nat) :
    compare ((accuracyOfFraction (a * 2 ^ k % b) b).roundToNearestEven (a * 2 ^ k / b)) (N * 2 ^ k) =
      compare a (N * b) := by
  let u := a * 2 ^ k / b
  let r := a * 2 ^ k % b
  have hdiv : a * 2 ^ k = u * b + r := by
    have := Nat.div_add_mod (a * 2 ^ k) b; rw [Nat.mul_comm] at this; exact this.symm
  have hrlt : r < b := Nat.mod_lt _ hb
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hb_lt : b < 2 * 2 ^ k := by
    have h1 : 2 ^ 52 * b ≤ u * b := Nat.mul_le_mul_right b hu1
    have h2 : u * b ≤ a * 2 ^ k := by omega
    have h3 : a * 2 ^ k < 2 ^ 53 * 2 ^ k := Nat.mul_lt_mul_of_pos_right ha hpk
    have h4 : 2 ^ 52 * b < 2 ^ 52 * (2 * 2 ^ k) := by
      have : 2 ^ 53 * 2 ^ k = 2 ^ 52 * (2 * 2 ^ k) := by
        rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_left h4
  have hround_bounds := roundToNearestEven_bounds u (accuracyOfFraction r b)
  rcases Nat.lt_trichotomy a (N * b) with hlt | heq | hgt
  · rw [Nat.compare_eq_lt.mpr hlt, Nat.compare_eq_lt]
    have h1 : a * 2 ^ k + 2 ^ k ≤ N * 2 ^ k * b := by
      have : (a + 1) * 2 ^ k ≤ (N * b) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have hcomm : N * b * 2 ^ k = N * 2 ^ k * b := by ac_rfl
      omega
    have hu_lt : u < N * 2 ^ k := by
      by_cases h : u < N * 2 ^ k
      · exact h
      · have : N * 2 ^ k * b ≤ u * b := Nat.mul_le_mul_right b (by omega)
        omega
    by_cases hgap : u + 1 < N * 2 ^ k
    · change (accuracyOfFraction r b).roundToNearestEven u < N * 2 ^ k; omega
    · have hu_eq : N * 2 ^ k = u + 1 := by omega
      rw [hu_eq, Nat.add_mul, Nat.one_mul] at h1
      have h2r : 2 * r < b := by omega
      change (accuracyOfFraction r b).roundToNearestEven u < N * 2 ^ k
      unfold accuracyOfFraction Accuracy.roundToNearestEven
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0]; omega
      · rw [ite_eq_right hr0, Nat.compare_eq_lt.mpr h2r]; dsimp only; omega
  · rw [Nat.compare_eq_eq.mpr heq, Nat.compare_eq_eq]
    have h1 : a * 2 ^ k = (N * 2 ^ k) * b := by rw [heq]; ac_rfl
    have hu_eq : u = N * 2 ^ k := by simp only [u, h1, Nat.mul_div_cancel _ hb]
    have hr_eq : r = 0 := by simp only [r, h1, Nat.mul_mod_left]
    change (accuracyOfFraction r b).roundToNearestEven u = N * 2 ^ k
    simp [accuracyOfFraction, Accuracy.roundToNearestEven, hr_eq, hu_eq]
  · rw [Nat.compare_eq_gt.mpr hgt, Nat.compare_eq_gt]
    have h1 : N * 2 ^ k * b + 2 ^ k ≤ a * 2 ^ k := by
      have : (N * b + 1) * 2 ^ k ≤ a * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have hcomm : N * b * 2 ^ k = N * 2 ^ k * b := by ac_rfl
      omega
    have hu_ge : N * 2 ^ k ≤ u := by
      by_cases h : N * 2 ^ k ≤ u
      · exact h
      · have : (u + 1) * b ≤ N * 2 ^ k * b := Nat.mul_le_mul_right b (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    by_cases hgt' : N * 2 ^ k < u
    · change N * 2 ^ k < (accuracyOfFraction r b).roundToNearestEven u; omega
    · have hu_eq : u = N * 2 ^ k := by omega
      rw [hu_eq] at hdiv
      have h2r : b < 2 * r := by omega
      have hr0 : r ≠ 0 := by omega
      change N * 2 ^ k < (accuracyOfFraction r b).roundToNearestEven u
      unfold accuracyOfFraction Accuracy.roundToNearestEven
      rw [ite_eq_right hr0, Nat.compare_eq_gt.mpr h2r]; dsimp only; omega

private theorem div_canonical_doubleIntOrder {a b : Int} (ha : a ≠ 0) (hb : 0 < b)
    (ha53 : a.natAbs < 2 ^ 53) (hb53 : b.natAbs < 2 ^ 53) (n : Int) :
    doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.div .binary64 (canonical a ha ha53) (canonical b (by omega) hb53)))) n =
      some (compare a (n * b)) := by
  have ha0 : 0 < a.natAbs := by omega
  have hb0 : 0 < b.natAbs := by omega
  have hla := log2_lt53 ha0 ha53
  have hlb := log2_lt53 hb0 hb53
  let s := signOfBit (decide (a < 0))
  have hs_div : s / signOfBit (decide (b < 0)) = s := by
    rw [show decide (b < 0) = false from by simp; omega]
    cases s <;> rfl
  have hs_neg : (s == .negative) = decide (a < 0) := by
    simp only [s, signOfBit]; by_cases h : a < 0 <;> simp [h]
  let m₁ := a.natAbs * 2 ^ (52 - a.natAbs.log2)
  let e₁ : Int := (a.natAbs.log2 : Int) - 52
  let m₂ := b.natAbs * 2 ^ (52 - b.natAbs.log2)
  let e₂ : Int := (b.natAbs.log2 : Int) - 52
  have hm₁_log : m₁.log2 = 52 := canon_log2 ha0 ha53
  have hm₂_log : m₂.log2 = 52 := canon_log2 hb0 hb53
  have hm₁_lo : 2 ^ 52 ≤ m₁ := by
    have := Nat.log2_self_le (n := m₁) (by have := canon_pos ha0 ha53; omega)
    rw [hm₁_log] at this; exact this
  have hm₁_hi : m₁ < 2 ^ 53 :=
    (Nat.log2_lt (n := m₁) (k := 53) (by have := canon_pos ha0 ha53; omega)).mp (by omega)
  have hm₂_lo : 2 ^ 52 ≤ m₂ := by
    have := Nat.log2_self_le (n := m₂) (by have := canon_pos hb0 hb53; omega)
    rw [hm₂_log] at this; exact this
  have hm₂_hi : m₂ < 2 ^ 53 :=
    (Nat.log2_lt (n := m₂) (k := 53) (by have := canon_pos hb0 hb53; omega)).mp (by omega)
  have hte1 : totalExponent m₁ e₁ = (a.natAbs.log2 : Int) + 1 := by
    simp only [totalExponent, hm₁_log, e₁]; omega
  have hte2 : totalExponent m₂ e₂ = (b.natAbs.log2 : Int) + 1 := by
    simp only [totalExponent, hm₂_log, e₂]; omega
  have htarget : min (e₁ - e₂) (Format.targetExponent .binary64 (totalExponent m₁ e₁ - totalExponent m₂ e₂)) =
      (a.natAbs.log2 : Int) - (b.natAbs.log2 : Int) - 53 := by
    rw [hte1, hte2]
    simp only [Format.targetExponent, Format.mantissaBits, Format.minExponent, e₁, e₂]
    omega
  have hshift : (e₁ - e₂ - ((a.natAbs.log2 : Int) - (b.natAbs.log2 : Int) - 53)).toNat = 53 := by
    simp only [e₁, e₂]; omega
  have hdiv_eq : UnpackedFloat.div .binary64 (canonical a ha ha53) (canonical b (by omega) hb53) =
      roundWithAccuracy .binary64 s (m₁ * 2 ^ 53 / m₂)
        ((a.natAbs.log2 : Int) - (b.natAbs.log2 : Int) - 53)
        (accuracyOfFraction (m₁ * 2 ^ 53 % m₂) m₂) := by
    change roundWithAccuracy .binary64 (s / signOfBit (decide (b < 0)))
      ((m₁ <<< (e₁ - e₂ - min (e₁ - e₂) (Format.targetExponent .binary64 (totalExponent m₁ e₁ - totalExponent m₂ e₂))).toNat) / m₂)
      (min (e₁ - e₂) (Format.targetExponent .binary64 (totalExponent m₁ e₁ - totalExponent m₂ e₂)))
      (accuracyOfFraction
        ((m₁ <<< (e₁ - e₂ - min (e₁ - e₂) (Format.targetExponent .binary64 (totalExponent m₁ e₁ - totalExponent m₂ e₂))).toNat) % m₂) m₂) = _
    rw [hs_div, htarget, hshift, Nat.shiftLeft_eq]
  rw [hdiv_eq]
  let q := m₁ * 2 ^ 53 / m₂
  let rem := m₁ * 2 ^ 53 % m₂
  let e0 : Int := (a.natAbs.log2 : Int) - (b.natAbs.log2 : Int) - 53
  have hq_lo : 2 ^ 52 ≤ q := by
    have : 2 ^ 52 * m₂ ≤ m₁ * 2 ^ 53 := by
      have h1 : 2 ^ 52 * m₂ < 2 ^ 52 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_left hm₂_hi (by decide)
      have h2 : 2 ^ 52 * 2 ^ 53 ≤ m₁ * 2 ^ 53 := Nat.mul_le_mul_right (2 ^ 53) hm₁_lo
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hq_hi : q < 2 ^ 54 := by
    refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
    have h1 : m₁ * 2 ^ 53 < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right hm₁_hi (by decide)
    have h2 : 2 ^ 54 * 2 ^ 52 ≤ 2 ^ 54 * m₂ := Nat.mul_le_mul_left (2 ^ 54) hm₂_lo
    have h3 : (2 ^ 53 : Nat) * 2 ^ 53 = 2 ^ 54 * 2 ^ 52 := by decide
    omega
  have hfinish : ∀ (k : Nat) (rnd : Nat),
      k ≤ 105 →
      2 ^ 52 ≤ a.natAbs * 2 ^ k / b.natAbs →
      a.natAbs * 2 ^ k / b.natAbs < 2 ^ 53 →
      rnd = (accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs).roundToNearestEven (a.natAbs * 2 ^ k / b.natAbs) →
      (let (fEM, fE) := shiftToTargetExponent .binary64 rnd (-(k : Int)) .exact
       doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64
         (if h : fEM.mantissa = 0 then .zero s else .finite s fEM.mantissa fE (Nat.pos_of_ne_zero h)))) n =
         some (compare a (n * b))) := by
    intro k rnd hk hu1 hu2 hrnd
    have hrnd_b := roundToNearestEven_bounds (a.natAbs * 2 ^ k / b.natAbs)
      (accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs)
    have hrnd_lo : 2 ^ 52 ≤ rnd := by rw [hrnd]; omega
    have hrnd_hi : rnd ≤ 2 ^ 53 := by rw [hrnd]; omega
    have hcmp_nat : ∀ N : Nat, compare rnd (N * 2 ^ k) = compare a.natAbs (N * b.natAbs) := by
      intro N; rw [hrnd]; exact div_round_compare_nat ha53 hb0 hu1 N
    have hcmp_int : compare (if s == .negative then -(rnd : Int) else (rnd : Int)) (n * 2 ^ k) = compare a (n * b) := by
      rw [hs_neg]
      by_cases haneg : a < 0
      · simp only [haneg, decide_true, ite_true]
        by_cases hnneg : n < 0
        · have hN := hcmp_nat n.natAbs
          have hnb : ((n.natAbs * b.natAbs : Nat) : Int) = -(n * b) := by
            rw [Int.natCast_mul, show (n.natAbs : Int) = -n by omega, show (b.natAbs : Int) = b by omega, Int.neg_mul]
          have hnk : ((n.natAbs * 2 ^ k : Nat) : Int) = -(n * (2 : Int) ^ k) := by
            rw [Int.natCast_mul, Int.natCast_pow, show (n.natAbs : Int) = -n by omega, Int.neg_mul]; rfl
          rcases Int.lt_trichotomy a (n * b) with hl | he | hg
          · rw [Int.compare_eq_lt.mpr hl]
            have : (n.natAbs * b.natAbs : Nat) < a.natAbs := by omega
            rw [Nat.compare_eq_gt.mpr this] at hN
            have : n.natAbs * 2 ^ k < rnd := Nat.compare_eq_gt.mp hN
            exact Int.compare_eq_lt.mpr (by omega)
          · rw [Int.compare_eq_eq.mpr he]
            have : a.natAbs = n.natAbs * b.natAbs := by omega
            rw [Nat.compare_eq_eq.mpr this] at hN
            have : rnd = n.natAbs * 2 ^ k := Nat.compare_eq_eq.mp hN
            exact Int.compare_eq_eq.mpr (by omega)
          · rw [Int.compare_eq_gt.mpr hg]
            have : a.natAbs < n.natAbs * b.natAbs := by omega
            rw [Nat.compare_eq_lt.mpr this] at hN
            have : rnd < n.natAbs * 2 ^ k := Nat.compare_eq_lt.mp hN
            exact Int.compare_eq_gt.mpr (by omega)
        · have hnb : 0 ≤ n * b := Int.mul_nonneg (by omega) (by omega)
          have hnk : 0 ≤ n * (2 : Int) ^ k := Int.mul_nonneg (by omega) (by exact_mod_cast Nat.zero_le _)
          rw [Int.compare_eq_lt.mpr (by omega), Int.compare_eq_lt.mpr (by omega)]
      · simp only [haneg, decide_false, Bool.false_eq_true, ite_false]
        by_cases hnneg : n < 0
        · have hnb : n * b < 0 := Int.mul_neg_of_neg_of_pos hnneg hb
          have hnk : n * (2 : Int) ^ k < 0 := Int.mul_neg_of_neg_of_pos hnneg (Int.pow_pos (by decide))
          rw [Int.compare_eq_gt.mpr (by omega), Int.compare_eq_gt.mpr (by omega)]
        · have hN := hcmp_nat n.natAbs
          have hnb : ((n.natAbs * b.natAbs : Nat) : Int) = n * b := by
            rw [Int.natCast_mul, show (n.natAbs : Int) = n by omega, show (b.natAbs : Int) = b by omega]
          have hnk : ((n.natAbs * 2 ^ k : Nat) : Int) = n * (2 : Int) ^ k := by
            rw [Int.natCast_mul, Int.natCast_pow, show (n.natAbs : Int) = n by omega]; rfl
          rcases Int.lt_trichotomy a (n * b) with hl | he | hg
          · rw [Int.compare_eq_lt.mpr hl]
            have : a.natAbs < n.natAbs * b.natAbs := by omega
            rw [Nat.compare_eq_lt.mpr this] at hN
            have : rnd < n.natAbs * 2 ^ k := Nat.compare_eq_lt.mp hN
            exact Int.compare_eq_lt.mpr (by omega)
          · rw [Int.compare_eq_eq.mpr he]
            have : a.natAbs = n.natAbs * b.natAbs := by omega
            rw [Nat.compare_eq_eq.mpr this] at hN
            have : rnd = n.natAbs * 2 ^ k := Nat.compare_eq_eq.mp hN
            exact Int.compare_eq_eq.mpr (by omega)
          · rw [Int.compare_eq_gt.mpr hg]
            have : n.natAbs * b.natAbs < a.natAbs := by omega
            rw [Nat.compare_eq_gt.mpr this] at hN
            have : n.natAbs * 2 ^ k < rnd := Nat.compare_eq_gt.mp hN
            exact Int.compare_eq_gt.mpr (by omega)
    by_cases hovf : rnd < 2 ^ 53
    · have hl : rnd.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨hrnd_lo, hovf⟩
      have hst : shiftToTargetExponent .binary64 rnd (-(k : Int)) .exact =
          (ExtendedMantissa.ofMantissaAndAccuracy rnd .exact, -(k : Int)) := by
        have ht : Format.targetExponent .binary64 (totalExponent rnd (-(k : Int))) = -(k : Int) := by
          simp only [Format.targetExponent, totalExponent, hl, Format.mantissaBits, Format.minExponent]
          omega
        simp only [shiftToTargetExponent, ht, shiftToExponent,
          show (-(k : Int) - -(k : Int)).toNat = 0 by omega, Int.ofNat_zero, Int.add_zero]
        rfl
      simp only [hst, ExtendedMantissa.ofMantissaAndAccuracy, show rnd ≠ 0 by omega, dite_false]
      rw [doubleIntOrder_of_packed_finite s rnd (-(k : Int)) (by omega) hrnd_lo hovf (by omega) (by omega) (by omega) n]
      simp only [Int.neg_neg, Int.toNat_natCast, hcmp_int]
    · have hrnd_eq : rnd = 2 ^ 53 := by omega
      have hl : rnd.log2 = 53 := by rw [hrnd_eq]; exact Nat.log2_two_pow
      have hst : shiftToTargetExponent .binary64 rnd (-(k : Int)) .exact =
          (⟨2 ^ 52, false, false⟩, -(k : Int) + 1) := by
        have ht : Format.targetExponent .binary64 (totalExponent rnd (-(k : Int))) = -(k : Int) + 1 := by
          simp only [Format.targetExponent, totalExponent, hl, Format.mantissaBits, Format.minExponent]
          omega
        simp only [shiftToTargetExponent, ht, shiftToExponent,
          show (-(k : Int) + 1 - -(k : Int)).toNat = 1 by omega]
        simp only [hrnd_eq, Int.ofNat_one, Prod.mk.injEq, and_true]
        rfl
      simp only [hst, show (2 ^ 52 : Nat) ≠ 0 by decide, dite_false]
      by_cases hk0 : k = 0
      · subst hk0
        have h252 : 2 ^ 52 ≤ a.natAbs / b.natAbs := by simpa using hu1
        have hb1 : b.natAbs = 1 := by
          by_cases h1 : b.natAbs = 1
          · exact h1
          · have hb2 : 2 ≤ b.natAbs := by omega
            have : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left hb2 (by omega)
            omega
        rw [hb1] at hrnd
        simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.div_one, accuracyOfFraction,
          ite_true, Accuracy.roundToNearestEven] at hrnd
        omega
      · have he0' : -(k : Int) + 1 ≤ 0 := by omega
        rw [doubleIntOrder_of_packed_finite s (2 ^ 52) (-(k : Int) + 1) (by decide) (by decide) (by decide)
          (by omega) (by omega) he0' n]
        have hpow : (-( -(k : Int) + 1)).toNat = k - 1 := by omega
        rw [hpow, ← hcmp_int, hrnd_eq]
        have h2k : (2 : Int) ^ k = (2 : Int) ^ (k - 1) * 2 := by
          rw [← Int.pow_succ]; congr 1; omega
        have h253 : ((2 ^ 53 : Nat) : Int) = ((2 ^ 52 : Nat) : Int) * 2 := by decide
        cases s with
        | positive =>
          simp only [show (Sign.positive == Sign.negative) = false from rfl, Bool.false_eq_true, ite_false]
          rw [h253, h2k, ← Int.mul_assoc]
          rcases Int.lt_trichotomy ((2 ^ 52 : Nat) : Int) (n * 2 ^ (k - 1)) with h | h | h
          · rw [Int.compare_eq_lt.mpr h, Int.compare_eq_lt.mpr (by omega)]
          · rw [Int.compare_eq_eq.mpr h, Int.compare_eq_eq.mpr (by omega)]
          · rw [Int.compare_eq_gt.mpr h, Int.compare_eq_gt.mpr (by omega)]
        | negative =>
          simp only [beq_self_eq_true, ite_true]
          rw [h253, h2k, ← Int.mul_assoc, ← Int.neg_mul]
          rcases Int.lt_trichotomy (-((2 ^ 52 : Nat) : Int)) (n * 2 ^ (k - 1)) with h | h | h
          · rw [Int.compare_eq_lt.mpr h, Int.compare_eq_lt.mpr (by omega)]
          · rw [Int.compare_eq_eq.mpr h, Int.compare_eq_eq.mpr (by omega)]
          · rw [Int.compare_eq_gt.mpr h, Int.compare_eq_gt.mpr (by omega)]
  by_cases hq53 : q < 2 ^ 53
  · have hql : q.log2 = 52 := (Nat.log2_eq_iff (by omega)).mpr ⟨hq_lo, hq53⟩
    have hst1 : shiftToTargetExponent .binary64 q e0 (accuracyOfFraction rem m₂) =
        (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction rem m₂), e0) := by
      have ht : Format.targetExponent .binary64 (totalExponent q e0) = e0 := by
        simp only [Format.targetExponent, totalExponent, hql, Format.mantissaBits, Format.minExponent, e0]
        omega
      simp only [shiftToTargetExponent, ht, shiftToExponent,
        show (e0 - e0).toNat = 0 by omega, Int.ofNat_zero, Int.add_zero]
      rfl
    let k := 53 + b.natAbs.log2 - a.natAbs.log2
    have he0_eq : e0 = -(k : Int) := by simp only [e0, k]; omega
    have hm1_eq : m₁ * 2 ^ 53 = (a.natAbs * 2 ^ k) * 2 ^ (52 - b.natAbs.log2) := by
      simp only [m₁, k]
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega
    have hq_eq : q = a.natAbs * 2 ^ k / b.natAbs := by
      simp only [q, m₂, hm1_eq]
      exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)
    have hrem_eq : rem = (a.natAbs * 2 ^ k % b.natAbs) * 2 ^ (52 - b.natAbs.log2) := by
      simp only [rem, m₂, hm1_eq]
      exact Nat.mul_mod_mul_right _ _ _
    have hacc_eq : accuracyOfFraction rem m₂ = accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs := by
      rw [hrem_eq]; exact accuracyOfFraction_scale _ _ _
    have hacc_em : (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction rem m₂)).roundedMantissa =
        (accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs).roundToNearestEven (a.natAbs * 2 ^ k / b.natAbs) := by
      rw [hq_eq, hacc_eq]
      simp only [ExtendedMantissa.roundedMantissa]
      cases accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs with
      | exact => rfl
      | inexact o => cases o <;> rfl
    unfold roundWithAccuracy
    change (let (em₁, e₁') := shiftToTargetExponent .binary64 q e0 (accuracyOfFraction rem m₂);
      let (fEM, fE) := shiftToTargetExponent .binary64 em₁.roundedMantissa e₁' .exact;
      doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64
        (if h : fEM.mantissa = 0 then .zero s else .finite s fEM.mantissa fE (Nat.pos_of_ne_zero h)))) n) = _
    rw [hst1, he0_eq]
    exact hfinish k _ (by omega) (by omega) (by omega) hacc_em
  · have hql : q.log2 = 53 := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, hq_hi⟩
    have hst1 : shiftToTargetExponent .binary64 q e0 (accuracyOfFraction rem m₂) =
        (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction rem m₂) >>> 1, e0 + 1) := by
      have ht : Format.targetExponent .binary64 (totalExponent q e0) = e0 + 1 := by
        simp only [Format.targetExponent, totalExponent, hql, Format.mantissaBits, Format.minExponent, e0]
        omega
      simp only [shiftToTargetExponent, ht, shiftToExponent,
        show (e0 + 1 - e0).toNat = 1 by omega]
      rfl
    let k := 52 + b.natAbs.log2 - a.natAbs.log2
    have he1_eq : e0 + 1 = -(k : Int) := by simp only [e0, k]; omega
    have hm1_eq : m₁ * 2 ^ 53 = (a.natAbs * 2 ^ k) * (2 * 2 ^ (52 - b.natAbs.log2)) := by
      simp only [m₁, k]
      have : 2 * 2 ^ (52 - b.natAbs.log2) = 2 ^ (53 - b.natAbs.log2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [this, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega
    have h2m2 : 2 * m₂ = b.natAbs * (2 * 2 ^ (52 - b.natAbs.log2)) := by
      simp only [m₂]; ac_rfl
    have hq_half : q / 2 = a.natAbs * 2 ^ k / b.natAbs := by
      simp only [q]
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm m₂ 2, hm1_eq, h2m2]
      exact Nat.mul_div_mul_right _ _ (by have := Nat.two_pow_pos (52 - b.natAbs.log2); omega)
    have hrem2 : q % 2 * m₂ + rem = (a.natAbs * 2 ^ k % b.natAbs) * (2 * 2 ^ (52 - b.natAbs.log2)) := by
      have hdm := Nat.div_add_mod q 2
      have hdm2 := Nat.div_add_mod (m₁ * 2 ^ 53) m₂
      have hdm3 := Nat.div_add_mod (a.natAbs * 2 ^ k) b.natAbs
      have h1 : m₁ * 2 ^ 53 = (q / 2) * (2 * m₂) + (q % 2 * m₂ + rem) := by
        have hq' : q = 2 * (q / 2) + q % 2 := by omega
        have : m₂ * q + rem = m₁ * 2 ^ 53 := hdm2
        rw [hq', Nat.mul_add] at this
        have hmul : m₂ * (2 * (q / 2)) = (q / 2) * (2 * m₂) := by ac_rfl
        have hmul2 : m₂ * (q % 2) = q % 2 * m₂ := by ac_rfl
        omega
      have h2 : m₁ * 2 ^ 53 = (a.natAbs * 2 ^ k / b.natAbs) * (2 * m₂) +
          (a.natAbs * 2 ^ k % b.natAbs) * (2 * 2 ^ (52 - b.natAbs.log2)) := by
        rw [hm1_eq, h2m2]
        have := congrArg (· * (2 * 2 ^ (52 - b.natAbs.log2))) hdm3
        rw [Nat.add_mul] at this
        have hmul : b.natAbs * (a.natAbs * 2 ^ k / b.natAbs) * (2 * 2 ^ (52 - b.natAbs.log2)) =
            (a.natAbs * 2 ^ k / b.natAbs) * (b.natAbs * (2 * 2 ^ (52 - b.natAbs.log2))) := by ac_rfl
        omega
      rw [hq_half] at h1; omega
    have hacc_em : (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction rem m₂) >>> 1).roundedMantissa =
        (accuracyOfFraction (a.natAbs * 2 ^ k % b.natAbs) b.natAbs).roundToNearestEven (a.natAbs * 2 ^ k / b.natAbs) := by
      simp only [ExtendedMantissa.roundedMantissa]
      rw [shiftRightOne_accuracy_div q rem m₂ (Nat.mod_lt _ (by omega))]
      have hmant : (ExtendedMantissa.ofMantissaAndAccuracy q (accuracyOfFraction rem m₂) >>> 1).mantissa = q / 2 := by
        cases accuracyOfFraction rem m₂ with
        | exact => rfl
        | inexact o => cases o <;> rfl
      rw [hmant, hq_half, hrem2, h2m2]
      have hpow2 : 2 * 2 ^ (52 - b.natAbs.log2) = 2 ^ (53 - b.natAbs.log2) := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
      rw [hpow2, accuracyOfFraction_scale _ _ _]
    unfold roundWithAccuracy
    change (let (em₁, e₁') := shiftToTargetExponent .binary64 q e0 (accuracyOfFraction rem m₂);
      let (fEM, fE) := shiftToTargetExponent .binary64 em₁.roundedMantissa e₁' .exact;
      doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64
        (if h : fEM.mantissa = 0 then .zero s else .finite s fEM.mantissa fE (Nat.pos_of_ne_zero h)))) n) = _
    rw [hst1, he1_eq]
    exact hfinish k _ (by omega) (by omega) (by omega) hacc_em

private theorem doubleIntOrder_zero_bits (s : Sign) (n : Int) :
    doubleIntOrder (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.zero s))) n = some (compare 0 n) := by
  have hz : UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.zero s)) =
      if s == .negative then 0x8000000000000000 else 0 := by
    cases s <;> decide
  rw [hz]
  have h1074 : (0 : Int) < (2 : Int) ^ (1074 : Nat) := Int.pow_pos (by decide)
  cases s with
  | positive =>
    unfold doubleIntOrder
    change some (compare 0 (n * (2 : Int) ^ (1074 : Nat))) = some (compare 0 n)
    congr 1
    rcases Int.lt_trichotomy n 0 with hl | rfl | hg
    · rw [Int.compare_eq_gt.mpr (Int.mul_neg_of_neg_of_pos hl h1074), Int.compare_eq_gt.mpr hl]
    · rw [Int.zero_mul]
    · rw [Int.compare_eq_lt.mpr (Int.mul_pos hg h1074), Int.compare_eq_lt.mpr hg]
  | negative =>
    unfold doubleIntOrder
    change some (compare 0 (n * (2 : Int) ^ (1074 : Nat))) = some (compare 0 n)
    congr 1
    rcases Int.lt_trichotomy n 0 with hl | rfl | hg
    · rw [Int.compare_eq_gt.mpr (Int.mul_neg_of_neg_of_pos hl h1074), Int.compare_eq_gt.mpr hl]
    · rw [Int.zero_mul]
    · rw [Int.compare_eq_lt.mpr (Int.mul_pos hg h1074), Int.compare_eq_lt.mpr hg]

/-- **IEEE-754 binary64 division never crosses an integer boundary on safe
integers.** For every safe integers `a` and `b > 0`, `a / b` compares with any
integer `n` identically to `a` vs `n * b`. -/
theorem div_doubleIntOrder {x y : UInt64} {a b : Int}
    (hx : SafeInt x a) (hy : SafeInt y b) (hb : 0 < b) (n : Int) :
    doubleIntOrder (arithBits .div x y) n = some (compare a (n * b)) := by
  rw [arithBits_div]
  rcases model_safe_cases hx with ⟨rfl, s, hu⟩ | ⟨ha, hu⟩
  · have hv := model_safe hy (by omega : b ≠ 0)
    rw [hu, hv]
    simp only [canonical, UnpackedFloat.div]
    rw [doubleIntOrder_zero_bits]
    congr 1
    rcases Int.lt_trichotomy n 0 with hl | rfl | hg
    · rw [Int.compare_eq_gt.mpr hl, Int.compare_eq_gt.mpr (Int.mul_neg_of_neg_of_pos hl hb)]
    · simp
    · rw [Int.compare_eq_lt.mpr hg, Int.compare_eq_lt.mpr (Int.mul_pos hg hb)]
  · rw [hu, model_safe hy (by omega)]
    exact div_canonical_doubleIntOrder ha hb hx.1 hy.1 n

theorem div_floorIntOfBits {x y : UInt64} {a b : Int}
    (hx : SafeInt x a) (hy : SafeInt y b) (hb : 0 < b) :
    floorIntOfBits (arithBits .div x y) = some (a / b) := by
  have hlo : a / b * b ≤ a := ediv_mul_le_self hb
  have hhi : a < (a / b + 1) * b := lt_ediv_add_one_mul_self hb
  have hrange : (a / b).natAbs < 2 ^ 53 := by
    have ha := hx.1
    by_cases hneg : 0 ≤ a / b
    · have : a / b * 1 ≤ a / b * b := Int.mul_le_mul_of_nonneg_left (by omega) hneg
      omega
    · have : (a / b + 1) * b ≤ (a / b + 1) * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      omega
  apply floorIntOfBits_of_doubleIntOrder hrange
  · rw [div_doubleIntOrder hx hy hb]
    rcases Int.lt_or_eq_of_le hlo with h | h
    · exact .inr (by rw [Int.compare_eq_gt.mpr h])
    · exact .inl (by rw [Int.compare_eq_eq.mpr h.symm])
  · rw [div_doubleIntOrder hx hy hb, Int.compare_eq_lt.mpr hhi]

theorem div_ceilIntOfBits {x y : UInt64} {a b : Int}
    (hx : SafeInt x a) (hy : SafeInt y b) (hb : 0 < b) :
    ceilIntOfBits (arithBits .div x y) = some (-((-a) / b)) := by
  let z := -((-a) / b)
  have h1 : (-a) / b * b ≤ -a := ediv_mul_le_self hb
  have h2 : -a < ((-a) / b + 1) * b := lt_ediv_add_one_mul_self hb
  have hlo : (z - 1) * b < a := by
    have : (z - 1) * b = -(((-a) / b + 1) * b) := by rw [← Int.neg_mul]; congr 1; simp only [z]; omega
    omega
  have hhi : a ≤ z * b := by
    have : z * b = -((-a) / b * b) := by rw [← Int.neg_mul]
    omega
  have hrange : z.natAbs < 2 ^ 53 := by
    have ha := hx.1
    by_cases hpos : 0 ≤ (-a) / b
    · have : (-a) / b * 1 ≤ (-a) / b * b := Int.mul_le_mul_of_nonneg_left (by omega) hpos
      simp only [z]; omega
    · have : ((-a) / b + 1) * b ≤ ((-a) / b + 1) * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      simp only [z]; omega
  apply ceilIntOfBits_of_doubleIntOrder hrange
  · rw [div_doubleIntOrder hx hy hb, Int.compare_eq_gt.mpr hlo]
  · rw [div_doubleIntOrder hx hy hb]
    rcases Int.lt_or_eq_of_le hhi with h | h
    · exact .inr (by rw [Int.compare_eq_lt.mpr h])
    · exact .inl (by rw [Int.compare_eq_eq.mpr h])

theorem div_truncIntOfBits {x y : UInt64} {a b : Int}
    (hx : SafeInt x a) (hy : SafeInt y b) (hb : 0 < b) :
    truncIntOfBits (arithBits .div x y) = some (a.tdiv b) := by
  by_cases ha : 0 ≤ a
  · rw [tdiv_of_ediv_nonneg ha]
    have h0 : 0 ≤ a / b := Int.ediv_nonneg ha (by omega)
    have hlo : a / b * b ≤ a := ediv_mul_le_self hb
    have hhi : a < (a / b + 1) * b := lt_ediv_add_one_mul_self hb
    have hrange : (a / b).natAbs < 2 ^ 53 := by
      have ha53 := hx.1
      have : a / b * 1 ≤ a / b * b := Int.mul_le_mul_of_nonneg_left (by omega) h0
      omega
    apply truncIntOfBits_of_doubleIntOrder_nonneg hrange h0
    · rw [div_doubleIntOrder hx hy hb]
      rcases Int.lt_or_eq_of_le hlo with h | h
      · exact .inr (by rw [Int.compare_eq_gt.mpr h])
      · exact .inl (by rw [Int.compare_eq_eq.mpr h.symm])
    · rw [div_doubleIntOrder hx hy hb, Int.compare_eq_lt.mpr hhi]
  · rw [tdiv_of_ediv_nonpos (show a ≤ 0 by omega)]
    let z := -((-a) / b)
    have h0 : z ≤ 0 := by have := Int.ediv_nonneg (a := -a) (b := b) (by omega) (by omega); simp only [z]; omega
    have h1 : (-a) / b * b ≤ -a := ediv_mul_le_self hb
    have h2 : -a < ((-a) / b + 1) * b := lt_ediv_add_one_mul_self hb
    have hlo : (z - 1) * b < a := by
      have : (z - 1) * b = -(((-a) / b + 1) * b) := by rw [← Int.neg_mul]; congr 1; simp only [z]; omega
      omega
    have hhi : a ≤ z * b := by
      have : z * b = -((-a) / b * b) := by rw [← Int.neg_mul]
      omega
    have hrange : z.natAbs < 2 ^ 53 := by
      have ha53 := hx.1
      have hpos : 0 ≤ (-a) / b := Int.ediv_nonneg (a := -a) (b := b) (by omega) (by omega)
      have : (-a) / b * 1 ≤ (-a) / b * b := Int.mul_le_mul_of_nonneg_left (by omega) hpos
      simp only [z]; omega
    apply truncIntOfBits_of_doubleIntOrder_nonpos hrange h0
    · rw [div_doubleIntOrder hx hy hb, Int.compare_eq_gt.mpr hlo]
    · rw [div_doubleIntOrder hx hy hb]
      rcases Int.lt_or_eq_of_le hhi with h | h
      · exact .inr (by rw [Int.compare_eq_lt.mpr h])
      · exact .inl (by rw [Int.compare_eq_eq.mpr h])

/-- A safe integer `a` compares against any integer `n` under `doubleIntOrder`
exactly as `compare a n`. -/
theorem safe_doubleIntOrder {x : UInt64} {a : Int} (hx : SafeInt x a) (n : Int) :
    doubleIntOrder x n = some (compare a n) := by
  by_cases ha : a = 0
  · subst ha
    have hx0 : x = UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.zero .positive)) ∨
        x = UInt64.ofBitVec (UnpackedFloat.pack .binary64 (.zero .negative)) := by
      rcases hx.2 with ⟨_, he⟩ | ⟨_, he⟩ <;> simp only [Int.natAbs_zero, bitsOfNat_zero] at he
      · left; exact UInt64.toNat_inj.mp (by rw [he]; decide)
      · right; exact UInt64.toNat_inj.mp (by rw [he]; decide)
    rcases hx0 with rfl | rfl
    · exact doubleIntOrder_zero_bits .positive n
    · exact doubleIntOrder_zero_bits .negative n
  · have h0 : 0 < a.natAbs := by omega
    have hl := log2_lt53 h0 hx.1
    have hpack : x = UInt64.ofBitVec (UnpackedFloat.pack .binary64 (canonical a ha hx.1)) := by
      have hp := pack_canonical a ha hx.1
      rcases hx.2 with ⟨hi1, he1⟩ | ⟨hi1, he1⟩ <;> rcases hp.2 with ⟨hi2, he2⟩ | ⟨hi2, he2⟩
      · exact UInt64.toNat_inj.mp (he1.trans he2.symm)
      · omega
      · omega
      · exact UInt64.toNat_inj.mp (he1.trans he2.symm)
    rw [hpack]
    have hlo : 2 ^ 52 ≤ a.natAbs * 2 ^ (52 - a.natAbs.log2) := by
      have := canon_log2 h0 hx.1
      have := Nat.log2_self_le (n := a.natAbs * 2 ^ (52 - a.natAbs.log2)) (by have := canon_pos h0 hx.1; omega)
      simp_all
    have hhi : a.natAbs * 2 ^ (52 - a.natAbs.log2) < 2 ^ 53 := by
      have := canon_log2 h0 hx.1
      exact (Nat.log2_lt (n := a.natAbs * 2 ^ (52 - a.natAbs.log2)) (k := 53)
        (by have := canon_pos h0 hx.1; omega)).mp (by omega)
    simp only [canonical]
    rw [doubleIntOrder_of_packed_finite (signOfBit (decide (a < 0)))
      (a.natAbs * 2 ^ (52 - a.natAbs.log2)) ((a.natAbs.log2 : Int) - 52)
      (canon_pos h0 hx.1) hlo hhi (by omega) (by omega) (by omega) n]
    congr 1
    have hpow : (-((a.natAbs.log2 : Int) - 52)).toNat = 52 - a.natAbs.log2 := by omega
    rw [hpow]
    have hsigned : (if (signOfBit (decide (a < 0)) == .negative) = true then
        -((a.natAbs * 2 ^ (52 - a.natAbs.log2) : Nat) : Int)
      else ((a.natAbs * 2 ^ (52 - a.natAbs.log2) : Nat) : Int)) = a * 2 ^ (52 - a.natAbs.log2) := by
      by_cases hneg : a < 0
      · simp only [hneg, decide_true, signOfBit, beq_self_eq_true, ite_true, Int.natCast_mul, Int.natCast_pow]
        rw [show (a.natAbs : Int) = -a by omega, Int.neg_mul, Int.neg_neg]
        rfl
      · simp only [hneg, decide_false, signOfBit, Bool.false_eq_true, ite_false,
          Int.natCast_mul, Int.natCast_pow]
        rw [show (a.natAbs : Int) = a by omega]
        rfl
    rw [hsigned]
    have hp : (0 : Int) < (2 : Int) ^ (52 - a.natAbs.log2) := Int.pow_pos (by decide)
    rcases Int.lt_trichotomy a n with hlt | heq | hgt
    · rw [Int.compare_eq_lt.mpr hlt, Int.compare_eq_lt.mpr ((Int.mul_lt_mul_right hp).mpr hlt)]
    · rw [Int.compare_eq_eq.mpr heq, Int.compare_eq_eq.mpr (by rw [heq])]
    · rw [Int.compare_eq_gt.mpr hgt, Int.compare_eq_gt.mpr ((Int.mul_lt_mul_right hp).mpr hgt)]

/-- Any safe integer `a` has exact `floor`, `ceil`, and `trunc` equal to `a`. -/
theorem safe_floorIntOfBits {x : UInt64} {a : Int} (hx : SafeInt x a) :
    floorIntOfBits x = some a :=
  floorIntOfBits_of_doubleIntOrder hx.1
    (.inl (by rw [safe_doubleIntOrder hx, Int.compare_eq_eq.mpr rfl]))
    (by rw [safe_doubleIntOrder hx, Int.compare_eq_lt.mpr (by omega)])

theorem safe_ceilIntOfBits {x : UInt64} {a : Int} (hx : SafeInt x a) :
    ceilIntOfBits x = some a :=
  ceilIntOfBits_of_doubleIntOrder hx.1
    (by rw [safe_doubleIntOrder hx, Int.compare_eq_gt.mpr (by omega)])
    (.inl (by rw [safe_doubleIntOrder hx, Int.compare_eq_eq.mpr rfl]))

theorem safe_truncIntOfBits {x : UInt64} {a : Int} (hx : SafeInt x a) :
    truncIntOfBits x = some a := by
  by_cases ha : 0 ≤ a
  · exact truncIntOfBits_of_doubleIntOrder_nonneg hx.1 ha
      (.inl (by rw [safe_doubleIntOrder hx, Int.compare_eq_eq.mpr rfl]))
      (by rw [safe_doubleIntOrder hx, Int.compare_eq_lt.mpr (by omega)])
  · exact truncIntOfBits_of_doubleIntOrder_nonpos hx.1 (by omega)
      (by rw [safe_doubleIntOrder hx, Int.compare_eq_gt.mpr (by omega)])
      (.inl (by rw [safe_doubleIntOrder hx, Int.compare_eq_eq.mpr rfl]))

end Verification.SafeIntegers
