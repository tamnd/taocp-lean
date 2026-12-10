/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.2.1: single-precision floating point calculations

A base `b`, excess `q`, `p`-digit floating point number is a pair `(e, f)` of an integer exponent
and a fraction `f` with `|f| < 1` and `b ^ p * f` an integer; it stands for `f * b ^ (e - q)`,
Eq. (1) and (2). It is normalized when `1 / b ≤ |f|`, Eq. (5). The file works in any linearly
ordered field with a floor function, so that the theorems hold over `ℝ` and the examples can be
computed over `ℚ` by `decide +kernel`.

The file defines:

* `roundInt b y`: the integer nearest to `y`, with the tie rule of step N5 (on a tie, the
  candidate `n` with `n + b / 2` odd), characterized by `roundInt_unique`;
* `roundTo b p x`: `x` rounded to `p` significant base-`b` digits, with the error bound
  `|round(x) - x| ≤ (1/2) b ^ (1 - p) |x|` (`abs_roundTo_sub_le`), strict when `x ≠ 0`
  (`abs_roundTo_sub_lt`), in the relative form `round(x) = x (1 + δ)` (`roundTo_eq_mul`), the
  fact that the result is a normalized `p`-digit number (`roundTo_normalized`), that `p`-digit
  numbers are fixed (`roundTo_of_digits`), and invariance under scaling by powers of `b` and
  under negation;
* the rounded operations `fadd`, `fsub`, `fmul`, `fdiv`, with the commutative laws, and decimal
  examples with `p = 3` where the associative laws fail;
* Algorithm N (`normalize`, with the scaling loop `scaleLeft` run with fuel), proved to give the
  rounded value of a raw pair (`normalize_val`) and a normalized fraction (`normalize_frac`);
* Algorithm A (`addA`) and Algorithm M (`mulM`, `divM`) on pairs, proved to compute the rounded
  exact sum, product and quotient (`addA_val`, `mulM_val`, `divM_val`), including the case
  `e_u - e_v ≥ p + 2` of step A4;
* the uniqueness of the normalized representation (`normalized_unique`), the bounds of the
  fractions before normalization in multiplication and division (Eq. (9)), and the absence of
  rounding overflow in division (exercise 12).

Exponent overflow and underflow (step N6) are not part of the model: exponents are unbounded,
and the exercises that need a range state it themselves. The MIX programs are left out.
-/

namespace TAOCP.S4_2_1

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-! ### Rounding to an integer, step N5 -/

/-- Rounding of `y` to the nearest integer, as in step N5: if `y` lies halfway between two
integers, the result is the one, `n`, for which `n + b / 2` is odd. (For even `b` this is the
book's rule; for odd `b`, where the book leaves the tie open, `b / 2` is rounded down.) -/
def roundInt (b : ℕ) (y : K) : ℤ :=
  if y - ⌊y⌋ < 1 / 2 then ⌊y⌋
  else if 1 / 2 < y - ⌊y⌋ then ⌊y⌋ + 1
  else if Odd (⌊y⌋ + (b / 2 : ℕ)) then ⌊y⌋ else ⌊y⌋ + 1

/-- The rounded integer is within `1 / 2` of `y`, and at distance exactly `1 / 2` only with the
parity of the tie rule. -/
theorem roundInt_spec (b : ℕ) (y : K) :
    |(roundInt b y : K) - y| ≤ 1 / 2 ∧
      (|(roundInt b y : K) - y| = 1 / 2 → Odd (roundInt b y + (b / 2 : ℕ))) := by
  have h0 := Int.floor_le y
  have h1 := Int.lt_floor_add_one y
  unfold roundInt
  split_ifs with h2 h3 h4
  · refine ⟨by rw [abs_le]; constructor <;> linarith, fun h => ?_⟩
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  · refine ⟨by push_cast; rw [abs_le]; constructor <;> linarith, fun h => ?_⟩
    push_cast at h
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  · exact ⟨by rw [abs_le]; constructor <;> linarith, fun _ => h4⟩
  · refine ⟨by push_cast; rw [abs_le]; constructor <;> linarith, fun _ => ?_⟩
    rw [Int.odd_iff] at h4 ⊢
    omega

/-- The two conditions of `roundInt_spec` determine the rounded integer. -/
theorem roundInt_unique (b : ℕ) {y : K} {N : ℤ} (h1 : |(N : K) - y| ≤ 1 / 2)
    (h2 : |(N : K) - y| = 1 / 2 → Odd (N + (b / 2 : ℕ))) : roundInt b y = N := by
  obtain ⟨hR1, hR2⟩ := roundInt_spec b y
  set R := roundInt b y
  rw [abs_le] at h1 hR1
  rcases lt_trichotomy R N with h | h | h
  · have hc : ((R + 1 : ℤ) : K) ≤ N := by exact_mod_cast h
    push_cast at hc
    have e1 : (N : K) - y = 1 / 2 := by linarith
    have e2 : (R : K) - y = -(1 / 2) := by linarith
    have o1 := h2 (by rw [e1]; norm_num)
    have o2 := hR2 (by rw [e2]; norm_num)
    have hNR : ((N - R : ℤ) : K) = 1 := by push_cast; linarith
    have hNR' : N - R = 1 := by exact_mod_cast hNR
    rw [Int.odd_iff] at o1 o2
    omega
  · exact h
  · have hc : ((N + 1 : ℤ) : K) ≤ R := by exact_mod_cast h
    push_cast at hc
    have e1 : (N : K) - y = -(1 / 2) := by linarith
    have e2 : (R : K) - y = 1 / 2 := by linarith
    have o1 := h2 (by rw [e1]; norm_num)
    have o2 := hR2 (by rw [e2]; norm_num)
    have hNR : ((R - N : ℤ) : K) = 1 := by push_cast; linarith
    have hNR' : R - N = 1 := by exact_mod_cast hNR
    rw [Int.odd_iff] at o1 o2
    omega

theorem abs_roundInt_sub_le (b : ℕ) (y : K) : |(roundInt b y : K) - y| ≤ 1 / 2 :=
  (roundInt_spec b y).1

/-- An integer is its own rounding. -/
theorem roundInt_intCast (b : ℕ) (n : ℤ) : roundInt b (n : K) = n :=
  roundInt_unique b (by simp) (by simp)

/-- A value closer than `1 / 2` to an integer rounds to it. -/
theorem roundInt_eq_of_abs_lt (b : ℕ) {y : K} {N : ℤ} (h : |(N : K) - y| < 1 / 2) :
    roundInt b y = N :=
  roundInt_unique b h.le (fun h' => absurd h' h.ne)

/-- Rounding commutes with negation, since the tie rule depends only on parity. -/
theorem roundInt_neg (b : ℕ) (y : K) : roundInt b (-y) = -roundInt b y := by
  obtain ⟨h1, h2⟩ := roundInt_spec b y
  apply roundInt_unique
  · push_cast
    rw [show -(roundInt b y : K) - -y = -((roundInt b y : K) - y) by ring, abs_neg]
    exact h1
  · intro h
    push_cast at h
    rw [show -(roundInt b y : K) - -y = -((roundInt b y : K) - y) by ring, abs_neg] at h
    have := h2 h
    rw [Int.odd_iff] at this ⊢
    omega

/-- Rounding is monotone. -/
theorem roundInt_mono (b : ℕ) {y z : K} (h : y ≤ z) : roundInt b y ≤ roundInt b z := by
  by_contra hc
  push_neg at hc
  have h1 := abs_roundInt_sub_le b y
  have h2 := abs_roundInt_sub_le b z
  have hc' : ((roundInt b z + 1 : ℤ) : K) ≤ roundInt b y := by
    exact_mod_cast Int.add_one_le_iff.mpr hc
  push_cast at hc'
  rw [abs_le] at h1 h2
  have hyz : y = z := by linarith
  subst hyz
  exact lt_irrefl _ hc

/-! ### The exponent of a number and rounding to `p` digits -/

/-- The exponent of `x ≠ 0` in base `b`: the integer `e` with `b ^ (e - 1) ≤ |x| < b ^ e`. -/
def expo (b : ℕ) (x : K) : ℤ := Int.log b |x| + 1

variable {b p : ℕ}

theorem expo_spec (hb : 1 < b) {x : K} (hx : x ≠ 0) :
    (b : K) ^ (expo b x - 1) ≤ |x| ∧ |x| < (b : K) ^ expo b x := by
  unfold expo
  rw [add_sub_cancel_right]
  exact ⟨Int.zpow_log_le_self hb (abs_pos.2 hx), Int.lt_zpow_succ_log_self hb _⟩

theorem expo_eq (hb : 1 < b) {x : K} {k : ℤ} (h1 : (b : K) ^ (k - 1) ≤ |x|)
    (h2 : |x| < (b : K) ^ k) : expo b x = k := by
  have hx : 0 < |x| := lt_of_lt_of_le (zpow_pos (by exact_mod_cast (by omega : 0 < b)) _) h1
  have a1 := (Int.zpow_le_iff_le_log hb hx).1 h1
  have a2 := (Int.lt_zpow_iff_log_lt hb hx).1 h2
  unfold expo
  omega

/-- `round(x)`: the number `x` rounded to `p` significant digits in base `b`. If
`b ^ (e - 1) ≤ |x| < b ^ e`, then `x / b ^ (e - p)` is rounded to an integer by step N5 and
scaled back. -/
def roundTo (b p : ℕ) (x : K) : K :=
  if x = 0 then 0
  else (roundInt b (x / (b : K) ^ (expo b x - p)) : K) * (b : K) ^ (expo b x - p)

@[simp] theorem roundTo_zero : roundTo b p (0 : K) = 0 := by simp [roundTo]

theorem roundTo_of_bounds (hb : 1 < b) {x : K} {k : ℤ} (hx : x ≠ 0)
    (h1 : (b : K) ^ (k - 1) ≤ |x|) (h2 : |x| < (b : K) ^ k) :
    roundTo b p x = (roundInt b (x / (b : K) ^ (k - p)) : K) * (b : K) ^ (k - p) := by
  rw [roundTo, if_neg hx, expo_eq hb h1 h2]

theorem abs_roundTo_sub_le (hb : 1 < b) (x : K) :
    |roundTo b p x - x| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * |x| := by
  by_cases hx : x = 0
  · simp [hx]
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨h1, -⟩ := expo_spec hb hx
  set k := expo b x
  have hs : (0 : K) < (b : K) ^ (k - p) := zpow_pos hb0 _
  have key : roundTo b p x - x =
      ((roundInt b (x / (b : K) ^ (k - p)) : K) - x / (b : K) ^ (k - p)) * (b : K) ^ (k - p) := by
    rw [roundTo, if_neg hx]
    field_simp
    rfl
  rw [key, abs_mul, abs_of_pos hs]
  have e : (b : K) ^ (k - p) = (b : K) ^ (1 - (p : ℤ)) * (b : K) ^ (k - 1) := by
    rw [← zpow_add₀ hb0.ne']
    ring_nf
  have hpos : (0 : K) < (b : K) ^ (1 - (p : ℤ)) := zpow_pos hb0 _
  calc |(roundInt b (x / (b : K) ^ (k - p)) : K) - x / (b : K) ^ (k - p)| * (b : K) ^ (k - p)
      ≤ 1 / 2 * (b : K) ^ (k - p) :=
        mul_le_mul_of_nonneg_right (abs_roundInt_sub_le b _) hs.le |>.trans_eq (by ring)
    _ = 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * (b : K) ^ (k - 1) := by rw [e]; ring
    _ ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * |x| := by gcongr

/-- The relative form of the error bound: `round(x) = x (1 + δ)` with `|δ| ≤ (1/2) b ^ (1 - p)`. -/
theorem roundTo_eq_mul (hb : 1 < b) (x : K) :
    ∃ δ : K, |δ| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) ∧ roundTo b p x = x * (1 + δ) := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [abs_zero]; positivity, by simp [hx]⟩
  refine ⟨(roundTo b p x - x) / x, ?_, by field_simp; ring⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]
  exact abs_roundTo_sub_le hb x

/-- If `x / b ^ (e - p)` is already an integer, rounding does not change `x`. -/
theorem roundTo_eq_self_of_int (hb : 1 < b) {x : K} (hx : x ≠ 0) {N : ℤ}
    (h : x / (b : K) ^ (expo b x - p) = N) : roundTo b p x = x := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hs : (b : K) ^ (expo b x - p) ≠ 0 := (zpow_pos hb0 _).ne'
  rw [roundTo, if_neg hx, h, roundInt_intCast, ← h]
  field_simp

/-- The error bound is strict for `x ≠ 0`. -/
theorem abs_roundTo_sub_lt (hb : 1 < b) (hp : 1 ≤ p) {x : K} (hx : x ≠ 0) :
    |roundTo b p x - x| < 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * |x| := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨h1, -⟩ := expo_spec hb hx
  have hpos : (0 : K) < 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * |x| := by
    have := zpow_pos hb0 (1 - (p : ℤ))
    have := abs_pos.2 hx
    positivity
  rcases h1.lt_or_eq with hlt | heq
  · set k := expo b x
    have hs : (0 : K) < (b : K) ^ (k - p) := zpow_pos hb0 _
    have key : roundTo b p x - x =
        ((roundInt b (x / (b : K) ^ (k - p)) : K) - x / (b : K) ^ (k - p)) *
          (b : K) ^ (k - p) := by
      rw [roundTo, if_neg hx]
      field_simp
      rfl
    rw [key, abs_mul, abs_of_pos hs]
    have e : (b : K) ^ (k - p) = (b : K) ^ (1 - (p : ℤ)) * (b : K) ^ (k - 1) := by
      rw [← zpow_add₀ hb0.ne']
      ring_nf
    have hq : (0 : K) < 1 / 2 * (b : K) ^ (1 - (p : ℤ)) := by
      have := zpow_pos hb0 (1 - (p : ℤ))
      positivity
    calc |(roundInt b (x / (b : K) ^ (k - p)) : K) - x / (b : K) ^ (k - p)| *
          (b : K) ^ (k - p)
        ≤ 1 / 2 * (b : K) ^ (k - p) :=
          (mul_le_mul_of_nonneg_right (abs_roundInt_sub_le b _) hs.le).trans_eq (by ring)
      _ = 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * (b : K) ^ (k - 1) := by rw [e]; ring
      _ < 1 / 2 * (b : K) ^ (1 - (p : ℤ)) * |x| := mul_lt_mul_of_pos_left hlt hq
  · have hs : (0 : K) < (b : K) ^ (expo b x - p) := zpow_pos hb0 _
    have hy : |x / (b : K) ^ (expo b x - p)| = ((b ^ (p - 1) : ℕ) : K) := by
      rw [abs_div, abs_of_pos hs, ← heq, ← zpow_sub₀ hb0.ne', Nat.cast_pow, ← zpow_natCast]
      congr 1
      omega
    rcases (abs_eq (by positivity)).1 hy with h | h
    · rw [roundTo_eq_self_of_int hb hx (N := ((b ^ (p - 1) : ℕ) : ℤ)) (by rw [h]; push_cast; rfl),
        sub_self, abs_zero]
      exact hpos
    · rw [roundTo_eq_self_of_int hb hx (N := -((b ^ (p - 1) : ℕ) : ℤ)) (by rw [h]; push_cast; rfl),
        sub_self, abs_zero]
      exact hpos

/-- Rounding commutes with scaling by a power of the base. -/
theorem roundTo_mul_zpow (hb : 1 < b) (x : K) (j : ℤ) :
    roundTo b p (x * (b : K) ^ j) = roundTo b p x * (b : K) ^ j := by
  by_cases hx : x = 0
  · simp [hx]
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hj : (0 : K) < (b : K) ^ j := zpow_pos hb0 j
  obtain ⟨h1, h2⟩ := expo_spec hb hx
  have hx' : x * (b : K) ^ j ≠ 0 := mul_ne_zero hx hj.ne'
  rw [roundTo_of_bounds hb hx' (k := expo b x + j), roundTo_of_bounds hb hx h1 h2]
  · have : (b : K) ^ (expo b x + j - p) = (b : K) ^ (expo b x - p) * (b : K) ^ j := by
      rw [← zpow_add₀ hb0.ne']
      ring_nf
    rw [this, mul_div_mul_right _ _ hj.ne']
    ring
  · rw [abs_mul, abs_of_pos hj, show expo b x + j - 1 = (expo b x - 1) + j by ring,
      zpow_add₀ hb0.ne']
    exact mul_le_mul_of_nonneg_right h1 hj.le
  · rw [abs_mul, abs_of_pos hj, zpow_add₀ hb0.ne']
    exact mul_lt_mul_of_pos_right h2 hj

/-- Rounding commutes with negation. -/
theorem roundTo_neg (x : K) : roundTo b p (-x) = -roundTo b p x := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : -x ≠ 0 := neg_ne_zero.2 hx
  have he : expo b (-x) = expo b x := by simp [expo]
  rw [roundTo, if_neg hx', roundTo, if_neg hx, he, neg_div, roundInt_neg]
  push_cast
  ring

/-- A number with at most `p` significant digits is not changed by rounding. -/
theorem roundTo_of_digits (hb : 1 < b) (m : ℤ) (hm : |m| < (b : ℤ) ^ p) (j : ℤ) :
    roundTo b p ((m : K) * (b : K) ^ j) = m * (b : K) ^ j := by
  rw [roundTo_mul_zpow hb]
  congr 1
  by_cases h0 : m = 0
  · simp [h0]
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hx : (m : K) ≠ 0 := by exact_mod_cast h0
  obtain ⟨h1, h2⟩ := expo_spec hb hx
  have hk : expo b (m : K) ≤ p := by
    have h3 : |(m : K)| < (b : K) ^ (p : ℤ) := by
      rw [zpow_natCast, ← Int.cast_abs]
      exact_mod_cast hm
    have := lt_of_le_of_lt h1 h3
    rw [zpow_lt_zpow_iff_right₀ (by exact_mod_cast hb)] at this
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (p : ℤ) - expo b (m : K) = t := ⟨(p - expo b (m : K)).toNat, by omega⟩
  have he : expo b (m : K) - (p : ℤ) = -(t : ℤ) := by omega
  apply roundTo_eq_self_of_int hb hx (N := m * (b : ℤ) ^ t)
  rw [he, zpow_neg, zpow_natCast, div_inv_eq_mul]
  push_cast
  ring

/-! ### Floating point numbers as pairs -/

/-- `f` is a `p`-digit fraction, Eq. (2): `b ^ p * f` is an integer and `|f| < 1`. -/
def IsFrac (b p : ℕ) (f : K) : Prop := (∃ m : ℤ, (b : K) ^ p * f = m) ∧ |f| < 1

/-- A nonzero normalized `p`-digit fraction, Eq. (5): a `p`-digit fraction with `1 / b ≤ |f|`. -/
def Normalized (b p : ℕ) (f : K) : Prop := IsFrac b p f ∧ (b : K)⁻¹ ≤ |f|

/-- The value `f * b ^ (e - q)` of the pair `(e, f)` with excess `q`, Eq. (1). -/
def val (b : ℕ) (q : ℤ) (w : ℤ × K) : K := w.2 * (b : K) ^ (w.1 - q)

theorem IsFrac.exists_int (hb : 1 < b) {f : K} (h : IsFrac b p f) :
    ∃ m : ℤ, f = m * (b : K) ^ (-(p : ℤ)) ∧ |m| < (b : ℤ) ^ p := by
  obtain ⟨⟨m, hm⟩, h1⟩ := h
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hp : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  refine ⟨m, ?_, ?_⟩
  · rw [zpow_neg, zpow_natCast, ← hm]
    field_simp
  · have : |(m : K)| < (b : K) ^ p := by
      rw [← hm, abs_mul, abs_of_pos hp]
      calc (b : K) ^ p * |f| < (b : K) ^ p * 1 := mul_lt_mul_of_pos_left h1 hp
        _ = (b : K) ^ p := mul_one _
    rw [← Int.cast_abs] at this
    exact_mod_cast this

/-- A `p`-digit number is not changed by rounding. -/
theorem roundTo_frac (hb : 1 < b) {f : K} (h : IsFrac b p f) (e : ℤ) :
    roundTo b p (f * (b : K) ^ e) = f * (b : K) ^ e := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨m, rfl, hm⟩ := h.exists_int hb
  rw [mul_assoc, ← zpow_add₀ hb0.ne', roundTo_of_digits hb m hm]

theorem Normalized.ne_zero (hb : 1 < b) {f : K} (h : Normalized b p f) : f ≠ 0 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  intro h0
  have := h.2
  rw [h0, abs_zero] at this
  exact absurd this (not_le.2 (inv_pos.2 hb0))

theorem Normalized.neg {f : K} (h : Normalized b p f) : Normalized b p (-f) := by
  obtain ⟨⟨⟨m, hm⟩, h1⟩, h2⟩ := h
  exact ⟨⟨⟨-m, by rw [mul_neg, hm]; push_cast; rfl⟩, by rwa [abs_neg]⟩, by rwa [abs_neg]⟩

/-- `1 / b` is a normalized fraction. -/
theorem normalized_inv (hb : 1 < b) (hp : 1 ≤ p) : Normalized b p ((b : K)⁻¹) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : K) < b := by exact_mod_cast hb
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  refine ⟨⟨⟨(b : ℤ) ^ r, ?_⟩, ?_⟩, ?_⟩
  · push_cast
    rw [pow_succ]
    field_simp
  · rw [abs_of_pos (inv_pos.2 hb0)]
    exact inv_lt_one_of_one_lt₀ hb1
  · rw [abs_of_pos (inv_pos.2 hb0)]

/-- An integer `m` with `b ^ (p - 1) ≤ |m| < b ^ p` gives the normalized fraction `m / b ^ p`. -/
theorem normalized_of_int (hb : 1 < b) (hp : 1 ≤ p) (m : ℤ) (h1 : (b : ℤ) ^ (p - 1) ≤ |m|)
    (h2 : |m| < (b : ℤ) ^ p) : Normalized b p ((m : K) / (b : K) ^ p) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  have h1' : (b : K) ^ (p - 1) ≤ |(m : K)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have h2' : |(m : K)| < (b : K) ^ p := by
    rw [← Int.cast_abs]
    exact_mod_cast h2
  refine ⟨⟨⟨m, by field_simp⟩, ?_⟩, ?_⟩
  · rw [abs_div, abs_of_pos hP, div_lt_one hP]
    exact h2'
  · rw [abs_div, abs_of_pos hP, le_div_iff₀ hP]
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel] at *
    calc (b : K)⁻¹ * ((b : K) ^ r * b) = (b : K) ^ r := by field_simp
      _ ≤ |(m : K)| := h1'

/-- The exponent of a normalized number `f * b ^ e` is `e`. -/
theorem expo_normalized (hb : 1 < b) {f : K} (h : Normalized b p f) (e : ℤ) :
    expo b (f * (b : K) ^ e) = e := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have he : (0 : K) < (b : K) ^ e := zpow_pos hb0 e
  apply expo_eq hb
  · rw [abs_mul, abs_of_pos he, zpow_sub_one₀ hb0.ne', mul_comm]
    exact mul_le_mul_of_nonneg_right h.2 he.le
  · rw [abs_mul, abs_of_pos he]
    calc |f| * (b : K) ^ e < 1 * (b : K) ^ e := mul_lt_mul_of_pos_right h.1.2 he
      _ = (b : K) ^ e := one_mul _

/-- A nonzero number has at most one normalized representation. -/
theorem normalized_unique (hb : 1 < b) {f g : K} {e e' : ℤ} (hf : Normalized b p f)
    (hg : Normalized b p g) (h : f * (b : K) ^ e = g * (b : K) ^ e') : e = e' ∧ f = g := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hee : e = e' := by
    rw [← expo_normalized hb hf e, ← expo_normalized hb hg e', h]
  subst hee
  exact ⟨rfl, mul_right_cancel₀ (zpow_pos hb0 e).ne' h⟩

/-- The rounded value of `x ≠ 0` is a normalized `p`-digit number. -/
theorem roundTo_normalized (hb : 1 < b) (hp : 1 ≤ p) {x : K} (hx : x ≠ 0) :
    ∃ e : ℤ, ∃ f : K, Normalized b p f ∧ roundTo b p x = f * (b : K) ^ e := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨h1, h2⟩ := expo_spec hb hx
  set k := expo b x
  rw [roundTo_of_bounds hb hx h1 h2]
  have hs : (0 : K) < (b : K) ^ (k - p) := zpow_pos hb0 _
  set y := x / (b : K) ^ (k - p) with hy
  set N := roundInt b y
  have hy1 : (b : K) ^ (p - 1) ≤ |y| := by
    rw [hy, abs_div, abs_of_pos hs, le_div_iff₀ hs, ← zpow_natCast, ← zpow_add₀ hb0.ne']
    convert h1 using 2
    omega
  have hy2 : |y| < (b : K) ^ p := by
    rw [hy, abs_div, abs_of_pos hs, div_lt_iff₀ hs, ← zpow_natCast, ← zpow_add₀ hb0.ne']
    convert h2 using 2
    ring
  have hN := abs_roundInt_sub_le b y
  have a1 := abs_sub_abs_le_abs_sub y (N : K)
  have a2 := abs_sub_abs_le_abs_sub (N : K) y
  rw [abs_sub_comm] at a1
  have hA : ((|N| : ℤ) : K) = |(N : K)| := Int.cast_abs
  have c1 : (((b : ℤ) ^ (p - 1) - 1 : ℤ) : K) < ((|N| : ℤ) : K) := by
    rw [hA]
    push_cast
    linarith
  have c2 : ((|N| : ℤ) : K) < (((b : ℤ) ^ p + 1 : ℤ) : K) := by
    rw [hA]
    push_cast
    linarith
  have d1 : (b : ℤ) ^ (p - 1) ≤ |N| := by
    have := (Int.cast_lt (R := K)).1 c1
    omega
  have d2 : |N| ≤ (b : ℤ) ^ p := by
    have := (Int.cast_lt (R := K)).1 c2
    omega
  rcases d2.lt_or_eq with d2 | d2
  · refine ⟨k, (N : K) / (b : K) ^ p, normalized_of_int hb hp N d1 d2, ?_⟩
    rw [zpow_sub₀ hb0.ne', zpow_natCast]
    field_simp
  · have hP : (0 : ℤ) ≤ (b : ℤ) ^ p := by positivity
    rcases (abs_eq hP).1 d2 with d3 | d3
    · refine ⟨k + 1, (b : K)⁻¹, normalized_inv hb hp, ?_⟩
      rw [d3, zpow_add_one₀ hb0.ne', zpow_sub₀ hb0.ne', zpow_natCast]
      push_cast
      field_simp
    · refine ⟨k + 1, -(b : K)⁻¹, (normalized_inv hb hp).neg, ?_⟩
      rw [d3, zpow_add_one₀ hb0.ne', zpow_sub₀ hb0.ne', zpow_natCast]
      push_cast
      field_simp

/-! ### The rounded operations -/

/-- Floating point addition `u ⊕ v = round(u + v)`. -/
def fadd (b p : ℕ) (u v : K) : K := roundTo b p (u + v)

/-- Floating point subtraction `u ⊖ v = round(u - v)`. -/
def fsub (b p : ℕ) (u v : K) : K := roundTo b p (u - v)

/-- Floating point multiplication `u ⊗ v = round(u * v)`. -/
def fmul (b p : ℕ) (u v : K) : K := roundTo b p (u * v)

/-- Floating point division `u ⊘ v = round(u / v)`. -/
def fdiv (b p : ℕ) (u v : K) : K := roundTo b p (u / v)

theorem fadd_comm (u v : K) : fadd b p u v = fadd b p v u := by
  rw [fadd, fadd, add_comm]

theorem fmul_comm (u v : K) : fmul b p u v = fmul b p v u := by
  rw [fmul, fmul, mul_comm]

theorem fsub_eq_fadd_neg (u v : K) : fsub b p u v = fadd b p u (-v) := by
  rw [fsub, fadd, sub_eq_add_neg]

theorem fadd_neg (u v : K) : fadd b p (-u) (-v) = -fadd b p u v := by
  rw [fadd, fadd, ← neg_add, roundTo_neg]

theorem fsub_comm (u v : K) : fsub b p u v = -fsub b p v u := by
  rw [fsub, fsub, ← roundTo_neg, neg_sub]

/-- The error of each rounded operation is at most half a unit in the last place, relatively:
`u ⊕ v = (u + v)(1 + δ)` with `|δ| ≤ (1/2) b ^ (1 - p)`, and likewise for the others. -/
theorem fadd_eq_mul (hb : 1 < b) (u v : K) :
    ∃ δ : K, |δ| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) ∧ fadd b p u v = (u + v) * (1 + δ) :=
  roundTo_eq_mul hb _

theorem fmul_eq_mul (hb : 1 < b) (u v : K) :
    ∃ δ : K, |δ| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) ∧ fmul b p u v = (u * v) * (1 + δ) :=
  roundTo_eq_mul hb _

theorem fdiv_eq_mul (hb : 1 < b) (u v : K) :
    ∃ δ : K, |δ| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) ∧ fdiv b p u v = (u / v) * (1 + δ) :=
  roundTo_eq_mul hb _

/-! ### Bounds on rounded integers -/

theorem abs_roundInt_le (b : ℕ) {y : K} {M : ℤ} (h : |y| ≤ M) : |roundInt b y| ≤ M := by
  rw [abs_le] at h ⊢
  constructor
  · have := roundInt_mono b (show ((-M : ℤ) : K) ≤ y by push_cast; linarith)
    rwa [roundInt_intCast] at this
  · have := roundInt_mono b (show y ≤ ((M : ℤ) : K) from h.2)
    rwa [roundInt_intCast] at this

theorem le_abs_roundInt (b : ℕ) {y : K} {M : ℤ} (h : (M : K) ≤ |y|) : M ≤ |roundInt b y| := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    have := roundInt_mono b h
    rw [roundInt_intCast] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_neg hy] at h
    have := roundInt_mono b h
    rw [roundInt_intCast, roundInt_neg] at this
    exact this.trans (neg_le_abs _)

/-- If `N * b ^ (k - p)` is within half a unit of `x`, where `b ^ (k - 1) ≤ |x| < b ^ k`, then
`round(x) = N * b ^ (k - p)`. -/
theorem roundTo_eq_of_near (hb : 1 < b) {x : K} (hx : x ≠ 0) {k : ℤ}
    (h1 : (b : K) ^ (k - 1) ≤ |x|) (h2 : |x| < (b : K) ^ k) (N : ℤ)
    (hN : |x - N * (b : K) ^ (k - p)| < (b : K) ^ (k - p) / 2) :
    roundTo b p x = N * (b : K) ^ (k - p) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hs : (0 : K) < (b : K) ^ (k - p) := zpow_pos hb0 _
  rw [roundTo_of_bounds hb hx h1 h2, roundInt_eq_of_abs_lt b (N := N)]
  have e : ((N : K) * (b : K) ^ (k - p) - x) / (b : K) ^ (k - p) =
      N - x / (b : K) ^ (k - p) := by
    rw [sub_div, mul_div_cancel_right₀ _ hs.ne']
  rw [← e, abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_sub_comm]
  linarith

/-- A `p`-digit fraction with `|f| < c`, where `b ^ p * c` is an integer, is at most
`c - b ^ (-p)`. -/
theorem gap_of_int {P x y : K} (hP : 0 < P) {mx my : ℤ} (hx : P * x = mx) (hy : P * y = my)
    (h : x < y) : x + P⁻¹ ≤ y := by
  have h1 : (mx : K) < my := by rw [← hx, ← hy]; exact mul_lt_mul_of_pos_left h hP
  have h2 : mx < my := by exact_mod_cast h1
  have h3 : (mx : K) + 1 ≤ my := by exact_mod_cast Int.add_one_le_iff.mpr h2
  rw [← hx, ← hy] at h3
  have h4 : P * (x + P⁻¹) ≤ P * y := by rw [mul_add, mul_inv_cancel₀ hP.ne']; exact h3
  exact le_of_mul_le_mul_left h4 hP

theorem IsFrac.abs_add_le (hb : 1 < b) {f : K} (h : IsFrac b p f) :
    |f| + ((b : K) ^ p)⁻¹ ≤ 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  obtain ⟨⟨m, hm⟩, h1⟩ := h
  refine gap_of_int hP (mx := |m|) (my := (b : ℤ) ^ p) ?_ ?_ h1
  · rw [Int.cast_abs, ← hm, abs_mul, abs_of_pos hP]
  · push_cast
    ring

/-- A `p`-digit fraction `f` with `|f| < |g|`, `g` another `p`-digit fraction, satisfies
`|f| + b ^ (-p) ≤ |g|`. -/
theorem IsFrac.abs_add_le_abs (hb : 1 < b) {f g : K} (hf : IsFrac b p f) (hg : IsFrac b p g)
    (h : |f| < |g|) : |f| + ((b : K) ^ p)⁻¹ ≤ |g| := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  obtain ⟨⟨m, hm⟩, -⟩ := hf
  obtain ⟨⟨n, hn⟩, -⟩ := hg
  refine gap_of_int hP (mx := |m|) (my := |n|) ?_ ?_ h
  · rw [Int.cast_abs, ← hm, abs_mul, abs_of_pos hP]
  · rw [Int.cast_abs, ← hn, abs_mul, abs_of_pos hP]

theorem normalized_of_mul (hb : 1 < b) (hp : 1 ≤ p) {f : K} (m : ℤ) (hf : (b : K) ^ p * f = m)
    (h1 : (b : ℤ) ^ (p - 1) ≤ |m|) (h2 : |m| < (b : ℤ) ^ p) : Normalized b p f := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have := normalized_of_int (K := K) hb hp m h1 h2
  rwa [← hf, mul_div_cancel_left₀ _ (pow_pos hb0 p).ne'] at this

/-! ### Algorithm N -/

/-- Step N5 on a fraction: `f` rounded to `p` places after the radix point. -/
def roundFrac (b p : ℕ) (f : K) : K := (roundInt b ((b : K) ^ p * f) : K) / (b : K) ^ p

/-- For `1 / b ≤ |f| < 1`, `round(f * b ^ j)` rounds `f` to `p` places. -/
theorem roundTo_of_range (hb : 1 < b) {f : K} (h1 : (b : K)⁻¹ ≤ |f|) (h2 : |f| < 1) (j : ℤ) :
    roundTo b p (f * (b : K) ^ j) = roundFrac b p f * (b : K) ^ j := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hf : f ≠ 0 := by
    rintro rfl
    rw [abs_zero] at h1
    exact absurd h1 (not_le.2 (inv_pos.2 hb0))
  rw [roundTo_mul_zpow hb, roundTo_of_bounds hb hf (k := 0)]
  · rw [roundFrac, zero_sub, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm f, div_eq_mul_inv]
  · rw [zero_sub, zpow_neg_one]
    exact h1
  · rw [zpow_zero]
    exact h2

theorem roundFrac_normalized (hb : 1 < b) (hp : 1 ≤ p) {f : K} (h1 : (b : K)⁻¹ ≤ |f|)
    (h2 : |f| < 1) (h3 : |roundFrac b p f| ≠ 1) : Normalized b p (roundFrac b p f) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  have hpp : (b : K) ^ (p - 1) = (b : K) ^ p * (b : K)⁻¹ := by
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ hb0.ne', mul_one]
  set N := roundInt b ((b : K) ^ p * f) with hN
  have d1 : (b : ℤ) ^ (p - 1) ≤ |N| := by
    apply le_abs_roundInt
    push_cast
    rw [hpp, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left h1 hP.le
  have d2 : |N| ≤ (b : ℤ) ^ p := by
    apply abs_roundInt_le
    push_cast
    rw [abs_mul, abs_of_pos hP]
    calc (b : K) ^ p * |f| ≤ (b : K) ^ p * 1 := mul_le_mul_of_nonneg_left h2.le hP.le
      _ = (b : K) ^ p := mul_one _
  rcases d2.lt_or_eq with d2 | d2
  · exact normalized_of_int hb hp N d1 d2
  · exfalso
    apply h3
    rw [roundFrac, ← hN, abs_div, abs_of_pos hP, ← Int.cast_abs, d2]
    push_cast
    exact div_self hP.ne'

/-- A fraction rounded from `|f| ≤ 1 - b ^ (-p)` stays below `1` in absolute value. -/
theorem abs_roundFrac_lt_one (hb : 1 < b) {f : K} (h : |f| ≤ 1 - ((b : K) ^ p)⁻¹) :
    |roundFrac b p f| < 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  have hN : |roundInt b ((b : K) ^ p * f)| ≤ (b : ℤ) ^ p - 1 := by
    apply abs_roundInt_le
    push_cast
    rw [abs_mul, abs_of_pos hP]
    have := mul_le_mul_of_nonneg_left h hP.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hP.ne'] at this
  have hN' : ((|roundInt b ((b : K) ^ p * f)| : ℤ) : K) ≤ (b : K) ^ p - 1 := by
    exact_mod_cast hN
  rw [roundFrac, abs_div, abs_of_pos hP, div_lt_one hP, ← Int.cast_abs]
  linarith

/-- Steps N3 and N2: shift the fraction left, at most `n` times, until `1 / b ≤ |f|`. -/
def scaleLeft (b : ℕ) : ℕ → ℤ → K → ℤ × K
  | 0, e, f => (e, f)
  | n + 1, e, f => if (b : K)⁻¹ ≤ |f| then (e, f) else scaleLeft b n (e - 1) (b * f)

theorem scaleLeft_val (hb : 1 < b) (n : ℕ) (q e : ℤ) (f : K) :
    val b q (scaleLeft b n e f) = val b q (e, f) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  induction n generalizing e f with
  | zero => rfl
  | succ n ih =>
    rw [scaleLeft]
    split_ifs
    · rfl
    · rw [ih]
      simp only [val]
      rw [show e - 1 - q = (e - q) - 1 by ring, zpow_sub_one₀ hb0.ne']
      linear_combination (f * (b : K) ^ (e - q)) * mul_inv_cancel₀ hb0.ne'

theorem scaleLeft_range (hb : 1 < b) (n : ℕ) (e : ℤ) {f : K} (h1 : |f| < 1)
    (h2 : (b : K)⁻¹ ≤ (b : K) ^ n * |f|) :
    (b : K)⁻¹ ≤ |(scaleLeft b n e f).2| ∧ |(scaleLeft b n e f).2| < 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  induction n generalizing e f with
  | zero =>
    rw [pow_zero, one_mul] at h2
    exact ⟨h2, h1⟩
  | succ n ih =>
    rw [scaleLeft]
    split_ifs with h
    · exact ⟨h, h1⟩
    · push_neg at h
      apply ih
      · rw [abs_mul, abs_of_pos hb0]
        calc (b : K) * |f| < b * (b : K)⁻¹ := mul_lt_mul_of_pos_left h hb0
          _ = 1 := mul_inv_cancel₀ hb0.ne'
      · rw [abs_mul, abs_of_pos hb0, ← mul_assoc, ← pow_succ]
        exact h2

/-- Steps N1 to N4 before rounding: on fraction overflow (`|f| ≥ 1`) shift right once, otherwise
shift left until the fraction is normalized, with at most `n` shifts. -/
def prenorm (b n : ℕ) (w : ℤ × K) : ℤ × K :=
  if 1 ≤ |w.2| then (w.1 + 1, w.2 / b) else scaleLeft b n w.1 w.2

theorem prenorm_val (hb : 1 < b) (n : ℕ) (q : ℤ) (w : ℤ × K) :
    val b q (prenorm b n w) = val b q w := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  unfold prenorm
  split_ifs
  · simp only [val]
    rw [show w.1 + 1 - q = (w.1 - q) + 1 by ring, zpow_add_one₀ hb0.ne', div_eq_mul_inv]
    linear_combination (w.2 * (b : K) ^ (w.1 - q)) * inv_mul_cancel₀ hb0.ne'
  · exact scaleLeft_val hb n q w.1 w.2

theorem prenorm_range (hb : 1 < b) (n : ℕ) {w : ℤ × K} (h1 : |w.2| < b)
    (h2 : (b : K)⁻¹ ≤ (b : K) ^ n * |w.2|) :
    (b : K)⁻¹ ≤ |(prenorm b n w).2| ∧ |(prenorm b n w).2| < 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  unfold prenorm
  split_ifs with h
  · show (b : K)⁻¹ ≤ |w.2 / b| ∧ |w.2 / b| < 1
    rw [abs_div, abs_of_pos hb0]
    constructor
    · rw [le_div_iff₀ hb0, inv_mul_cancel₀ hb0.ne']
      exact h
    · rw [div_lt_one hb0]
      exact h1
  · push_neg at h
    exact scaleLeft_range hb n w.1 h h2

theorem prenorm_one {w : ℤ × K} (h : |w.2| < 1) :
    prenorm b 1 w = if (b : K)⁻¹ ≤ |w.2| then w else (w.1 - 1, b * w.2) := by
  unfold prenorm
  rw [if_neg (not_le.2 h)]
  rfl

/-- Algorithm N: normalize the raw pair `w = (e, f)`, allowing at most `n` left shifts. A zero
fraction gives `(e, 0)` (the book sets the exponent to its lowest value, which does not exist
here). After rounding, a fraction of absolute value `1` (rounding overflow, step N6) is shifted
right once more; rounding `±1/b` again in step N5 would not change it. -/
def normalize (b p n : ℕ) (w : ℤ × K) : ℤ × K :=
  if w.2 = 0 then (w.1, 0)
  else if |roundFrac b p (prenorm b n w).2| = 1 then
    ((prenorm b n w).1 + 1, roundFrac b p (prenorm b n w).2 / b)
  else ((prenorm b n w).1, roundFrac b p (prenorm b n w).2)

/-- Rounding overflow in step N6: the rounded fraction has absolute value `1`. -/
def RoundingOverflow (b p n : ℕ) (w : ℤ × K) : Prop :=
  w.2 ≠ 0 ∧ |roundFrac b p (prenorm b n w).2| = 1

instance (b p n : ℕ) (w : ℤ × K) : Decidable (RoundingOverflow b p n w) :=
  inferInstanceAs (Decidable (w.2 ≠ 0 ∧ |roundFrac b p (prenorm b n w).2| = 1))

/-- Algorithm N computes the rounded value of the raw pair, as long as `|f| < b` and `n` left
shifts suffice to normalize `f`. -/
theorem normalize_val (hb : 1 < b) (n : ℕ) (q : ℤ) {w : ℤ × K} (h1 : |w.2| < b)
    (h2 : w.2 ≠ 0 → (b : K)⁻¹ ≤ (b : K) ^ n * |w.2|) :
    val b q (normalize b p n w) = roundTo b p (val b q w) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  unfold normalize
  split_ifs with h0 h3
  · simp [val, h0]
  · obtain ⟨r1, r2⟩ := prenorm_range hb n h1 (h2 h0)
    rw [← prenorm_val hb n q w]
    simp only [val]
    rw [roundTo_of_range hb r1 r2,
      show (prenorm b n w).1 + 1 - q = ((prenorm b n w).1 - q) + 1 by ring,
      zpow_add_one₀ hb0.ne', div_eq_mul_inv]
    linear_combination (roundFrac b p (prenorm b n w).2 * (b : K) ^ ((prenorm b n w).1 - q)) *
      inv_mul_cancel₀ hb0.ne'
  · obtain ⟨r1, r2⟩ := prenorm_range hb n h1 (h2 h0)
    rw [← prenorm_val hb n q w]
    simp only [val]
    rw [roundTo_of_range hb r1 r2]

theorem normalize_zero (n : ℕ) {w : ℤ × K} (h0 : w.2 = 0) : (normalize b p n w).2 = 0 := by
  simp [normalize, h0]

/-- The fraction computed by Algorithm N from a nonzero fraction is normalized. -/
theorem normalize_frac (hb : 1 < b) (hp : 1 ≤ p) (n : ℕ) {w : ℤ × K} (h1 : |w.2| < b)
    (h2 : w.2 ≠ 0 → (b : K)⁻¹ ≤ (b : K) ^ n * |w.2|) (h0 : w.2 ≠ 0) :
    Normalized b p (normalize b p n w).2 := by
  unfold normalize
  rw [if_neg h0]
  split_ifs with h3
  · show Normalized b p (roundFrac b p (prenorm b n w).2 / b)
    rcases (abs_eq zero_le_one).1 h3 with h | h
    · rw [h, one_div]
      exact normalized_inv hb hp
    · rw [h, neg_div, one_div]
      exact (normalized_inv hb hp).neg
  · obtain ⟨r1, r2⟩ := prenorm_range hb n h1 (h2 h0)
    exact roundFrac_normalized hb hp r1 r2 h3

/-! ### Algorithm A -/

/-- If `f` is normalized and `|t| < b ^ (-1 - p) / 2`, then `f + t` rounds to `f`: this is why
step A4 may drop `v` when `e_u - e_v ≥ p + 2`. -/
theorem roundTo_add_small (hb : 1 < b) {f t : K} (hf : Normalized b p f)
    (ht : |t| < (b : K) ^ (-1 - (p : ℤ)) / 2) : roundTo b p (f + t) = f := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : K) ≤ b := by exact_mod_cast hb
  obtain ⟨m, hm, -⟩ := hf.1.exists_int hb
  obtain ⟨u, hu⟩ : ∃ u : K, u = (b : K) ^ (-(p : ℤ)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : K, c = (b : K)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ zpow_pos hb0 _
  have hc0 : 0 < c := hc ▸ inv_pos.2 hb0
  have hbc : (b : K) * c = 1 := by rw [hc, mul_inv_cancel₀ hb0.ne']
  have hu1 : u ≤ 1 := by
    rw [hu]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hb.le) (by omega)
  have hv : (b : K) ^ (-1 - (p : ℤ)) = u * c := by
    rw [hu, hc, ← zpow_neg_one, ← zpow_add₀ hb0.ne']
    congr 1
    ring
  rw [← hu] at hm
  rw [hv] at ht
  have hcle : c ≤ 2⁻¹ := hc ▸ inv_anti₀ (by norm_num) hb2
  have huc : u * c ≤ u / 2 := by
    have := mul_le_mul_of_nonneg_left hcle hu0.le
    linarith
  have huc' : u * c ≤ c := mul_le_of_le_one_left hc0.le hu1
  have hcc : c * c ≤ c / 2 := by
    have := mul_le_mul_of_nonneg_left hcle hc0.le
    linarith
  have hf2 : c ≤ |f| := hc ▸ hf.2
  have hf1 : |f| + ((b : K) ^ p)⁻¹ ≤ 1 := hf.1.abs_add_le hb
  have hPu : ((b : K) ^ p)⁻¹ = u := by rw [hu, zpow_neg, zpow_natCast]
  rw [hPu] at hf1
  have hlo : |f| - |t| ≤ |f + t| := by
    have := abs_sub_abs_le_abs_sub f (-t)
    rwa [abs_neg, sub_neg_eq_add] at this
  have hhi : |f + t| ≤ |f| + |t| := by
    have := abs_sub_abs_le_abs_sub (f + t) t
    rw [add_sub_cancel_right] at this
    linarith
  have ht0 := abs_nonneg t
  have hx : f + t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlo
    linarith
  have hfm : (m : K) * u = f := hm.symm
  rcases le_or_gt c |f + t| with hA | hB
  · rw [roundTo_eq_of_near hb hx (k := 0) (by rw [zero_sub, zpow_neg_one, ← hc]; exact hA)
      (by rw [zpow_zero]; linarith) m (by rw [zero_sub, ← hu, hfm, add_sub_cancel_left]; linarith)]
    rw [zero_sub, ← hu, hfm]
  · have hmb : ((m * b : ℤ) : K) * (b : K) ^ (-1 - (p : ℤ)) = f := by
      rw [hv, ← hfm]
      push_cast
      linear_combination ((m : K) * u) * hbc
    have hk : (-1 : ℤ) - p = -1 - (p : ℤ) := rfl
    rw [roundTo_eq_of_near hb hx (k := -1)
      (by
        rw [show (-1 : ℤ) - 1 = -1 + -1 by norm_num, zpow_add₀ hb0.ne', zpow_neg_one, ← hc]
        linarith)
      (by rw [zpow_neg_one, ← hc]; exact hB) (m * b)
      (by rw [hmb, add_sub_cancel_left, hv]; linarith)]
    exact hmb

/-- Steps A2 to A5 for `e_u ≥ e_v`: if `e_u - e_v ≥ p + 2` keep `f_u`, otherwise add
`f_v / b ^ (e_u - e_v)` to it; the exponent is `e_u`. -/
def addAligned (b p : ℕ) (u v : ℤ × K) : ℤ × K :=
  if (p : ℤ) + 2 ≤ u.1 - v.1 then u else (u.1, u.2 + v.2 / (b : K) ^ (u.1 - v.1))

/-- Steps A1 to A5: swap the operands if `e_u < e_v`, then align them. The result is the raw pair
passed to Algorithm N. -/
def addPre (b p : ℕ) (u v : ℤ × K) : ℤ × K :=
  if u.1 < v.1 then addAligned b p v u else addAligned b p u v

/-- Algorithm A: floating point addition of the pairs `u` and `v`. At most `2 p + 1` left shifts
are ever needed in the normalization. -/
def addA (b p : ℕ) (u v : ℤ × K) : ℤ × K := normalize b p (2 * p + 1) (addPre b p u v)

theorem addAligned_cond (hb : 1 < b) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) (hd : v.1 ≤ u.1) :
    |(addAligned b p u v).2| < b ∧
      ((addAligned b p u v).2 ≠ 0 →
        (b : K)⁻¹ ≤ (b : K) ^ (2 * p + 1) * |(addAligned b p u v).2|) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : K) < b := by exact_mod_cast hb
  have hb2 : (2 : K) ≤ b := by exact_mod_cast hb
  obtain ⟨D, hD⟩ : ∃ D : ℕ, u.1 - v.1 = D := ⟨(u.1 - v.1).toNat, by omega⟩
  have hDK : (b : K) ^ (u.1 - v.1) = (b : K) ^ D := by rw [hD, zpow_natCast]
  have hQ : (1 : K) ≤ (b : K) ^ D := one_le_pow₀ hb1.le
  have hinv : (b : K)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hb1).le
  unfold addAligned
  split_ifs with h
  · refine ⟨hu.1.2.trans hb1, fun _ => ?_⟩
    calc (b : K)⁻¹ ≤ |u.2| := hu.2
      _ ≤ (b : K) ^ (2 * p + 1) * |u.2| :=
        le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb1.le)
  · show |u.2 + v.2 / (b : K) ^ (u.1 - v.1)| < b ∧
      (u.2 + v.2 / (b : K) ^ (u.1 - v.1) ≠ 0 →
        (b : K)⁻¹ ≤ (b : K) ^ (2 * p + 1) * |u.2 + v.2 / (b : K) ^ (u.1 - v.1)|)
    rw [hDK]
    have hQ0 : (0 : K) < (b : K) ^ D := by positivity
    constructor
    · have h1 : |v.2 / (b : K) ^ D| ≤ |v.2| := by
        rw [abs_div, abs_of_pos hQ0]
        exact div_le_self (abs_nonneg _) hQ
      have h2 := abs_sub_abs_le_abs_sub (u.2 + v.2 / (b : K) ^ D) (v.2 / (b : K) ^ D)
      rw [add_sub_cancel_right] at h2
      have := hu.1.2
      have := hv.1.2
      linarith
    · intro hw
      obtain ⟨mu, hmu, -⟩ := hu.1.exists_int hb
      obtain ⟨mv, hmv, -⟩ := hv.1.exists_int hb
      have hP0 : (0 : K) < (b : K) ^ p := pow_pos hb0 p
      have hZ : (b : K) ^ (p + D) * (u.2 + v.2 / (b : K) ^ D) =
          ((mu * (b : ℤ) ^ D + mv : ℤ) : K) := by
        rw [hmu, hmv, zpow_neg, zpow_natCast, pow_add, div_eq_mul_inv]
        push_cast
        linear_combination ((mu : K) * (b : K) ^ D + (mv : K) * (b : K) ^ D * ((b : K) ^ D)⁻¹) *
          mul_inv_cancel₀ hP0.ne' + (mv : K) * mul_inv_cancel₀ hQ0.ne'
      have hZ0 : mu * (b : ℤ) ^ D + mv ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hZ
        exact hw ((mul_eq_zero.1 hZ).resolve_left (by positivity))
      have hZ1 : (1 : K) ≤ |((mu * (b : ℤ) ^ D + mv : ℤ) : K)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hZ0
      rw [← hZ, abs_mul, abs_of_pos (by positivity)] at hZ1
      push_neg at h
      obtain ⟨c, hc⟩ : ∃ c : ℕ, 2 * p + 1 = c + (p + D) := ⟨p + 1 - D, by omega⟩
      rw [hc, pow_add, mul_assoc]
      calc (b : K)⁻¹ ≤ 1 := hinv
        _ ≤ (b : K) ^ c * ((b : K) ^ (p + D) * |u.2 + v.2 / (b : K) ^ D|) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1.le) hZ1

theorem roundTo_addAligned (hb : 1 < b) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) (hd : v.1 ≤ u.1) :
    roundTo b p (val b q (addAligned b p u v)) = roundTo b p (val b q u + val b q v) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : K) < b := by exact_mod_cast hb
  have hb2 : (2 : K) ≤ b := by exact_mod_cast hb
  have hD0 : (0 : K) < (b : K) ^ (u.1 - v.1) := zpow_pos hb0 _
  have E : val b q u + val b q v = val b q (u.1, u.2 + v.2 / (b : K) ^ (u.1 - v.1)) := by
    have hD : (b : K) ^ (u.1 - q) = (b : K) ^ (u.1 - v.1) * (b : K) ^ (v.1 - q) := by
      rw [← zpow_add₀ hb0.ne']
      congr 1
      ring
    simp only [val]
    rw [hD]
    linear_combination (-(v.2 * (b : K) ^ (v.1 - q))) * inv_mul_cancel₀ hD0.ne'
  rw [E]
  unfold addAligned
  split_ifs with h
  · simp only [val]
    rw [roundTo_frac hb hu.1, roundTo_mul_zpow hb, roundTo_add_small hb hu]
    rw [abs_div, abs_of_pos hD0, div_lt_iff₀ hD0]
    have h3 : (b : K) ^ (-1 - (p : ℤ)) * (b : K) ^ (u.1 - v.1) =
        (b : K) ^ (u.1 - v.1 - 1 - p) := by
      rw [← zpow_add₀ hb0.ne']
      congr 1
      ring
    have h4 : (b : K) ^ (1 : ℤ) ≤ (b : K) ^ (u.1 - v.1 - 1 - p) :=
      zpow_le_zpow_right₀ hb1.le (by omega)
    rw [zpow_one] at h4
    have := hv.1.2
    linarith
  · rfl

/-- Algorithm A computes `u ⊕ v = round(u + v)` for normalized `u` and `v`. -/
theorem addA_val (hb : 1 < b) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) :
    val b q (addA b p u v) = fadd b p (val b q u) (val b q v) := by
  unfold addA addPre
  split_ifs with h
  · obtain ⟨c1, c2⟩ := addAligned_cond hb hv hu h.le
    rw [normalize_val hb _ q c1 c2, roundTo_addAligned hb q hv hu h.le, fadd, add_comm]
  · obtain ⟨c1, c2⟩ := addAligned_cond hb hu hv (not_lt.1 h)
    rw [normalize_val hb _ q c1 c2, roundTo_addAligned hb q hu hv (not_lt.1 h), fadd]

/-- The fraction computed by Algorithm A is zero or normalized. -/
theorem addA_frac (hb : 1 < b) (hp : 1 ≤ p) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) :
    (addA b p u v).2 = 0 ∨ Normalized b p (addA b p u v).2 := by
  unfold addA addPre
  split_ifs with h
  · obtain ⟨c1, c2⟩ := addAligned_cond hb hv hu h.le
    by_cases h0 : (addAligned b p v u).2 = 0
    · exact Or.inl (normalize_zero _ h0)
    · exact Or.inr (normalize_frac hb hp _ c1 c2 h0)
  · obtain ⟨c1, c2⟩ := addAligned_cond hb hu hv (not_lt.1 h)
    by_cases h0 : (addAligned b p u v).2 = 0
    · exact Or.inl (normalize_zero _ h0)
    · exact Or.inr (normalize_frac hb hp _ c1 c2 h0)

/-! ### Algorithm M -/

/-- Algorithm M for multiplication: `(e_u + e_v - q, f_u f_v)`, then Algorithm N. One left shift
is enough, by Eq. (9). -/
def mulM (b p : ℕ) (q : ℤ) (u v : ℤ × K) : ℤ × K := normalize b p 1 (u.1 + v.1 - q, u.2 * v.2)

/-- Algorithm M for division: `(e_u - e_v + q + 1, (f_u / b) / f_v)`, then Algorithm N. -/
def divM (b p : ℕ) (q : ℤ) (u v : ℤ × K) : ℤ × K :=
  normalize b p 1 (u.1 - v.1 + q + 1, u.2 / b / v.2)

/-- Eq. (9) for multiplication: `1 / b ^ 2 ≤ |f_u f_v| < 1`. -/
theorem mul_frac_bounds (hb : 1 < b) {f g : K} (hf : Normalized b p f) (hg : Normalized b p g) :
    ((b : K) ^ 2)⁻¹ ≤ |f * g| ∧ |f * g| < 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  rw [abs_mul]
  constructor
  · rw [pow_two, mul_inv]
    exact mul_le_mul hf.2 hg.2 (inv_pos.2 hb0).le (abs_nonneg _)
  · calc |f| * |g| < 1 * 1 := mul_lt_mul'' hf.1.2 hg.1.2 (abs_nonneg _) (abs_nonneg _)
      _ = 1 := one_mul 1

/-- Eq. (9) for division: `1 / b ^ 2 < |(f_u / b) / f_v| < 1`. -/
theorem div_frac_bounds (hb : 1 < b) {f g : K} (hf : Normalized b p f) (hg : Normalized b p g) :
    ((b : K) ^ 2)⁻¹ < |f / b / g| ∧ |f / b / g| < 1 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hg0 : 0 < |g| := abs_pos.2 (hg.ne_zero hb)
  have hbi : (0 : K) < (b : K)⁻¹ := inv_pos.2 hb0
  rw [abs_div, abs_div, abs_of_pos hb0]
  constructor
  · rw [lt_div_iff₀ hg0]
    calc ((b : K) ^ 2)⁻¹ * |g| < ((b : K) ^ 2)⁻¹ * 1 :=
          mul_lt_mul_of_pos_left hg.1.2 (by positivity)
      _ = (b : K)⁻¹ * (b : K)⁻¹ := by rw [pow_two, mul_inv, mul_one]
      _ ≤ |f| * (b : K)⁻¹ := mul_le_mul_of_nonneg_right hf.2 hbi.le
      _ = |f| / b := (div_eq_mul_inv _ _).symm
  · rw [div_lt_one hg0, div_eq_mul_inv]
    calc |f| * (b : K)⁻¹ < 1 * (b : K)⁻¹ := mul_lt_mul_of_pos_right hf.1.2 hbi
      _ = (b : K)⁻¹ := one_mul _
      _ ≤ |g| := hg.2

theorem mulM_cond (hb : 1 < b) {f g : K} (hf : Normalized b p f) (hg : Normalized b p g) :
    |f * g| < b ∧ (f * g ≠ 0 → (b : K)⁻¹ ≤ (b : K) ^ 1 * |f * g|) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : K) < b := by exact_mod_cast hb
  obtain ⟨h1, h2⟩ := mul_frac_bounds hb hf hg
  refine ⟨h2.trans hb1, fun _ => ?_⟩
  rw [pow_one]
  calc (b : K)⁻¹ = b * ((b : K) ^ 2)⁻¹ := by
        rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
    _ ≤ b * |f * g| := mul_le_mul_of_nonneg_left h1 hb0.le

theorem divM_cond (hb : 1 < b) {f g : K} (hf : Normalized b p f) (hg : Normalized b p g) :
    |f / b / g| < b ∧ (f / b / g ≠ 0 → (b : K)⁻¹ ≤ (b : K) ^ 1 * |f / b / g|) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : K) < b := by exact_mod_cast hb
  obtain ⟨h1, h2⟩ := div_frac_bounds hb hf hg
  refine ⟨h2.trans hb1, fun _ => ?_⟩
  rw [pow_one]
  calc (b : K)⁻¹ = b * ((b : K) ^ 2)⁻¹ := by
        rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
    _ ≤ b * |f / b / g| := mul_le_mul_of_nonneg_left h1.le hb0.le

/-- Algorithm M computes `u ⊗ v = round(u v)` for normalized `u` and `v`. -/
theorem mulM_val (hb : 1 < b) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) :
    val b q (mulM b p q u v) = fmul b p (val b q u) (val b q v) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨c1, c2⟩ := mulM_cond hb hu hv
  unfold mulM
  rw [normalize_val hb 1 q c1 c2, fmul]
  congr 1
  simp only [val]
  have : (b : K) ^ (u.1 + v.1 - q - q) = (b : K) ^ (u.1 - q) * (b : K) ^ (v.1 - q) := by
    rw [← zpow_add₀ hb0.ne']
    congr 1
    ring
  rw [this]
  ring

/-- Algorithm M computes `u ⊘ v = round(u / v)` for normalized `u` and `v`. -/
theorem divM_val (hb : 1 < b) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) :
    val b q (divM b p q u v) = fdiv b p (val b q u) (val b q v) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hg : v.2 ≠ 0 := hv.ne_zero hb
  obtain ⟨c1, c2⟩ := divM_cond hb hu hv
  unfold divM
  rw [normalize_val hb 1 q c1 c2, fdiv]
  congr 1
  simp only [val]
  have : (b : K) ^ (u.1 - v.1 + q + 1 - q) =
      (b : K) ^ (u.1 - q) * ((b : K) ^ (v.1 - q))⁻¹ * b := by
    rw [← zpow_neg, ← zpow_add₀ hb0.ne', ← zpow_add_one₀ hb0.ne']
    congr 1
    ring
  have hB : (b : K) ^ (v.1 - q) ≠ 0 := (zpow_pos hb0 _).ne'
  rw [this]
  field_simp

/-- The fraction computed by Algorithm M is normalized (multiplication). -/
theorem mulM_frac (hb : 1 < b) (hp : 1 ≤ p) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) : Normalized b p (mulM b p q u v).2 := by
  obtain ⟨c1, c2⟩ := mulM_cond hb hu hv
  exact normalize_frac hb hp 1 (w := (u.1 + v.1 - q, u.2 * v.2)) c1 c2
    (mul_ne_zero (hu.ne_zero hb) (hv.ne_zero hb))

/-- The fraction computed by Algorithm M is normalized (division). -/
theorem divM_frac (hb : 1 < b) (hp : 1 ≤ p) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) : Normalized b p (divM b p q u v).2 := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨c1, c2⟩ := divM_cond hb hu hv
  exact normalize_frac hb hp 1 (w := (u.1 - v.1 + q + 1, u.2 / b / v.2)) c1 c2
    (div_ne_zero (div_ne_zero (hu.ne_zero hb) hb0.ne') (hv.ne_zero hb))

/-- Exercise 12: rounding overflow cannot occur in the normalization of a quotient. -/
theorem divM_no_overflow (hb : 1 < b) (q : ℤ) {u v : ℤ × K} (hu : Normalized b p u.2)
    (hv : Normalized b p v.2) : ¬ RoundingOverflow b p 1 (u.1 - v.1 + q + 1, u.2 / b / v.2) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hP : (0 : K) < (b : K) ^ p := pow_pos hb0 p
  have hG : 0 < |v.2| := abs_pos.2 (hv.ne_zero hb)
  have hF1 := hu.1.abs_add_le hb
  have hG1 := hv.1.2
  have hPi : 0 ≤ ((b : K) ^ p)⁻¹ := (inv_pos.2 hP).le
  have hlt := (div_frac_bounds hb hu hv).2
  rintro ⟨-, h⟩
  have key : |(prenorm b 1 (u.1 - v.1 + q + 1, u.2 / b / v.2)).2| ≤ 1 - ((b : K) ^ p)⁻¹ := by
    rw [prenorm_one hlt]
    split_ifs with h1
    · show |u.2 / b / v.2| ≤ 1 - ((b : K) ^ p)⁻¹
      have hbG : 1 ≤ (b : K) * |v.2| := by
        have := mul_le_mul_of_nonneg_left hv.2 hb0.le
        rwa [mul_inv_cancel₀ hb0.ne'] at this
      rw [abs_div, abs_div, abs_of_pos hb0, div_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hbG (show 0 ≤ 1 - ((b : K) ^ p)⁻¹ by
        linarith [abs_nonneg u.2])
      linarith
    · show |(b : K) * (u.2 / b / v.2)| ≤ 1 - ((b : K) ^ p)⁻¹
      push_neg at h1
      have e : (b : K) * (u.2 / b / v.2) = u.2 / v.2 := by
        field_simp
      have hFG : |u.2| < |v.2| := by
        rw [abs_div, abs_div, abs_of_pos hb0, div_div, div_lt_iff₀ (by positivity),
          ← mul_assoc, inv_mul_cancel₀ hb0.ne', one_mul] at h1
        exact h1
      have hgap := hu.1.abs_add_le_abs hb hv.1 hFG
      rw [e, abs_div, div_le_iff₀ hG]
      have : ((b : K) ^ p)⁻¹ * |v.2| ≤ ((b : K) ^ p)⁻¹ :=
        mul_le_of_le_one_right hPi hG1.le
      linarith
  exact (abs_roundFrac_lt_one hb key).ne h

/-! ### Exponent underflow replaced by zero, and Smith's division -/

/-- Rounding with exponent underflow replaced by zero, for excess `0` numbers whose exponent is
at least `emin`: a rounded result below `b ^ (emin - 1)` in absolute value, the smallest
normalized magnitude, becomes `0` (the setting of exercise 9). -/
def roundFlush (b p : ℕ) (emin : ℤ) (x : K) : K :=
  if |roundTo b p x| < (b : K) ^ (emin - 1) then 0 else roundTo b p x

/-- Smith's algorithm for `(a + b i) / (c + d i)` (exercise 16), written with exact operations:
if `|d| ≤ |c|`, then `r = d / c`, `s = c + r d`, and the real and imaginary parts are
`(a + b r) / s` and `(b - a r) / s`; otherwise the roles of `c` and `d` are exchanged. The sum
`c ^ 2 + d ^ 2` is never formed. -/
def smith (a b c d : K) : K × K :=
  if |d| ≤ |c| then
    ((a + b * (d / c)) / (c + d / c * d), (b - a * (d / c)) / (c + d / c * d))
  else
    ((a * (c / d) + b) / (d + c / d * c), (b * (c / d) - a) / (d + c / d * c))

/-- Smith's formulas are exact: `(x + y i)(c + d i) = a + b i` for `(x, y) = smith a b c d`. -/
theorem smith_spec (a b c d : K) (h : c ≠ 0 ∨ d ≠ 0) :
    (smith a b c d).1 * c - (smith a b c d).2 * d = a ∧
      (smith a b c d).1 * d + (smith a b c d).2 * c = b := by
  unfold smith
  split_ifs with hdc
  · have hc : c ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hdc
      have hd : d = 0 := abs_eq_zero.1 (le_antisymm hdc (abs_nonneg d))
      tauto
    have hpos : 0 < c * c + d * d := by nlinarith [mul_self_pos.2 hc, mul_self_nonneg d]
    have hs : c + d / c * d ≠ 0 := by
      have : c + d / c * d = (c * c + d * d) / c := by field_simp
      rw [this]
      exact div_ne_zero hpos.ne' hc
    constructor <;> field_simp <;> ring
  · have hd : d ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hdc
      exact hdc (abs_nonneg c)
    have hpos : 0 < d * d + c * c := by nlinarith [mul_self_pos.2 hd, mul_self_nonneg c]
    have hs : d + c / d * c ≠ 0 := by
      have : d + c / d * c = (d * d + c * c) / d := by field_simp
      rw [this]
      exact div_ne_zero hpos.ne' hd
    constructor <;> field_simp <;> ring

end Field

/-! ### Decimal examples -/

/-- Floating point addition is not associative: with `b = 10` and `p = 3`,
`(1000 ⊕ 4) ⊕ 4 = 1000` while `1000 ⊕ (4 ⊕ 4) = 1010`. -/
theorem fadd_not_assoc :
    fadd 10 3 (fadd 10 3 (1000 : ℚ) 4) 4 = 1000 ∧ fadd 10 3 (1000 : ℚ) (fadd 10 3 4 4) = 1010 := by
  decide +kernel

/-- Floating point multiplication is not associative: with `b = 10` and `p = 3`,
`(1.01 ⊗ 1.01) ⊗ 1.29 = 1.32` while `1.01 ⊗ (1.01 ⊗ 1.29) = 1.31`. -/
theorem fmul_not_assoc :
    fmul 10 3 (fmul 10 3 (101 / 100 : ℚ) (101 / 100)) (129 / 100) = 132 / 100 ∧
      fmul 10 3 (101 / 100 : ℚ) (fmul 10 3 (101 / 100) (129 / 100)) = 131 / 100 := by
  decide +kernel

/-- The tie rule at work in Algorithm A (the remark after exercise 4): with `b = 10`, `p = 8`,
`(45, -.50000000) ⊕ (54, +.10000000)` gives `.99999999|5`, which rounds up because `b / 2` is
odd, and the rounding overflow gives `(54, +.10000000)`. -/
theorem addA_tie :
    addA 10 8 ((45 : ℤ), (-50000000 / 10 ^ 8 : ℚ)) (54, 10000000 / 10 ^ 8) =
      (54, 10000000 / 10 ^ 8) := by
  decide +kernel

end TAOCP.S4_2_1
