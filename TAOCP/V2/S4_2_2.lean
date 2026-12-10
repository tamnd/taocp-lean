/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Section 4.2.2: accuracy of floating point arithmetic

The model is the one of `TAOCP/V2/S4_2_1.lean`: `roundTo b p x` rounds `x` to `p` significant
base `b` digits with the tie rule of step N5, and `u ⊕ v`, `u ⊖ v`, `u ⊗ v`, `u ⊘ v` are the
rounded exact results `fadd`, `fsub`, `fmul`, `fdiv`. Exponents are unbounded, so the
hypothesis "no exponent overflow or underflow" of the section is built in. The commutative law
(2), the laws (3), (4) and (7) and the relative error bounds `u ⊕ v = (u + v)(1 + δ)` with
`|δ| ≤ (1/2) b ^ (1 - p)` for `⊕`, `⊗`, `⊘` are already in Section 4.2.1 (`fadd_comm`,
`fsub_eq_fadd_neg`, `fadd_neg`, `fsub_comm`, `fadd_eq_mul`, `fmul_eq_mul`, `fdiv_eq_mul`).

The file defines:

* `IsFP b p x`: `x` is a `p`-digit floating point number, `x = m * b ^ j` with `|m| < b ^ p`;
* `Mult b k x`: `x` is an integer multiple of `b ^ k`, the congruence used for tails (44);
* the relations `Prec`, `Sim`, `Succ`, `Approx` of (21) to (24) on pairs `(e, f)`.

It proves:

* that rounding gives the nearest floating point number (`abs_roundTo_sub_le_of_isFP`) and is
  monotone (`roundTo_mono`, Eq. (11)), and that `round(x) = 0` only for `x = 0`;
* the laws (5), (6) and (8) (`fadd_eq_zero_iff`, `fadd_zero`, `fadd_mono`), the identities for
  `⊗` and `⊘` that follow them in the text, and the relative error of `⊖`;
* that the rounding error of a sum of floating point numbers is a floating point number
  (`isFP_add_sub_roundTo`), Lemma T (`isFP_sub_tail`), Theorem A (`thmA`, `thmA'`), Theorem B
  (`thmB`) with the relations (46) (`thmB_exact`) and Theorem C (`thmC`) of Dekker, with the exact subtraction of nearby numbers
  (`isFP_sub_of_close`, `fsub_eq_sub_of_le_two_mul`);
* the consequences (25), (26), (28), (33), (34) of the definitions of the relations;
* decimal examples, checked by `decide +kernel` over `ℚ`, where the associative law of `⊕`
  fails (Eq. (1)), the distributive law fails, Theorem C fails for `b = 10`, and the example
  after Theorem D.

Left out: the error analysis of sums and standard deviations (Eqs. (14) to (19)), Theorem D in
general (only the worked example is checked), unnormalized arithmetic, and interval arithmetic.
-/

namespace TAOCP.S4_2_2

open TAOCP.S4_2_1

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

variable {b p : ℕ}

/-! ### Powers of the base -/

theorem base_pos (hb : 1 < b) : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)

theorem one_lt_base (hb : 1 < b) : (1 : K) < b := by exact_mod_cast hb

theorem two_le_base (hb : 1 < b) : (2 : K) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)

theorem zpow_base_pos (hb : 1 < b) (k : ℤ) : (0 : K) < (b : K) ^ k := zpow_pos (base_pos hb) k

theorem zpow_base_mono (hb : 1 < b) {m n : ℤ} (h : m ≤ n) : (b : K) ^ m ≤ (b : K) ^ n :=
  zpow_le_zpow_right₀ (one_lt_base hb).le h

theorem zpow_base_strictMono (hb : 1 < b) {m n : ℤ} (h : m < n) : (b : K) ^ m < (b : K) ^ n :=
  zpow_lt_zpow_right₀ (one_lt_base hb) h

theorem lt_of_zpow_base_lt (hb : 1 < b) {m n : ℤ} (h : (b : K) ^ m < (b : K) ^ n) : m < n :=
  (zpow_lt_zpow_iff_right₀ (one_lt_base hb)).1 h

theorem zpow_eq_mul_pred (hb : 1 < b) (k : ℤ) : (b : K) ^ k = b * (b : K) ^ (k - 1) := by
  rw [← zpow_one_add₀ (base_pos hb).ne']
  congr 1
  ring

theorem two_mul_zpow_pred_le (hb : 1 < b) (k : ℤ) : 2 * (b : K) ^ (k - 1) ≤ (b : K) ^ k := by
  rw [zpow_eq_mul_pred hb k]
  exact mul_le_mul_of_nonneg_right (two_le_base hb) (zpow_base_pos hb _).le

omit [FloorRing K] in
theorem abs_le_add_abs_sub (a c : K) : |a| ≤ |c| + |a - c| := by
  have := abs_add_le c (a - c)
  rwa [show c + (a - c) = a by ring] at this

omit [FloorRing K] in
theorem abs_sub_le_add_abs (a c d : K) : |a - d| ≤ |a - c| + |c - d| := by
  have := abs_add_le (a - c) (c - d)
  rwa [show a - c + (c - d) = a - d by ring] at this

theorem int_abs_lt_of_cast {M N : ℤ} (h : |(M : K)| < N) : |M| < N := by
  rw [abs_lt] at h ⊢
  constructor
  · have : ((-N : ℤ) : K) < M := by push_cast; linarith [h.1]
    exact_mod_cast this
  · exact_mod_cast h.2

/-! ### Multiples of a power of the base and floating point numbers -/

/-- `x` is a `p`-digit floating point number in base `b`: `x = m * b ^ j` with `|m| < b ^ p`.
Zero is included, and the exponent `j` is unbounded. -/
def IsFP (b p : ℕ) (x : K) : Prop := ∃ m j : ℤ, |m| < (b : ℤ) ^ p ∧ x = m * (b : K) ^ j

/-- `x` is an integer multiple of `b ^ k`. -/
def Mult (b : ℕ) (k : ℤ) (x : K) : Prop := ∃ M : ℤ, x = M * (b : K) ^ k

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem mult_zero (k : ℤ) : Mult b k (0 : K) := ⟨0, by simp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem Mult.add {k : ℤ} {x y : K} (hx : Mult b k x) (hy : Mult b k y) : Mult b k (x + y) := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨N, rfl⟩ := hy
  exact ⟨M + N, by push_cast; ring⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem Mult.sub {k : ℤ} {x y : K} (hx : Mult b k x) (hy : Mult b k y) : Mult b k (x - y) := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨N, rfl⟩ := hy
  exact ⟨M - N, by push_cast; ring⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem Mult.neg {k : ℤ} {x : K} (hx : Mult b k x) : Mult b k (-x) := by
  obtain ⟨M, rfl⟩ := hx
  exact ⟨-M, by push_cast; ring⟩

theorem mult_zpow (hb : 1 < b) {k j : ℤ} (h : k ≤ j) : Mult b k ((b : K) ^ j) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = k + n := ⟨(j - k).toNat, by omega⟩
  refine ⟨(b : ℤ) ^ n, ?_⟩
  rw [hn, zpow_add₀ (base_pos hb).ne', zpow_natCast]
  push_cast
  ring

theorem Mult.mono (hb : 1 < b) {k k' : ℤ} (h : k' ≤ k) {x : K} (hx : Mult b k x) :
    Mult b k' x := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨N, hN⟩ := mult_zpow (K := K) hb h
  exact ⟨M * N, by rw [hN]; push_cast; ring⟩

theorem Mult.abs (hb : 1 < b) {k : ℤ} {x : K} (hx : Mult b k x) : Mult b k |x| := by
  obtain ⟨M, rfl⟩ := hx
  exact ⟨|M|, by rw [abs_mul, abs_of_pos (zpow_base_pos (K := K) hb k), Int.cast_abs]⟩

/-- A multiple of `b ^ k` smaller than `b ^ k` is zero. -/
theorem Mult.eq_zero (hb : 1 < b) {k : ℤ} {x : K} (hx : Mult b k x) (h : |x| < (b : K) ^ k) :
    x = 0 := by
  obtain ⟨M, rfl⟩ := hx
  have hs := zpow_base_pos (K := K) hb k
  rw [abs_mul, abs_of_pos hs] at h
  have h1 : |(M : K)| < ((1 : ℤ) : K) := by
    push_cast
    exact lt_of_mul_lt_mul_right (h.trans_eq (one_mul _).symm) hs.le
  have h2 := int_abs_lt_of_cast h1
  have : M = 0 := by rw [abs_lt] at h2; omega
  simp [this]

/-- Two multiples of `b ^ k` closer than `b ^ k` are ordered as integers are. -/
theorem Mult.le_of_lt_add (hb : 1 < b) {k : ℤ} {a c : K} (ha : Mult b k a) (hc : Mult b k c)
    (h : c < a + (b : K) ^ k) : c ≤ a := by
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨C, rfl⟩ := hc
  have hs := zpow_base_pos (K := K) hb k
  have h1 : (C : K) * (b : K) ^ k < ((A : K) + 1) * (b : K) ^ k := by linarith
  have h2 : (C : K) < (A : K) + 1 := lt_of_mul_lt_mul_right h1 hs.le
  have h3 : C < A + 1 := by exact_mod_cast h2
  have h4 : (C : K) ≤ A := by exact_mod_cast (show C ≤ A by omega)
  exact mul_le_mul_of_nonneg_right h4 hs.le

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem isFP_zero (hb : 1 < b) : IsFP b p (0 : K) :=
  ⟨0, 0, by rw [abs_zero]; exact pow_pos (by omega) p, by simp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem isFP_one (hb : 1 < b) (hp : 1 ≤ p) : IsFP b p (1 : K) :=
  ⟨1, 0, by rw [abs_one]; exact one_lt_pow₀ (by omega) (by omega), by simp⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] in
theorem IsFP.neg {x : K} (h : IsFP b p x) : IsFP b p (-x) := by
  obtain ⟨m, j, hm, rfl⟩ := h
  exact ⟨-m, j, by rwa [abs_neg], by push_cast; ring⟩

theorem IsFP.mul_zpow (hb : 1 < b) {x : K} (h : IsFP b p x) (i : ℤ) :
    IsFP b p (x * (b : K) ^ i) := by
  obtain ⟨m, j, hm, rfl⟩ := h
  exact ⟨m, j + i, hm, by rw [zpow_add₀ (base_pos hb).ne']; ring⟩

theorem abs_int_mul_zpow_lt (hb : 1 < b) {m : ℤ} (hm : |m| < (b : ℤ) ^ p) (j : ℤ) :
    |(m : K) * (b : K) ^ j| < (b : K) ^ (j + p) := by
  have hs := zpow_base_pos (K := K) hb j
  have h1 : |(m : K)| < (b : K) ^ (p : ℤ) := by
    rw [zpow_natCast, ← Int.cast_abs]
    exact_mod_cast hm
  rw [abs_mul, abs_of_pos hs, zpow_add₀ (base_pos hb).ne', mul_comm |(m : K)|]
  exact mul_lt_mul_of_pos_left h1 hs

/-- A multiple of `b ^ k` below `b ^ (k + p)` is a `p`-digit number. -/
theorem isFP_of_mult (hb : 1 < b) {k : ℤ} {x : K} (hx : Mult b k x)
    (h : |x| < (b : K) ^ (k + p)) : IsFP b p x := by
  obtain ⟨M, rfl⟩ := hx
  refine ⟨M, k, ?_, rfl⟩
  have hs := zpow_base_pos (K := K) hb k
  rw [abs_mul, abs_of_pos hs, zpow_add₀ (base_pos hb).ne', zpow_natCast,
    mul_comm ((b : K) ^ k)] at h
  have h1 : |(M : K)| < (((b : ℤ) ^ p : ℤ) : K) := by
    push_cast
    exact lt_of_mul_lt_mul_right h hs.le
  exact int_abs_lt_of_cast h1

theorem isFP_of_mult_le (hb : 1 < b) (hp : 1 ≤ p) {k : ℤ} {x : K} (hx : Mult b k x)
    (h : |x| ≤ (b : K) ^ (k + p)) : IsFP b p x := by
  rcases h.lt_or_eq with h | h
  · exact isFP_of_mult hb hx h
  · have h1 : (1 : ℤ) < (b : ℤ) ^ p := one_lt_pow₀ (by omega) (by omega)
    rcases (abs_eq (zpow_base_pos hb _).le).1 h with h2 | h2
    · exact ⟨1, k + p, by rw [abs_one]; exact h1, by rw [h2]; simp⟩
    · exact ⟨-1, k + p, by rw [abs_neg, abs_one]; exact h1, by rw [h2]; simp⟩

/-- A `p`-digit number of size at least `b ^ (k + p - 1)` is a multiple of `b ^ k`. -/
theorem IsFP.mult (hb : 1 < b) {k : ℤ} {x : K} (hx : IsFP b p x)
    (h : (b : K) ^ (k + p - 1) ≤ |x|) : Mult b k x := by
  obtain ⟨m, j, hm, rfl⟩ := hx
  have h3 : k + p - 1 < j + p :=
    lt_of_zpow_base_lt hb (h.trans_lt (abs_int_mul_zpow_lt hb hm j))
  obtain ⟨N, hN⟩ := mult_zpow (K := K) hb (show k ≤ j by omega)
  exact ⟨m * N, by rw [hN]; push_cast; ring⟩

/-! ### Rounding gives the nearest floating point number -/

theorem roundTo_of_isFP (hb : 1 < b) {x : K} (hx : IsFP b p x) : roundTo b p x = x := by
  obtain ⟨m, j, hm, rfl⟩ := hx
  exact roundTo_of_digits hb m hm j

theorem roundTo_mult (x : K) : Mult b (expo b x - p) (roundTo b p x) := by
  by_cases hx : x = 0
  · rw [hx, roundTo_zero]
    exact mult_zero _
  · exact ⟨roundInt b (x / (b : K) ^ (expo b x - p)), by rw [roundTo, if_neg hx]⟩

/-- The rounding error is at most half a unit in the last place of `x`. -/
theorem abs_roundTo_sub_le_ulp (hb : 1 < b) (x : K) :
    |roundTo b p x - x| ≤ (b : K) ^ (expo b x - p) / 2 := by
  by_cases hx : x = 0
  · rw [hx, roundTo_zero, sub_zero, abs_zero]
    exact (div_pos (zpow_base_pos hb _) two_pos).le
  have hs := zpow_base_pos (K := K) hb (expo b x - p)
  have key : roundTo b p x - x =
      ((roundInt b (x / (b : K) ^ (expo b x - p)) : K) - x / (b : K) ^ (expo b x - p)) *
        (b : K) ^ (expo b x - p) := by
    rw [roundTo, if_neg hx, sub_mul, div_mul_cancel₀ _ hs.ne']
  rw [key, abs_mul, abs_of_pos hs]
  have := abs_roundInt_sub_le b (x / (b : K) ^ (expo b x - p))
  calc _ ≤ 1 / 2 * (b : K) ^ (expo b x - p) := mul_le_mul_of_nonneg_right this hs.le
    _ = _ := by ring

theorem abs_roundTo_le (hb : 1 < b) {x : K} (hx : x ≠ 0) :
    |roundTo b p x| ≤ (b : K) ^ expo b x := by
  have hs := zpow_base_pos (K := K) hb (expo b x - p)
  obtain ⟨-, h2⟩ := expo_spec hb hx
  have e1 : (b : K) ^ expo b x = (b : K) ^ p * (b : K) ^ (expo b x - p) := by
    rw [← zpow_natCast, ← zpow_add₀ (base_pos hb).ne']
    congr 1
    ring
  have h3 : |x / (b : K) ^ (expo b x - p)| ≤ (((b : ℤ) ^ p : ℤ) : K) := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    push_cast
    rw [← e1]
    exact h2.le
  have h4 := abs_roundInt_le b h3
  have h5 : |(roundInt b (x / (b : K) ^ (expo b x - p)) : K)| ≤ (b : K) ^ p := by
    have : ((|roundInt b (x / (b : K) ^ (expo b x - p))| : ℤ) : K) ≤
        (((b : ℤ) ^ p : ℤ) : K) := by exact_mod_cast h4
    push_cast at this
    exact this
  rw [roundTo, if_neg hx, abs_mul, abs_of_pos hs, e1]
  exact mul_le_mul_of_nonneg_right h5 hs.le

/-- The result of rounding is a `p`-digit floating point number. -/
theorem roundTo_isFP (hb : 1 < b) (hp : 1 ≤ p) (x : K) : IsFP b p (roundTo b p x) := by
  by_cases hx : x = 0
  · rw [hx, roundTo_zero]
    exact isFP_zero hb
  exact isFP_of_mult_le hb hp (roundTo_mult x)
    (by rw [sub_add_cancel]; exact abs_roundTo_le hb hx)

theorem abs_roundInt_sub_le_of_int (b : ℕ) (y : K) (N : ℤ) :
    |(roundInt b y : K) - y| ≤ |(N : K) - y| := by
  rcases lt_or_ge |(N : K) - y| (1 / 2) with h | h
  · rw [roundInt_eq_of_abs_lt b h]
  · exact (abs_roundInt_sub_le b y).trans h

theorem abs_roundTo_sub_le_of_mult (hb : 1 < b) (x : K) {y : K}
    (hy : Mult b (expo b x - p) y) : |roundTo b p x - x| ≤ |y - x| := by
  by_cases hx : x = 0
  · rw [hx, roundTo_zero, sub_zero, abs_zero]
    exact abs_nonneg _
  obtain ⟨N, rfl⟩ := hy
  have hs := zpow_base_pos (K := K) hb (expo b x - p)
  have e1 : roundTo b p x - x =
      ((roundInt b (x / (b : K) ^ (expo b x - p)) : K) - x / (b : K) ^ (expo b x - p)) *
        (b : K) ^ (expo b x - p) := by
    rw [roundTo, if_neg hx, sub_mul, div_mul_cancel₀ _ hs.ne']
  have e2 : (N : K) * (b : K) ^ (expo b x - p) - x =
      ((N : K) - x / (b : K) ^ (expo b x - p)) * (b : K) ^ (expo b x - p) := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (abs_roundInt_sub_le_of_int b _ N) hs.le

/-- `round(x)` is a nearest `p`-digit number to `x`. -/
theorem abs_roundTo_sub_le_of_isFP (hb : 1 < b) (hp : 1 ≤ p) (x : K) {y : K}
    (hy : IsFP b p y) : |roundTo b p x - x| ≤ |y - x| := by
  by_cases hx : x = 0
  · rw [hx, roundTo_zero, sub_zero, abs_zero]
    exact abs_nonneg _
  obtain ⟨h1, -⟩ := expo_spec hb hx
  by_cases hyb : (b : K) ^ (expo b x - 1) ≤ |y|
  · exact abs_roundTo_sub_le_of_mult hb x (hy.mult hb (by rw [sub_add_cancel]; exact hyb))
  push Not at hyb
  have hm : Mult b (expo b x - p) ((b : K) ^ (expo b x - 1)) := mult_zpow hb (by omega)
  have a1 := le_abs_self y
  have a2 := neg_abs_le y
  rcases le_or_gt 0 x with hx0 | hx0
  · refine (abs_roundTo_sub_le_of_mult hb x hm).trans ?_
    rw [abs_of_nonneg hx0] at h1
    have h3 : x - y ≤ |y - x| := by rw [abs_sub_comm]; exact le_abs_self _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · refine (abs_roundTo_sub_le_of_mult hb x hm.neg).trans ?_
    rw [abs_of_neg hx0] at h1
    have h3 : y - x ≤ |y - x| := le_abs_self _
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Rounding is monotone, Eq. (11). -/
theorem roundTo_mono (hb : 1 < b) (hp : 1 ≤ p) {x y : K} (h : x ≤ y) :
    roundTo b p x ≤ roundTo b p y := by
  by_contra hc
  push Not at hc
  have h1 := abs_roundTo_sub_le_of_isFP hb hp x (roundTo_isFP hb hp y)
  have h2 := abs_roundTo_sub_le_of_isFP hb hp y (roundTo_isFP hb hp x)
  have k1 : roundTo b p x + roundTo b p y ≤ 2 * x := by
    have a1 := le_abs_self (roundTo b p x - x)
    rcases le_or_gt 0 (roundTo b p y - x) with hh | hh
    · rw [abs_of_nonneg hh] at h1
      linarith
    · rw [abs_of_neg hh] at h1
      linarith
  have k2 : 2 * y ≤ roundTo b p x + roundTo b p y := by
    have a2 := neg_abs_le (roundTo b p y - y)
    rcases le_or_gt (roundTo b p x - y) 0 with hh | hh
    · rw [abs_of_nonpos hh] at h2
      linarith
    · rw [abs_of_pos hh] at h2
      linarith
  have hxy : x = y := by linarith
  subst hxy
  exact lt_irrefl _ hc

theorem roundTo_eq_zero_iff (hb : 1 < b) (hp : 1 ≤ p) {x : K} : roundTo b p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have h1 := abs_roundTo_sub_lt hb hp hx
    rw [h, zero_sub, abs_neg] at h1
    have h2 : (b : K) ^ (1 - (p : ℤ)) ≤ 1 := by
      rw [← zpow_zero (b : K)]
      exact zpow_base_mono hb (by omega)
    have h3 := abs_pos.2 hx
    have h4 := mul_le_mul_of_nonneg_right h2 h3.le
    linarith
  · rintro rfl
    exact roundTo_zero

/-! ### The laws of the rounded operations -/

/-- Eq. (5): `u ⊕ v = 0` if and only if `v = -u`. -/
theorem fadd_eq_zero_iff (hb : 1 < b) (hp : 1 ≤ p) (u v : K) : fadd b p u v = 0 ↔ v = -u := by
  rw [fadd, roundTo_eq_zero_iff hb hp]
  constructor <;> intro h <;> linarith

/-- Eq. (6): `u ⊕ 0 = u`. -/
theorem fadd_zero (hb : 1 < b) {u : K} (hu : IsFP b p u) : fadd b p u 0 = u := by
  rw [fadd, add_zero, roundTo_of_isFP hb hu]

/-- Eq. (8): if `u ≤ v` then `u ⊕ w ≤ v ⊕ w`. -/
theorem fadd_mono (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (w : K) (h : u ≤ v) :
    fadd b p u w ≤ fadd b p v w :=
  roundTo_mono hb hp (by linarith)

theorem fsub_eq_mul (hb : 1 < b) (u v : K) :
    ∃ δ : K, |δ| ≤ 1 / 2 * (b : K) ^ (1 - (p : ℤ)) ∧ fsub b p u v = (u - v) * (1 + δ) :=
  roundTo_eq_mul hb _

theorem fmul_neg_left (u v : K) : fmul b p (-u) v = -fmul b p u v := by
  rw [fmul, fmul, neg_mul, roundTo_neg]

theorem one_fmul (hb : 1 < b) {v : K} (hv : IsFP b p v) : fmul b p 1 v = v := by
  rw [fmul, one_mul, roundTo_of_isFP hb hv]

theorem fmul_eq_zero_iff (hb : 1 < b) (hp : 1 ≤ p) (u v : K) :
    fmul b p u v = 0 ↔ u = 0 ∨ v = 0 := by
  rw [fmul, roundTo_eq_zero_iff hb hp, mul_eq_zero]

theorem fdiv_neg_left (u v : K) : fdiv b p (-u) v = -fdiv b p u v := by
  rw [fdiv, fdiv, neg_div, roundTo_neg]

theorem fdiv_neg_right (u v : K) : fdiv b p u (-v) = -fdiv b p u v := by
  rw [fdiv, fdiv, div_neg, roundTo_neg]

theorem zero_fdiv (v : K) : fdiv b p 0 v = 0 := by
  rw [fdiv, zero_div, roundTo_zero]

theorem fdiv_one (hb : 1 < b) {u : K} (hu : IsFP b p u) : fdiv b p u 1 = u := by
  rw [fdiv, div_one, roundTo_of_isFP hb hu]

theorem fdiv_self (hb : 1 < b) (hp : 1 ≤ p) {u : K} (hu : u ≠ 0) : fdiv b p u u = 1 := by
  rw [fdiv, div_self hu, roundTo_of_isFP hb (isFP_one hb hp)]

theorem fmul_mono (hb : 1 < b) (hp : 1 ≤ p) {u v w : K} (hw : 0 ≤ w) (h : u ≤ v) :
    fmul b p u w ≤ fmul b p v w :=
  roundTo_mono hb hp (mul_le_mul_of_nonneg_right h hw)

theorem fdiv_mono (hb : 1 < b) (hp : 1 ≤ p) {u v w : K} (hw : 0 < w) (h : u ≤ v) :
    fdiv b p u w ≤ fdiv b p v w :=
  roundTo_mono hb hp (div_le_div_of_nonneg_right h hw.le)

theorem fdiv_anti (hb : 1 < b) (hp : 1 ≤ p) {u v w : K} (hw : 0 ≤ w) (hu : 0 < u) (h : u ≤ v) :
    fdiv b p w v ≤ fdiv b p w u :=
  roundTo_mono hb hp (div_le_div_of_nonneg_left hw hu h)

/-- If `u ⊕ v = u + v`, then `(u ⊕ v) ⊖ v = u`. -/
theorem fsub_fadd_cancel (hb : 1 < b) {u v : K} (hu : IsFP b p u) (h : fadd b p u v = u + v) :
    fsub b p (fadd b p u v) v = u := by
  rw [h, fsub, add_sub_cancel_right, roundTo_of_isFP hb hu]

/-- If `u ⊗ v = u v ≠ 0`, then `(u ⊗ v) ⊘ v = u`. -/
theorem fdiv_fmul_cancel (hb : 1 < b) {u v : K} (hu : IsFP b p u) (h : fmul b p u v = u * v)
    (h0 : u * v ≠ 0) : fdiv b p (fmul b p u v) v = u := by
  have hv : v ≠ 0 := right_ne_zero_of_mul h0
  rw [h, fdiv, mul_div_cancel_right₀ _ hv, roundTo_of_isFP hb hu]

/-! ### Exact error terms -/

/-- Lemma T: if `x` is a floating point number, `x - t` is a multiple of `b ^ k` and
`|t| ≤ b ^ k / 2` (that is, `t` is a tail of `x` modulo `b ^ k`, Eq. (44)), then `x - t` is a
floating point number, so that `x ⊖ t = x - t`. -/
theorem isFP_sub_tail (hb : 1 < b) (hp : 1 ≤ p) {k : ℤ} {x t : K} (hx : IsFP b p x)
    (ht : Mult b k (x - t)) (htb : |t| ≤ (b : K) ^ k / 2) : IsFP b p (x - t) := by
  obtain ⟨m, j, hm, hxe⟩ := hx
  have hsk := zpow_base_pos (K := K) hb k
  rcases le_or_gt k j with hkj | hkj
  · have hxm : Mult b k x := by
      obtain ⟨N, hN⟩ := mult_zpow (K := K) hb hkj
      exact ⟨m * N, by rw [hxe, hN]; push_cast; ring⟩
    have htm : Mult b k t := by
      have := hxm.sub ht
      rwa [sub_sub_cancel] at this
    have h0 : t = 0 := htm.eq_zero hb (by linarith)
    rw [h0, sub_zero]
    exact ⟨m, j, hm, hxe⟩
  · have h1 : |x| < (b : K) ^ (k + p - 1) := by
      rw [hxe]
      exact (abs_int_mul_zpow_lt hb hm j).trans_le (zpow_base_mono hb (by omega))
    have h2 : (b : K) ^ k ≤ (b : K) ^ (k + p - 1) := zpow_base_mono hb (by omega)
    have h3 := two_mul_zpow_pred_le (K := K) hb (k + p)
    have h4 := abs_sub_le_add_abs x 0 t
    rw [sub_zero, zero_sub, abs_neg] at h4
    exact isFP_of_mult hb ht (by linarith)

theorem lemmaT (hb : 1 < b) (hp : 1 ≤ p) {k : ℤ} {x t : K} (hx : IsFP b p x)
    (ht : Mult b k (x - t)) (htb : |t| ≤ (b : K) ^ k / 2) : fsub b p x t = x - t :=
  roundTo_of_isFP hb (isFP_sub_tail hb hp hx ht htb)

theorem isFP_add_sub_roundTo_aux (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) (huv : |v| ≤ |u|) : IsFP b p (u + v - roundTo b p (u + v)) := by
  by_cases hv0 : v = 0
  · rw [hv0, add_zero, roundTo_of_isFP hb hu, sub_self]
    exact isFP_zero hb
  obtain ⟨h1, h2⟩ := expo_spec hb hv0
  have hvm : Mult b (expo b v - p) v := hv.mult hb (by rw [sub_add_cancel]; exact h1)
  have hum : Mult b (expo b v - p) u := hu.mult hb (by rw [sub_add_cancel]; exact h1.trans huv)
  rcases lt_or_ge |u + v| ((b : K) ^ expo b v) with h3 | h3
  · have hs : IsFP b p (u + v) :=
      isFP_of_mult hb (hum.add hvm) (by rw [sub_add_cancel]; exact h3)
    rw [roundTo_of_isFP hb hs, sub_self]
    exact isFP_zero hb
  · have hs0 : u + v ≠ 0 := by
      intro h
      rw [h, abs_zero] at h3
      linarith [zpow_base_pos (K := K) hb (expo b v)]
    obtain ⟨-, h4⟩ := expo_spec hb hs0
    have h5 : expo b v < expo b (u + v) := lt_of_zpow_base_lt hb (h3.trans_lt h4)
    have hwm : Mult b (expo b v - p) (roundTo b p (u + v)) :=
      (roundTo_mult (u + v)).mono hb (by omega)
    apply isFP_of_mult hb ((hum.add hvm).sub hwm)
    have h6 := abs_roundTo_sub_le_of_isFP hb hp (u + v) hu
    rw [show u - (u + v) = -v by ring, abs_neg] at h6
    rw [sub_add_cancel, abs_sub_comm]
    exact h6.trans_lt h2

/-- The rounding error of a sum of two floating point numbers is a floating point number: the
basis of the 2Sum and Fast2Sum algorithms. -/
theorem isFP_add_sub_roundTo (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) : IsFP b p (u + v - roundTo b p (u + v)) := by
  rcases le_total |v| |u| with h | h
  · exact isFP_add_sub_roundTo_aux hb hp hu hv h
  · rw [add_comm u v]
    exact isFP_add_sub_roundTo_aux hb hp hv hu h

/-- The key step of Theorem A: with `w = u ⊕ v` and `u' = w ⊖ v`, the difference `w - u'` is a
floating point number. -/
theorem isFP_thmA (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    IsFP b p (roundTo b p (u + v) - roundTo b p (roundTo b p (u + v) - v)) := by
  by_cases hs0 : u + v = 0
  · rw [hs0, roundTo_zero, zero_sub, zero_sub, roundTo_neg, roundTo_of_isFP hb hv, neg_neg]
    exact hv
  by_cases hx0 : roundTo b p (u + v) - v = 0
  · rw [hx0, roundTo_zero, sub_zero]
    exact roundTo_isFP hb hp _
  obtain ⟨hx1, hx2⟩ := expo_spec hb hx0
  have hR := abs_roundTo_sub_le_ulp (p := p) hb (u + v)
  have hT := abs_roundTo_sub_le_ulp (p := p) hb (roundTo b p (u + v) - v)
  have hwm := roundTo_mult (b := b) (p := p) (u + v)
  have hum' := roundTo_mult (b := b) (p := p) (roundTo b p (u + v) - v)
  generalize roundTo b p (roundTo b p (u + v) - v) = u' at hT hum' ⊢
  generalize expo b (roundTo b p (u + v) - v) = e' at hx1 hx2 hT hum'
  generalize expo b (u + v) = E at hR hwm
  generalize roundTo b p (u + v) = w at hx1 hx2 hR hT hwm hum' ⊢
  rcases le_or_gt e' E with he | he
  · rw [show w - u' = v - (u' - (w - v)) by ring]
    exact isFP_sub_tail hb hp hv (k := e' - p)
      (by rw [show v - (u' - (w - v)) = w - u' by ring]; exact (hwm.mono hb (by omega)).sub hum')
      hT
  · have hE1 : (b : K) ^ E ≤ (b : K) ^ (e' - 1) := zpow_base_mono hb (by omega)
    have hE2 := two_mul_zpow_pred_le (K := K) hb E
    have hE3 : (b : K) ^ (E - p) ≤ (b : K) ^ (E - 1) := zpow_base_mono hb (by omega)
    have hE4 : (b : K) ^ (E - p) < (b : K) ^ (e' - p) := zpow_base_strictMono hb (by omega)
    have hE5 := zpow_base_pos (K := K) hb (E - p)
    have h1 := abs_le_add_abs_sub (w - v) u
    rw [show w - v - u = w - (u + v) by ring] at h1
    have hu1 : (b : K) ^ (E - 1) ≤ |u| := by linarith
    have hum : Mult b (E - p) u := hu.mult hb (by rw [sub_add_cancel]; exact hu1)
    have hgap : (b : K) ^ (e' - 1) ≤ |u| :=
      Mult.le_of_lt_add hb (hum.abs hb) (mult_zpow hb (by omega)) (by linarith)
    have hum2 : Mult b (e' - p) u := hu.mult hb (by rw [sub_add_cancel]; exact hgap)
    have h2 := abs_sub_le_add_abs u' (w - v) u
    rw [show w - v - u = w - (u + v) by ring] at h2
    have h3 : u' - u = 0 := (hum'.sub hum2).eq_zero hb (by linarith)
    rw [show u' = u by linarith, show w - u = v - (u + v - w) by ring]
    exact isFP_sub_tail hb hp hv (k := E - p)
      (by rw [show v - (u + v - w) = w - u by ring]; exact hwm.sub hum)
      (by rw [abs_sub_comm]; exact hR)

/-- Theorem A, in the form (42): `u ⊕ v = u' + v''`, where `u' = (u ⊕ v) ⊖ v` and
`v'' = (u ⊕ v) ⊖ u'`. -/
theorem thmA (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    fadd b p u v = fsub b p (fadd b p u v) v +
      fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v) := by
  unfold fadd fsub
  rw [roundTo_of_isFP hb (isFP_thmA hb hp hu hv)]
  ring

/-- Theorem A, Eq. (40): `((u ⊕ v) ⊖ u) + ((u ⊕ v) ⊖ ((u ⊕ v) ⊖ u)) = u ⊕ v`. -/
theorem thmA' (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    fsub b p (fadd b p u v) u + fsub b p (fadd b p u v) (fsub b p (fadd b p u v) u) =
      fadd b p u v := by
  have := thmA hb hp hv hu
  rw [fadd_comm v u] at this
  exact this.symm

/-- The first relation of (46): with `u' = (u ⊕ v) ⊖ v`, the difference `u - u'` is a floating
point number. -/
theorem isFP_sub_thmB (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) : IsFP b p (u - roundTo b p (roundTo b p (u + v) - v)) := by
  have key : IsFP b p (roundTo b p (u + v) - v) →
      IsFP b p (u - roundTo b p (roundTo b p (u + v) - v)) := by
    intro hx
    rw [roundTo_of_isFP hb hx,
      show u - (roundTo b p (u + v) - v) = u + v - roundTo b p (u + v) by ring]
    exact isFP_add_sub_roundTo hb hp hu hv
  by_cases hs0 : u + v = 0
  · apply key
    rw [hs0, roundTo_zero, zero_sub]
    exact hv.neg
  by_cases hx0 : roundTo b p (u + v) - v = 0
  · apply key
    rw [hx0]
    exact isFP_zero hb
  obtain ⟨hE1, -⟩ := expo_spec hb hs0
  obtain ⟨-, hx2⟩ := expo_spec hb hx0
  have hR := abs_roundTo_sub_le_ulp (p := p) hb (u + v)
  have hRv := abs_roundTo_sub_le_of_isFP hb hp (u + v) hu
  have hRu := abs_roundTo_sub_le_of_isFP hb hp (u + v) hv
  rw [show u - (u + v) = -v by ring, abs_neg] at hRv
  rw [show v - (u + v) = -u by ring, abs_neg] at hRu
  have hT := abs_roundTo_sub_le_of_isFP hb hp (roundTo b p (u + v) - v) hu
  rw [show u - (roundTo b p (u + v) - v) = -(roundTo b p (u + v) - (u + v)) by ring,
    abs_neg] at hT
  have hum' := roundTo_mult (b := b) (p := p) (roundTo b p (u + v) - v)
  have hwm := roundTo_mult (b := b) (p := p) (u + v)
  generalize roundTo b p (roundTo b p (u + v) - v) = u' at key hT hum' ⊢
  generalize expo b (roundTo b p (u + v) - v) = e' at hx2 hum'
  generalize expo b (u + v) = E at hE1 hR hwm
  generalize roundTo b p (u + v) = w at key hx2 hR hRv hRu hT hum' hwm ⊢
  have hB1 := zpow_base_pos (K := K) hb (E - p - 1)
  have hB2 : (b : K) ^ (E - p - 1) ≤ (b : K) ^ (E - 2) := zpow_base_mono hb (by omega)
  have hB3 := two_mul_zpow_pred_le (K := K) hb (E - p)
  have hB4 : 2 * (b : K) ^ (E - 2) ≤ (b : K) ^ (E - 1) := by
    have := two_mul_zpow_pred_le (K := K) hb (E - 1)
    rwa [show E - 1 - 1 = E - 2 by ring] at this
  have hB5 : (b : K) ^ (E - p) ≤ (b : K) ^ (E - 1) := zpow_base_mono hb (by omega)
  have hs := abs_add_le u v
  have hd1 := abs_le_add_abs_sub (w - v) u
  rw [show w - v - u = w - (u + v) by ring] at hd1
  have hd2 := abs_le_add_abs_sub u (w - v)
  rw [show u - (w - v) = -(w - (u + v)) by ring, abs_neg] at hd2
  rcases le_or_gt ((b : K) ^ (E - p - 1)) |u| with hA1 | hA1
  · rcases le_or_gt ((b : K) ^ (E - p - 1)) |w - v| with hA2 | hA2
    · -- Both `u` and `w - v` are large: `u - u'` is a multiple of `b ^ (E - 2p)`.
      have hum : Mult b (E - 2 * p) u :=
        hu.mult hb (by rw [show E - 2 * (p : ℤ) + p - 1 = E - p - 1 by ring]; exact hA1)
      have he' : E - p - 1 < e' := lt_of_zpow_base_lt hb (hA2.trans_lt hx2)
      have hum2 : Mult b (E - 2 * p) u' := hum'.mono hb (by omega)
      apply isFP_of_mult_le hb hp (hum.sub hum2)
      rw [show E - 2 * (p : ℤ) + p = E - p by ring]
      have h3 := abs_sub_le_add_abs u (w - v) u'
      rw [show u - (w - v) = -(w - (u + v)) by ring, abs_neg, abs_sub_comm (w - v) u'] at h3
      linarith
    · rcases le_or_gt ((b : K) ^ (E - p - 1)) |v| with hC | hC
      · -- `w - v` is a small multiple of `b ^ (E - 2p)`.
        have hvm : Mult b (E - 2 * p) v :=
          hv.mult hb (by rw [show E - 2 * (p : ℤ) + p - 1 = E - p - 1 by ring]; exact hC)
        apply key
        apply isFP_of_mult hb ((hwm.mono hb (by omega)).sub hvm)
        rw [show E - 2 * (p : ℤ) + p = E - p by ring]
        linarith
      · -- Impossible: `u` would lie strictly between two multiples of `b ^ (E - p - 1)`.
        exfalso
        have hu2 : (b : K) ^ (E - 2) ≤ |u| := by linarith
        have hum : Mult b (E - p - 1) u :=
          hu.mult hb (by rw [show E - (p : ℤ) - 1 + p - 1 = E - 2 by ring]; exact hu2)
        have hgap : (b : K) ^ (E - p) ≤ |u| :=
          Mult.le_of_lt_add hb (hum.abs hb) (mult_zpow hb (by omega)) (by linarith)
        linarith
  · -- `u` is small, so `v` is a multiple of `b ^ (E - p - 1)` and so is `w - v`.
    have hv2 : (b : K) ^ (E - 2) ≤ |v| := by linarith
    have hvm : Mult b (E - p - 1) v :=
      hv.mult hb (by rw [show E - (p : ℤ) - 1 + p - 1 = E - 2 by ring]; exact hv2)
    apply key
    apply isFP_of_mult hb ((hwm.mono hb (by omega)).sub hvm)
    rw [show E - (p : ℤ) - 1 + p = E - 1 by ring]
    linarith

/-- Theorem B, Eq. (45): `u + v = (u ⊕ v) + ((u ⊖ u') ⊕ (v ⊖ v''))`, where `u' = (u ⊕ v) ⊖ v`
and `v'' = (u ⊕ v) ⊖ u'`. -/
theorem thmB (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    u + v = fadd b p u v + fadd b p (fsub b p u (fsub b p (fadd b p u v) v))
      (fsub b p v (fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v))) := by
  have hA := isFP_thmA hb hp hu hv
  have hU := isFP_sub_thmB hb hp hu hv
  have hw := roundTo_isFP hb hp (u + v)
  have hV : IsFP b p (roundTo b p (roundTo b p (u + v) - v) - (roundTo b p (u + v) - v)) := by
    have h1 := isFP_add_sub_roundTo hb hp hw hv.neg
    rw [← sub_eq_add_neg] at h1
    have h2 := h1.neg
    rwa [neg_sub] at h2
  unfold fadd fsub
  rw [roundTo_of_isFP hb hA, roundTo_of_isFP hb hU,
    show v - (roundTo b p (u + v) - roundTo b p (roundTo b p (u + v) - v)) =
      roundTo b p (roundTo b p (u + v) - v) - (roundTo b p (u + v) - v) by ring,
    roundTo_of_isFP hb hV,
    show u - roundTo b p (roundTo b p (u + v) - v) +
        (roundTo b p (roundTo b p (u + v) - v) - (roundTo b p (u + v) - v)) =
      u + v - roundTo b p (u + v) by ring,
    roundTo_of_isFP hb (isFP_add_sub_roundTo hb hp hu hv)]
  ring

/-- The relations (46) in the proof of Theorem B: with `w = u ⊕ v`, `u' = w ⊖ v` and
`v'' = w ⊖ u'`, the operations `u ⊖ u'`, `v ⊖ v''` and `(u - u') ⊕ (v - v'')` are exact. -/
theorem thmB_exact (hb : 1 < b) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    fsub b p u (fsub b p (fadd b p u v) v) = u - fsub b p (fadd b p u v) v ∧
      fsub b p v (fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) =
        v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v) ∧
      fadd b p (u - fsub b p (fadd b p u v) v)
          (v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) =
        u - fsub b p (fadd b p u v) v +
          (v - fsub b p (fadd b p u v) (fsub b p (fadd b p u v) v)) := by
  have hA := isFP_thmA hb hp hu hv
  have hU := isFP_sub_thmB hb hp hu hv
  have hw := roundTo_isFP hb hp (u + v)
  have hV : IsFP b p (roundTo b p (roundTo b p (u + v) - v) - (roundTo b p (u + v) - v)) := by
    have h1 := isFP_add_sub_roundTo hb hp hw hv.neg
    rw [← sub_eq_add_neg] at h1
    have h2 := h1.neg
    rwa [neg_sub] at h2
  unfold fadd fsub
  rw [roundTo_of_isFP hb hA]
  refine ⟨roundTo_of_isFP hb hU, ?_, ?_⟩
  · rw [show v - (roundTo b p (u + v) - roundTo b p (roundTo b p (u + v) - v)) =
      roundTo b p (roundTo b p (u + v) - v) - (roundTo b p (u + v) - v) by ring]
    exact roundTo_of_isFP hb hV
  · rw [show u - roundTo b p (roundTo b p (u + v) - v) +
        (v - (roundTo b p (u + v) - roundTo b p (roundTo b p (u + v) - v))) =
      u + v - roundTo b p (u + v) by ring]
    exact roundTo_of_isFP hb (isFP_add_sub_roundTo hb hp hu hv)

/-- The key step of Theorem C: if `b ≤ 3` and `|u| ≥ |v|`, then `u - (u ⊕ v)` is a floating
point number. -/
theorem isFP_thmC (hb : 1 < b) (hb3 : b ≤ 3) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) (huv : |v| ≤ |u|) : IsFP b p (u - roundTo b p (u + v)) := by
  by_cases hs0 : u + v = 0
  · rw [hs0, roundTo_zero, sub_zero]
    exact hu
  obtain ⟨hE1, -⟩ := expo_spec hb hs0
  have hR := abs_roundTo_sub_le_ulp (p := p) hb (u + v)
  have hwm := roundTo_mult (b := b) (p := p) (u + v)
  generalize expo b (u + v) = E at hE1 hR hwm
  generalize roundTo b p (u + v) = w at hR hwm ⊢
  have hB1 := zpow_base_pos (K := K) hb (E - p - 1)
  have hB2 : (b : K) ^ (E - p - 1) ≤ (b : K) ^ (E - 2) := zpow_base_mono hb (by omega)
  have hB4 : 2 * (b : K) ^ (E - 2) ≤ (b : K) ^ (E - 1) := by
    have := two_mul_zpow_pred_le (K := K) hb (E - 1)
    rwa [show E - 1 - 1 = E - 2 by ring] at this
  have hs := abs_add_le u v
  have hu2 : (b : K) ^ (E - 2) ≤ |u| := by linarith
  have hum : Mult b (E - p - 1) u :=
    hu.mult hb (by rw [show E - (p : ℤ) - 1 + p - 1 = E - 2 by ring]; exact hu2)
  rcases le_or_gt ((b : K) ^ (E - 1)) |u| with h1 | h1
  · have hum1 : Mult b (E - p) u := hu.mult hb (by rw [sub_add_cancel]; exact h1)
    rw [show u - w = -v - (w - (u + v)) by ring]
    exact isFP_sub_tail hb hp hv.neg (k := E - p)
      (by rw [show -v - (w - (u + v)) = u - w by ring]; exact hum1.sub hwm) hR
  · have hg : |u| ≤ (b : K) ^ (E - 1) - (b : K) ^ (E - p - 1) :=
      Mult.le_of_lt_add hb ((mult_zpow hb (by omega)).sub (mult_zpow hb le_rfl)) (hum.abs hb)
        (by linarith)
    have hb3' : (b : K) ^ (E - p) ≤ 3 * (b : K) ^ (E - p - 1) := by
      rw [zpow_eq_mul_pred hb (E - p)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb3) hB1.le
    have h2 := abs_le_add_abs_sub (w - u) v
    rw [show w - u - v = w - (u + v) by ring] at h2
    have hwu : Mult b (E - p - 1) (w - u) := (hwm.mono hb (by omega)).sub hum
    have hgap : |w - u| ≤ (b : K) ^ (E - 1) :=
      Mult.le_of_lt_add hb (mult_zpow hb (by omega)) (hwu.abs hb) (by linarith)
    have h3 : IsFP b p (w - u) :=
      isFP_of_mult_le hb hp hwu (by rw [show E - (p : ℤ) - 1 + p = E - 1 by ring]; exact hgap)
    rw [show u - w = -(w - u) by ring]
    exact h3.neg

/-- Theorem C (Dekker), Eq. (47): if `b ≤ 3` and `|u| ≥ |v|`, then
`u + v = (u ⊕ v) + ((u ⊖ (u ⊕ v)) ⊕ v)`. -/
theorem thmC (hb : 1 < b) (hb3 : b ≤ 3) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) (huv : |v| ≤ |u|) :
    u + v = fadd b p u v + fadd b p (fsub b p u (fadd b p u v)) v := by
  unfold fadd fsub
  rw [roundTo_of_isFP hb (isFP_thmC hb hb3 hp hu hv huv),
    show u - roundTo b p (u + v) + v = u + v - roundTo b p (u + v) by ring,
    roundTo_of_isFP hb (isFP_add_sub_roundTo hb hp hu hv)]
  ring

/-- The difference of two floating point numbers that are within each other's size is a
floating point number. -/
theorem isFP_sub_of_close (hb : 1 < b) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v)
    (h1 : |u - v| ≤ |u|) (h2 : |u - v| ≤ |v|) : IsFP b p (u - v) := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_sub]
    exact hv.neg
  by_cases hv0 : v = 0
  · rw [hv0, sub_zero]
    exact hu
  obtain ⟨hu1, hu2⟩ := expo_spec hb hu0
  obtain ⟨hv1, hv2⟩ := expo_spec hb hv0
  have hum : Mult b (expo b u - p) u := hu.mult hb (by rw [sub_add_cancel]; exact hu1)
  have hvm : Mult b (expo b v - p) v := hv.mult hb (by rw [sub_add_cancel]; exact hv1)
  rcases le_total (expo b u) (expo b v) with h | h
  · exact isFP_of_mult hb (hum.sub (hvm.mono hb (by omega)))
      (by rw [sub_add_cancel]; exact h1.trans_lt hu2)
  · exact isFP_of_mult hb ((hum.mono hb (by omega)).sub hvm)
      (by rw [sub_add_cancel]; exact h2.trans_lt hv2)

/-- `u ⊖ v = u - v` exactly when `v / 2 ≤ u ≤ 2 v`. -/
theorem fsub_eq_sub_of_le_two_mul (hb : 1 < b) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v)
    (h1 : v ≤ 2 * u) (h2 : u ≤ 2 * v) : fsub b p u v = u - v := by
  have hv0 : 0 ≤ v := by linarith
  have hu0 : 0 ≤ u := by linarith
  have k1 : |u - v| ≤ |u| := by
    rw [abs_of_nonneg hu0, abs_le]
    constructor <;> linarith
  have k2 : |u - v| ≤ |v| := by
    rw [abs_of_nonneg hv0, abs_le]
    constructor <;> linarith
  rw [fsub, roundTo_of_isFP hb (isFP_sub_of_close hb hu hv k1 k2)]

/-! ### The relations of (21) to (24) -/

/-- The scale `b ^ (e - q)` of a pair `(e, f)` with excess `q`. -/
def scale (b : ℕ) (q : ℤ) (u : ℤ × K) : K := (b : K) ^ (u.1 - q)

/-- `u ≺ v (ε)`, Eq. (21). -/
def Prec (b : ℕ) (q : ℤ) (ε : K) (u v : ℤ × K) : Prop :=
  ε * max (scale b q u) (scale b q v) < val b q v - val b q u

/-- `u ∼ v (ε)`, Eq. (22). -/
def Sim (b : ℕ) (q : ℤ) (ε : K) (u v : ℤ × K) : Prop :=
  |val b q v - val b q u| ≤ ε * max (scale b q u) (scale b q v)

/-- `u ≻ v (ε)`, Eq. (23). -/
def Succ (b : ℕ) (q : ℤ) (ε : K) (u v : ℤ × K) : Prop :=
  ε * max (scale b q u) (scale b q v) < val b q u - val b q v

/-- `u ≈ v (ε)`, Eq. (24). -/
def Approx (b : ℕ) (q : ℤ) (ε : K) (u v : ℤ × K) : Prop :=
  |val b q v - val b q u| ≤ ε * min (scale b q u) (scale b q v)

theorem scale_pos (hb : 1 < b) (q : ℤ) (u : ℤ × K) : 0 < scale b q u := zpow_base_pos hb _

omit [FloorRing K] in
/-- At least one of `u ≺ v`, `u ∼ v`, `u ≻ v` holds. -/
theorem prec_or_sim_or_succ (q : ℤ) (ε : K) (u v : ℤ × K) :
    Prec b q ε u v ∨ Sim b q ε u v ∨ Succ b q ε u v := by
  unfold Prec Sim Succ
  rcases lt_or_ge (ε * max (scale b q u) (scale b q v)) (val b q v - val b q u) with h | h
  · exact Or.inl h
  rcases lt_or_ge (ε * max (scale b q u) (scale b q v)) (val b q u - val b q v) with h' | h'
  · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl (abs_le.2 ⟨by linarith, h⟩))

omit [IsStrictOrderedRing K] [FloorRing K] in
/-- Eq. (25). -/
theorem Prec.succ {q : ℤ} {ε : K} {u v : ℤ × K} (h : Prec b q ε u v) : Succ b q ε v u := by
  unfold Prec at h
  unfold Succ
  rwa [max_comm]

theorem Approx.nonneg (hb : 1 < b) {q : ℤ} {ε : K} {u v : ℤ × K} (h : Approx b q ε u v) :
    0 ≤ ε := by
  unfold Approx at h
  by_contra hε
  push Not at hε
  have h1 : 0 < min (scale b q u) (scale b q v) := lt_min (scale_pos hb q u) (scale_pos hb q v)
  have := mul_neg_of_neg_of_pos hε h1
  linarith [abs_nonneg (val b q v - val b q u)]

/-- Eq. (26). -/
theorem Approx.sim (hb : 1 < b) {q : ℤ} {ε : K} {u v : ℤ × K} (h : Approx b q ε u v) :
    Sim b q ε u v := by
  have hε := h.nonneg hb
  unfold Approx at h
  unfold Sim
  exact h.trans (mul_le_mul_of_nonneg_left (min_le_max) hε)

/-- Eq. (28). -/
theorem Prec.lt (hb : 1 < b) {q : ℤ} {ε : K} (hε : 0 ≤ ε) {u v : ℤ × K} (h : Prec b q ε u v) :
    val b q u < val b q v := by
  unfold Prec at h
  have : 0 ≤ ε * max (scale b q u) (scale b q v) :=
    mul_nonneg hε (le_max_of_le_left (scale_pos hb q u).le)
  linarith

/-- Eq. (33): if `u ≈ v (ε₁)` and `v ≈ w (ε₂)`, then `u ∼ w (ε₁ + ε₂)`. -/
theorem Approx.trans_sim (hb : 1 < b) {q : ℤ} {ε₁ ε₂ : K} {u v w : ℤ × K}
    (h1 : Approx b q ε₁ u v) (h2 : Approx b q ε₂ v w) : Sim b q (ε₁ + ε₂) u w := by
  have e1 := h1.nonneg hb
  have e2 := h2.nonneg hb
  unfold Approx at h1 h2
  unfold Sim
  have t := abs_sub_le_add_abs (val b q w) (val b q v) (val b q u)
  have m1 : ε₁ * min (scale b q u) (scale b q v) ≤ ε₁ * max (scale b q u) (scale b q w) :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_max_left _ _)) e1
  have m2 : ε₂ * min (scale b q v) (scale b q w) ≤ ε₂ * max (scale b q u) (scale b q w) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_max_right _ _)) e2
  linarith

/-- Eq. (34): if `|u - v| ≤ ε |u|` and `|u - v| ≤ ε |v|`, then `u ≈ v (ε)`, for normalized
fractions. -/
theorem approx_of_le (hb : 1 < b) {q : ℤ} {ε : K} (hε : 0 ≤ ε) {u v : ℤ × K}
    (hu : |u.2| < 1) (hv : |v.2| < 1)
    (h1 : |val b q u - val b q v| ≤ ε * |val b q u|)
    (h2 : |val b q u - val b q v| ≤ ε * |val b q v|) : Approx b q ε u v := by
  unfold Approx
  have hsu := scale_pos hb q u
  have hsv := scale_pos hb q v
  have a1 : |val b q u| ≤ scale b q u := by
    rw [val, abs_mul, show (b : K) ^ (u.1 - q) = scale b q u from rfl, abs_of_pos hsu]
    exact mul_le_of_le_one_left hsu.le hu.le
  have a2 : |val b q v| ≤ scale b q v := by
    rw [val, abs_mul, show (b : K) ^ (v.1 - q) = scale b q v from rfl, abs_of_pos hsv]
    exact mul_le_of_le_one_left hsv.le hv.le
  rw [abs_sub_comm]
  rcases min_choice (scale b q u) (scale b q v) with h | h
  · rw [h]
    exact h1.trans (mul_le_mul_of_nonneg_left a1 hε)
  · rw [h]
    exact h2.trans (mul_le_mul_of_nonneg_left a2 hε)

end Field

/-! ### Decimal examples -/

/-- The associative law of `⊕` fails, Eq. (1): in eight-digit decimal arithmetic,
`(11111113 ⊕ -11111111) ⊕ 7.5111111 = 9.5111111` but
`11111113 ⊕ (-11111111 ⊕ 7.5111111) = 10`. -/
theorem fadd_not_assoc_eq1 :
    fadd 10 8 (fadd 10 8 (11111113 : ℚ) (-11111111)) (75111111 / 10 ^ 7) = 95111111 / 10 ^ 7 ∧
      fadd 10 8 (11111113 : ℚ) (fadd 10 8 (-11111111) (75111111 / 10 ^ 7)) = 10 := by
  decide +kernel

/-- The distributive law fails: with `u = 20000.000`, `v = -6.0000000`, `w = 6.0000003`,
`(u ⊗ v) ⊕ (u ⊗ w) = 0.01` while `u ⊗ (v ⊕ w) = 0.006`. -/
theorem fmul_fadd_not_distrib :
    fadd 10 8 (fmul 10 8 (20000 : ℚ) (-6)) (fmul 10 8 (20000 : ℚ) (60000003 / 10 ^ 7)) =
        1 / 100 ∧
      fmul 10 8 (20000 : ℚ) (fadd 10 8 (-6) (60000003 / 10 ^ 7)) = 6 / 1000 := by
  decide +kernel

/-- Theorem C needs `b ≤ 3`: in two-digit decimal arithmetic with `u = 0.98` and `v = 0.97`,
the right side of (47) is `1.97`, not `u + v = 1.95`. -/
theorem thmC_fails_decimal :
    fadd 10 2 (98 / 100 : ℚ) (97 / 100) +
      fadd 10 2 (fsub 10 2 (98 / 100 : ℚ) (fadd 10 2 (98 / 100) (97 / 100))) (97 / 100) =
        197 / 100 := by
  decide +kernel

/-- The example after Theorem D, with `u = 1.2345679`, `v = -0.23456785` and round to even:
`u ⊕ v = 1`, `(u ⊕ v) ⊖ v = 1.2345678`, `((u ⊕ v) ⊖ v) ⊕ v = 0.99999995`, and subtracting `v`
again gives `1.2345678`. -/
theorem thmD_example :
    let u : ℚ := 12345679 / 10 ^ 7
    let v : ℚ := -23456785 / 10 ^ 8
    fadd 10 8 u v = 1 ∧ fsub 10 8 (fadd 10 8 u v) v = 12345678 / 10 ^ 7 ∧
      fadd 10 8 (fsub 10 8 (fadd 10 8 u v) v) v = 99999995 / 10 ^ 8 ∧
      fsub 10 8 (fadd 10 8 (fsub 10 8 (fadd 10 8 u v) v) v) v = 12345678 / 10 ^ 7 := by
  decide +kernel

end TAOCP.S4_2_2
