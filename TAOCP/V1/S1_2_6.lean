/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import TAOCP.Notation.Binomial

/-!
# Section 1.2.6: Binomial coefficients

The general binomial coefficient of the book is `TAOCP.binom r k`, with `r` in a field of characteristic zero and `k` an integer. For natural `k` it is `Ring.choose r k` of Mathlib, and for natural `r` it is `Nat.choose r k`. This file states the numbered equations of the section about `binom`. Where an identity needs natural numbers in the book, the statement uses natural numbers and the casts into the field.
-/

namespace TAOCP.S1_2_6

open Finset

variable {R : Type*} [Field R] [CharZero R]

theorem binom_nat (r : R) (k : ℕ) : binom r k = Ring.choose r k := binom_eq_ringChoose r k

/-- Eq. (3) of Section 1.2.6: for natural `k`, the coefficient is the product of `(r + 1 - j) / j` for `j` from `1` to `k`. -/
theorem eq3 (r : R) (k : ℕ) :
    binom r k = ∏ j ∈ Icc 1 k, (r + 1 - j) / j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ← ih]
    simp only [binom_natCast_right, descPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have : (k.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have : ((k : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
    ring

omit [CharZero R] in
/-- Eq. (3) of Section 1.2.6, second line: the coefficient is zero for negative `k`. -/
theorem eq3_neg (r : R) {k : ℤ} (hk : k < 0) : binom r k = 0 := binom_of_neg r hk

/-- Eq. (4) of Section 1.2.6: the coefficients with lower index `0`, `1` and `2`. -/
theorem eq4 (r : R) :
    binom r 0 = 1 ∧ binom r 1 = r ∧ binom r 2 = r * (r - 1) / 2 := by
  refine ⟨binom_zero_right r, ?_, ?_⟩
  · have := eq3 r 1
    simpa using this
  · have h := eq3 r 2
    have e : (∏ j ∈ Icc (1 : ℕ) 2, (r + 1 - (j : R)) / (j : R)) = r * (r - 1) / 2 := by
      rw [show Icc 1 2 = {1, 2} by decide, prod_pair (by norm_num)]
      push_cast
      field_simp
      ring
    rw [e] at h
    exact_mod_cast h

/-- Eq. (5) of Section 1.2.6: the factorial form, for natural `k ≤ n`. The subtraction `n - k` does not truncate. -/
theorem eq5 (n k : ℕ) (h : k ≤ n) :
    binom (n : R) k = (n.factorial : R) / ((k.factorial : R) * ((n - k).factorial : R)) := by
  rw [binom_natCast]
  have := Nat.choose_mul_factorial_mul_factorial h
  have h1 : (k.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((n - k).factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [eq_div_iff (mul_ne_zero h1 h2)]
  have : ((n.choose k * k.factorial * (n - k).factorial : ℕ) : R) = (n.factorial : R) := by
    exact_mod_cast this
  rw [← this]; push_cast; ring

/-- Eq. (6) of Section 1.2.6: symmetry, for natural `n` and integer `k`. -/
theorem eq6 (n : ℕ) (k : ℤ) : binom (n : R) k = binom (n : R) ((n : ℤ) - k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    by_cases ha : a ≤ n
    · have : (n : ℤ) - a = ((n - a : ℕ) : ℤ) := by omega
      rw [this, binom_natCast, binom_natCast, Nat.choose_symm ha]
    · push Not at ha
      rw [binom_of_neg (n : R) (show (n : ℤ) - a < 0 by omega), binom_natCast,
        Nat.choose_eq_zero_of_lt ha]
      simp
  · push Not at hk
    rw [binom_of_neg _ hk]
    obtain ⟨m, hm, hnm⟩ : ∃ m : ℕ, (n : ℤ) - k = (m : ℤ) ∧ n < m := ⟨(n - k).toNat, by omega, by omega⟩
    rw [hm, binom_natCast, Nat.choose_eq_zero_of_lt hnm]
    simp

/-- The rule `(j + 1) C(r, j + 1) = r C(r - 1, j)`, the form of Eq. (7) for a positive lower index. -/
theorem succ_mul_binom_succ (r : R) (j : ℕ) :
    ((j : R) + 1) * binom r ((j : ℤ) + 1) = r * binom (r - 1) j := by
  have h := Ring.choose_smul_choose r (n := j + 1) (k := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  have e : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, binom_nat, binom_nat]
  exact h

/-- Section 1.2.6, after Eq. (7): `k C(r, k) = r C(r - 1, k - 1)` for every integer `k`. -/
theorem mul_binom (r : R) (k : ℤ) : (k : R) * binom r k = r * binom (r - 1) (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [binom_of_neg _ hk, binom_of_neg _ (by omega)]; simp
  · subst hk; simp [binom_of_neg (r - 1) (show (-1 : ℤ) < 0 by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    have := succ_mul_binom_succ r i
    have e : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
    rw [e]
    push_cast
    exact this

/-- Eq. (7) of Section 1.2.6: `C(r, k) = (r / k) C(r - 1, k - 1)` for a nonzero integer `k`. -/
theorem eq7 (r : R) {k : ℤ} (hk : k ≠ 0) :
    binom r k = r / k * binom (r - 1) (k - 1) := by
  have h : (k : R) ≠ 0 := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, eq_div_iff h, ← mul_binom, mul_comm]

/-- Eq. (9) of Section 1.2.6, the addition formula: `C(r, k) = C(r - 1, k) + C(r - 1, k - 1)`. -/
theorem eq9 (r : R) (k : ℤ) : binom r k = binom (r - 1) k + binom (r - 1) (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [binom_of_neg _ hk, binom_of_neg _ hk, binom_of_neg _ (by omega)]; simp
  · subst hk; simp [binom_of_neg (r - 1) (show (-1 : ℤ) < 0 by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
    have e : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
    rw [e, binom_nat, binom_nat, binom_nat]
    have := Ring.choose_succ_succ (r - 1) i
    rw [sub_add_cancel] at this
    rw [this, add_comm]

/-- Eq. (8) of Section 1.2.6: `C(r, k) = r / (r - k) C(r - 1, k)` when `k ≠ r`. -/
theorem eq8 (r : R) (k : ℤ) (hk : (k : R) ≠ r) :
    binom r k = r / (r - k) * binom (r - 1) k := by
  have h : r - k ≠ 0 := sub_ne_zero.2 hk.symm
  rw [div_mul_eq_mul_div, eq_div_iff h]
  have h1 := mul_binom r k
  have h2 := eq9 r k
  linear_combination (-1 : R) * h1 + r * h2

/-- Eq. (10) of Section 1.2.6: the sum of `C(r + k, k)` for `k` from `0` to `n` is `C(r + n + 1, n)`. -/
theorem eq10 (r : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), binom (r + k) k = binom (r + n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [binom_nat]
    have := Ring.choose_succ_succ (r + n + 1) n
    push_cast
    rw [show r + (n + 1) + 1 = r + n + 1 + 1 by ring, this, add_comm]
    ring_nf

/-- Eq. (11) of Section 1.2.6: the sum of `C(k, m)` for `k` from `0` to `n` is `C(n + 1, m + 1)`. -/
theorem eq11 (m n : ℕ) :
    ∑ k ∈ range (n + 1), binom (k : R) m = binom ((n : R) + 1) (m + 1) := by
  have key : ∀ n : ℕ, ∑ k ∈ range (n + 1), k.choose m = (n + 1).choose (m + 1) := by
    intro n
    induction n with
    | zero =>
      rcases m with _ | m
      · simp
      · simp [Nat.choose_eq_zero_of_lt (show 1 < m + 1 + 1 by omega)]
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (n + 1) m]; ring
  have h1 : ((n : R) + 1) = ((n + 1 : ℕ) : R) := by push_cast; ring
  have h2 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, binom_natCast, ← key n]
  simp only [binom_natCast, Nat.cast_sum]

/-- Eq. (12) of Section 1.2.6: the sum of the first `n` squares. -/
theorem eq12 (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : R) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Eq. (13) of Section 1.2.6, the binomial theorem for a natural exponent. -/
theorem eq13 (x y : R) (r : ℕ) :
    (x + y) ^ r = ∑ k ∈ range (r + 1), binom (r : R) k * x ^ k * y ^ (r - k) := by
  rw [add_pow]
  refine sum_congr rfl (fun k _ => ?_)
  rw [binom_natCast]
  ring

omit [CharZero R] in
/-- Eq. (14) of Section 1.2.6: the convention `0^0 = 1`. -/
theorem eq14 : (0 : R) ^ 0 = 1 := pow_zero 0

/-- Eq. (15) of Section 1.2.6, the binomial theorem with `y = 1`, for a natural exponent. -/
theorem eq15 (x : R) (r : ℕ) :
    ∑ k ∈ range (r + 1), binom (r : R) k * x ^ k = (1 + x) ^ r := by
  rw [add_comm (1 : R) x, eq13 x 1 r]
  refine sum_congr rfl (fun k _ => ?_)
  simp

/-- Eq. (17) of Section 1.2.6, negating the upper index: `C(r, k) = (-1)^k C(k - r - 1, k)`. -/
theorem eq17 (r : R) (k : ℤ) :
    binom r k = (-1 : R) ^ k * binom ((k : R) - r - 1) k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binom_of_neg _ hk, binom_of_neg _ hk]; simp
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h := Ring.choose_neg (-r) j
    rw [neg_neg] at h
    have hs : ∀ x : R, ((j : ℤ).negOnePow : ℤˣ) • x = (-1 : R) ^ j * x := by
      intro x
      rw [Int.negOnePow_def, Units.smul_def, zsmul_eq_mul]
      simp
    rw [binom_nat, binom_nat, zpow_natCast, h, hs]
    simp only [Int.cast_natCast]
    congr 2
    ring

/-- Eq. (18) of Section 1.2.6: the alternating sum `∑_{k ≤ n} C(r, k) (-1)^k = (-1)^n C(r - 1, n)`. -/
theorem eq18 (r : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), binom r k * (-1) ^ k = (-1) ^ n * binom (r - 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h := eq9 r ((n + 1 : ℕ) : ℤ)
    have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [e] at h
    rw [h, pow_succ]
    ring

/-- Eq. (19) of Section 1.2.6: moving a natural upper index down, `C(n, m) = (-1)^(n-m) C(-(m+1), n-m)`. -/
theorem eq19 (n : ℕ) (m : ℤ) :
    binom (n : R) m = (-1 : R) ^ ((n : ℤ) - m) * binom (-((m : R) + 1)) ((n : ℤ) - m) := by
  rw [eq6 n m, eq17 (n : R) ((n : ℤ) - m)]
  push_cast
  congr 2
  ring

/-- Eq. (20) of Section 1.2.6: `C(r, m) C(m, k) = C(r, k) C(r - k, m - k)`. -/
theorem eq20 (r : R) (m k : ℤ) :
    binom r m * binom (m : R) k = binom r k * binom (r - k) (m - k) := by
  by_cases hk : k < 0
  · rw [binom_of_neg _ hk, binom_of_neg r hk]; simp
  by_cases hm : m < 0
  · rw [binom_of_neg _ hm, binom_of_neg _ (by omega : m - k < 0) ]
    simp
  push Not at hk hm
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  by_cases hab : b ≤ a
  · have e : (a : ℤ) - b = ((a - b : ℕ) : ℤ) := by omega
    simp only [Int.cast_natCast]
    rw [e, binom_natCast]
    simp only [binom_nat]
    have := Ring.choose_smul_choose r hab
    simp only [nsmul_eq_mul] at this
    linear_combination this
  · push Not at hab
    simp only [Int.cast_natCast]
    rw [binom_of_neg (r - b) (show (a : ℤ) - b < 0 by omega), binom_natCast,
      Nat.choose_eq_zero_of_lt hab]
    simp

/-- Eq. (21) of Section 1.2.6, Vandermonde's convolution, for a natural `n`. -/
theorem eq21 (r s : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), binom r k * binom s ((n : ℤ) - k) = binom (r + s) n := by
  rw [binom_nat, Ring.add_choose_eq n (Commute.all r s),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' := mem_range.1 hk
  have e : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by omega
  rw [e, binom_nat, binom_nat]

end TAOCP.S1_2_6
