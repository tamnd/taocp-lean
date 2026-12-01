/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Basic

/-!
# More helpers for the solutions of Section 1.2.6

Vanishing of `binom` outside `0 ≤ k ≤ n` for a natural upper index, a sum over `Fin N` as a sum over `range`, and the signed sum of products of two binomial coefficients.
-/

namespace TAOCP.S1_2_6

open Finset

/-- For a natural upper index `n` and an integer `k > n`, the coefficient is zero. -/
theorem binom_natCast_of_gt {R : Type*} [Field R] [CharZero R] (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) :
    binom (n : R) k = 0 := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  rw [binom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- A sum over all integers of `binom n k * f k` for natural `n` is a sum over `range (n + 1)`. -/
theorem finsum_binom_natCast {R : Type*} [Field R] [CharZero R] (n : ℕ) (f : ℤ → R) :
    ∑ᶠ k : ℤ, binom (n : R) k * f k = ∑ k ∈ range (n + 1), (n.choose k : R) * f k := by
  rw [finsum_int_eq_sum_range _ n]
  · refine sum_congr rfl (fun k _ => ?_)
    rw [binom_natCast]
  · intro k hk; rw [binom_of_neg _ hk]; simp
  · intro k hk; rw [binom_natCast_of_gt n hk]; simp

/-- A sum over `Fin N` of a function of the index that vanishes above `i < N` is a sum over `range (i + 1)`. -/
theorem sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (N i : ℕ) (hi : i < N) (f : ℕ → M)
    (h : ∀ k, i < k → f k = 0) :
    ∑ k : Fin N, f k = ∑ k ∈ range (i + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range f N]
  exact (sum_subset (fun k hk => mem_range.2 (by have := mem_range.1 hk; omega))
    (fun k _ hk => h k (by have := mem_range.not.1 hk; omega))).symm

/-- The signed sum `∑_k (-1)^(k+j) C(i, k) C(k, j)` is `[i = j]`, the inverse relation of Pascal's triangle. -/
theorem sum_signed_choose_choose (i j : ℕ) :
    ∑ k ∈ range (i + 1), (-1 : ℤ) ^ (k + j) * (i.choose k : ℤ) * (k.choose j : ℤ) =
      if i = j then 1 else 0 := by
  by_cases hij : i < j
  · rw [if_neg (by omega)]
    refine sum_eq_zero (fun k hk => ?_)
    rw [Nat.choose_eq_zero_of_lt (n := k) (k := j) (by have := mem_range.1 hk; omega)]
    simp
  · push Not at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    have e1 : ∑ k ∈ range (j + d + 1), (-1 : ℤ) ^ (k + j) * (((j + d).choose k : ℕ) : ℤ) * ((k.choose j : ℕ) : ℤ)
        = ∑ t ∈ range (d + 1), (-1 : ℤ) ^ (t + j + j) * (((j + d).choose (j + t) : ℕ) : ℤ) * (((j + t).choose j : ℕ) : ℤ) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le j) (by omega : j ≤ j + d + 1)]
      rw [sum_eq_zero (s := Ico 0 j), zero_add, sum_Ico_eq_sum_range]
      · rw [show j + d + 1 - j = d + 1 by omega]
        refine sum_congr rfl (fun t _ => ?_)
        rw [add_comm j t]
      · intro k hk
        rw [Nat.choose_eq_zero_of_lt (n := k) (k := j) (by have := mem_Ico.1 hk; omega)]
        simp
    rw [e1]
    have e2 : ∀ t ∈ range (d + 1), (-1 : ℤ) ^ (t + j + j) * (((j + d).choose (j + t) : ℕ) : ℤ) * (((j + t).choose j : ℕ) : ℤ)
        = ((j + d).choose j : ℤ) * ((-1 : ℤ) ^ t * (d.choose t : ℤ)) := by
      intro t ht
      have ht' := mem_range.1 ht
      have hc := Nat.choose_mul (n := j + d) (k := j + t) (s := j) (by omega)
      rw [show j + d - j = d by omega, show j + t - j = t by omega] at hc
      have hc' : (((j + d).choose (j + t) : ℕ) : ℤ) * (((j + t).choose j : ℕ) : ℤ)
          = ((j + d).choose j : ℤ) * (d.choose t : ℤ) := by exact_mod_cast hc
      have : (-1 : ℤ) ^ (t + j + j) = (-1) ^ t := by
        rw [add_assoc, ← two_mul, pow_add, pow_mul]; simp
      rw [this, mul_assoc, hc']
      ring
    rw [sum_congr rfl e2, ← mul_sum]
    have := Int.alternating_sum_range_choose (n := d)
    rw [this]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg hd, if_neg (by omega)]; simp

theorem stirling1_eq_zero_of_lt {k j : ℕ} (h : k < j) : stirling1 k j = 0 := by
  simp [stirling1, Nat.stirlingFirst_eq_zero_of_lt h]

theorem stirling2_eq_zero_of_lt {k j : ℕ} (h : k < j) : stirling2 k j = 0 := by
  simp [stirling2, Nat.stirlingSecond_eq_zero_of_lt h]

/-- If a polynomial of degree at most `n`, given by its coefficients, vanishes at every real number, all its coefficients are zero. -/
theorem coeff_eq_zero_of_eval_zero (a : ℕ → ℝ) (n : ℕ)
    (h : ∀ x : ℝ, ∑ k ∈ range (n + 1), a k * x ^ k = 0) : ∀ k ≤ n, a k = 0 := by
  have hp : (∑ k ∈ range (n + 1), Polynomial.C (a k) * Polynomial.X ^ k : Polynomial ℝ) = 0 := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finsetSum] using h x
  intro k hk
  have := congrArg (fun p : Polynomial ℝ => p.coeff k) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mem_range,
    Nat.lt_succ_of_le hk] using this

/-- The factorial powers `x^(k falling)` are linearly independent: if a combination of degree at most `n` vanishes at every real number, all its coefficients are zero. -/
theorem falling_coeff_eq_zero (e : ℕ → ℝ) (n : ℕ)
    (h : ∀ x : ℝ, ∑ k ∈ range (n + 1), e k * fallingPow x k = 0) : ∀ k ≤ n, e k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h0 := h (k : ℝ)
    rw [sum_eq_single k] at h0
    · rw [fallingPow_natCast, Nat.descFactorial_self] at h0
      have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      exact (mul_eq_zero.1 h0).resolve_right this
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hjk | hjk
      · rw [ih j hjk (by omega)]; simp
      · rw [fallingPow_natCast, Nat.descFactorial_eq_zero_iff_lt.2 hjk]; simp
    · intro hk'; exact absurd (mem_range.2 (by omega)) hk'

end TAOCP.S1_2_6
