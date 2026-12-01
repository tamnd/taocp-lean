/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex50

/-! # Exercise 1.2.6-50: a solution -/

namespace TAOCP.S1_2_6.Ex50

open Finset

theorem term_eq (m : ℕ) (x z : ℝ) (hx : x ≠ 0) (k : ℕ) (hk : k ≤ m + 1) :
    ((m + 1).choose k : ℝ) * x * (x - k * z) ^ ((k : ℤ) - 1) * (-x + k * z) ^ (m + 1 - k) =
      x * ((-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) * (x - k * z) ^ m) := by
  rcases k with _ | j
  · simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, zero_sub, one_mul, mul_one]
    rw [zpow_neg, zpow_one, neg_pow]
    field_simp
    ring
  · obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
    have e1 : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
    have e2 : j + d + 1 - (j + 1) = d := by omega
    have e3 : (-x + ((j + 1 : ℕ) : ℝ) * z) = (-1) * (x - ((j + 1 : ℕ) : ℝ) * z) := by ring
    rw [e1, zpow_natCast, e2, e3, mul_pow, pow_add]
    ring

theorem sum_zero (m : ℕ) (x z : ℝ) :
    ∑ k ∈ range (m + 1 + 1), (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) * (x - k * z) ^ m = 0 := by
  have hd : (Polynomial.C x - Polynomial.C z * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    compute_degree!
  have hP : ((Polynomial.C x - Polynomial.C z * Polynomial.X) ^ m : Polynomial ℝ).natDegree < m + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_pow_le_of_le m hd) (by omega)
  have h0 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP
  have h1 := congrFun h0 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simp only [Pi.zero_apply] at h1
  refine Eq.trans ?_ h1
  refine sum_congr rfl fun k _ => ?_
  simp [zsmul_eq_mul]
  exact Or.inl (by ring)

/-- The solution of exercise 1.2.6-50. -/
theorem solved : statement := by
  intro n x z hx
  rcases n with _ | m
  · simp [hx]
  · rw [sum_congr rfl (fun k hk => term_eq m x z hx k (by have := mem_range.1 hk; omega)),
      ← mul_sum, sum_zero]
    simp

end TAOCP.S1_2_6.Ex50
