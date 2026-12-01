/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex13

/-! # Exercise 1.2.7-13: a solution

The binomial sum equals `∑ ((y + 1)^m - 1) / m` over `1 ≤ m ≤ n`, with `y = x - 1`. The proof is by induction on `n`, with `C(n+1, k) / k = C(n, k) / k + C(n+1, k) / (n+1)` and the binomial theorem.
-/

namespace TAOCP.S1_2_7.Ex13

/-- A sum over `1 ≤ k ≤ n` as a sum over `k < n`. -/
theorem sum_Icc_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The binomial theorem without its first term. -/
theorem sum_choose_pow (y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℝ)) * y ^ (k + 1) = (y + 1) ^ n - 1 := by
  rw [add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Pascal's rule divided by `k + 1`. -/
theorem choose_div (n j : ℕ) :
    ((n + 1).choose (j + 1) : ℝ) / (j + 1) =
      (n.choose (j + 1) : ℝ) / (j + 1) + ((n + 1).choose (j + 1) : ℝ) / (n + 1) := by
  have h1 : ((n + 1).choose (j + 1) : ℝ) = n.choose j + n.choose (j + 1) := by
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  have h2 : ((n + 1 : ℕ) : ℝ) * n.choose j = (n + 1).choose (j + 1) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  push_cast at h2
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  rw [h1] at h2 ⊢
  linear_combination h2

/-- The binomial sum of the exercise, with `y = x - 1`. -/
theorem key (y : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range n, ((y + 1) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : ℝ) * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
          (n.choose (k + 1) : ℝ) * y ^ (k + 1) / ((k + 1 : ℕ) : ℝ) +
            ((n + 1).choose (k + 1) : ℝ) * y ^ (k + 1) / ((n : ℝ) + 1) := by
      intro k _
      have h := choose_div n k
      push_cast
      calc ((n + 1).choose (k + 1) : ℝ) * y ^ (k + 1) / ((k : ℝ) + 1)
          = (((n + 1).choose (k + 1) : ℝ) / ((k : ℝ) + 1)) * y ^ (k + 1) := by ring
        _ = ((n.choose (k + 1) : ℝ) / ((k : ℝ) + 1) +
              ((n + 1).choose (k + 1) : ℝ) / ((n : ℝ) + 1)) * y ^ (k + 1) := by rw [h]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_div, add_zero, ih, ← Finset.sum_div,
      sum_choose_pow, Finset.sum_range_succ]
    push_cast
    ring

/-- The solution of exercise 1.2.7-13. -/
theorem solved : statement := by
  intro x n
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [sum_Icc_one, sum_Icc_one, sum_Icc_one, key (x - 1) n, sub_add_cancel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end TAOCP.S1_2_7.Ex13
