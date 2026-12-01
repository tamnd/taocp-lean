/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex9

/-! # Exercise 1.2.7-9: a solution

Let `T(n)` be the sum over `0 ≤ k ≤ n`. Pascal's rule and `H_(k+1) = H_k + 1/(k+1)` give `T(n+1) = -∑ (-1)^j C(n, j) / (j + 1)`, and this sum is `1 / (n + 1)` by the binomial theorem at `x = -1`.
-/

namespace TAOCP.S1_2_7.Ex9

/-- The alternating sum of a row of Pascal's triangle without its first term. -/
theorem alt_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ) = 1 := by
  have h := add_pow (-1 : ℚ) 1 (n + 1)
  rw [neg_add_cancel, zero_pow (by omega), Finset.sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_succ] at h
  have h2 : ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ) =
      -∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * -1 * ((n + 1).choose (j + 1) : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  linarith

/-- `∑ (-1)^j C(n, j) / (j + 1) = 1 / (n + 1)`. -/
theorem alt_sum_div (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((j : ℚ) + 1) = 1 / ((n : ℚ) + 1) := by
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have h : ∀ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((j : ℚ) + 1) =
      (-1 : ℚ) ^ j * ((n + 1).choose (j + 1) : ℚ) / ((n : ℚ) + 1) := by
    intro j _
    have h2 : ((n + 1 : ℕ) : ℚ) * n.choose j = (n + 1).choose (j + 1) * ((j + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n j
    push_cast at h2
    have hj : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hj hn]
    linear_combination (-1 : ℚ) ^ j * h2
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, alt_sum]

/-- The sum over `0 ≤ k ≤ n`. -/
def T (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : ℚ) * harmonic k

/-- The recurrence `T(n + 1) = -∑ (-1)^j C(n, j) / (j + 1)`. -/
theorem T_succ (n : ℕ) :
    T (n + 1) = -∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((j : ℚ) + 1) := by
  have A : T (n + 1) = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℚ) * harmonic (j + 1) := by
    rw [T, Finset.sum_range_succ']
    simp
  have B : T n = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * harmonic (j + 1) := by
    rw [T, Finset.sum_range_succ']
    rw [Finset.sum_range_succ (fun j => (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * harmonic (j + 1))]
    simp [Nat.choose_succ_self]
  have e : ∀ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℚ) * harmonic (j + 1) =
        (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) * harmonic (j + 1)
          - (-1 : ℚ) ^ j * (n.choose j : ℚ) * harmonic j
          - (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((j : ℚ) + 1) := by
    intro j _
    rw [Nat.choose_succ_succ', Nat.cast_add, harmonic_succ]
    push_cast
    ring
  rw [A, Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← B, T]
  ring

/-- The solution of exercise 1.2.7-9. -/
theorem solved : statement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := T_succ m
  rw [alt_sum_div] at h
  have h2 : T (m + 1) = ∑ k ∈ Finset.Icc 1 (m + 1), (-1) ^ k * ((m + 1).choose k : ℚ) * harmonic k := by
    have hI : Finset.Ico (0 + 1) (m + 1 + 1) = Finset.Icc 1 (m + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [T, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hI]
    simp
  rw [← h2, h, answer]
  push_cast
  ring

end TAOCP.S1_2_7.Ex9
