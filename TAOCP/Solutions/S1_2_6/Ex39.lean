/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex39

/-! # Exercise 1.2.6-39: a solution -/

namespace TAOCP.S1_2_6.Ex39

open Finset

theorem risingPow_one (n : ℕ) : risingPow (1 : ℝ) n = n.factorial := by
  induction n with
  | zero => simp [risingPow_zero]
  | succ n ih => rw [risingPow_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem fallingPow_one (n : ℕ) : fallingPow (1 : ℝ) n = if n ≤ 1 then 1 else 0 := by
  have h := fallingPow_natCast (R := ℝ) 1 n
  rw [Nat.cast_one] at h
  rw [h]
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [if_neg (by omega), Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
    simp

/-- The solution of exercise 1.2.6-39. -/
theorem solved : statement := by
  intro n
  have h1 : ∑ k ∈ range (n + 1), (stirling1 n k : ℝ) = n.factorial := by
    have h := risingPow_eq_sum_stirling1 (1 : ℝ) n
    rw [risingPow_one] at h
    simpa using h.symm
  have h3 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (stirling1 n k : ℝ)
      = if n ≤ 1 then 1 else 0 := by
    have h := eq44 (1 : ℝ) n
    rw [fallingPow_one] at h
    simp only [one_pow, mul_one] at h
    exact h.symm
  have h2 : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (stirling1 n k : ℝ)
      = (-1) ^ n * if n ≤ 1 then 1 else 0 := by
    rw [← h3, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [Nat.add_sub_cancel_left, pow_add]
    have : ((-1 : ℝ) ^ j * (-1) ^ j) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (-((-1 : ℝ) ^ k * (stirling1 (k + j) k : ℝ))) * this
  simp only [answer, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h1
  · by_cases hn : n ≤ 1
    · rw [if_pos hn] at h2 ⊢
      rw [mul_one] at h2
      exact_mod_cast h2
    · rw [if_neg hn] at h2 ⊢
      rw [mul_zero] at h2
      exact_mod_cast h2
  · by_cases hn : n ≤ 1
    · rw [if_pos hn] at h3 ⊢
      exact_mod_cast h3
    · rw [if_neg hn] at h3 ⊢
      exact_mod_cast h3

end TAOCP.S1_2_6.Ex39
