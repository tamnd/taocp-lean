/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex67

/-! # Exercise 1.2.6-67: a solution -/

namespace TAOCP.S1_2_6.Ex67

open Finset

/-- The solution of exercise 1.2.6-67. -/
theorem solved : statement := by
  intro n k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hpos
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
  have h3 : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; simp
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := h1
    _ = (n : ℝ) ^ k / (k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        field_simp
    _ ≤ (n : ℝ) ^ k / (k : ℝ) ^ k * Real.exp 1 ^ k := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((n : ℝ) * Real.exp 1 / k) ^ k := by
        rw [div_pow, mul_pow]; ring

end TAOCP.S1_2_6.Ex67
