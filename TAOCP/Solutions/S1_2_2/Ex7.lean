/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex7

/-! # Exercise 1.2.2-7: a solution -/

namespace TAOCP.S1_2_2.Ex7

theorem posPow_eq (b : ℝ) (k : ℕ) : posPow b k = b ^ k := by
  induction k with
  | zero => simp [posPow]
  | succ k ih => simp [posPow, ih, pow_succ]

theorem negPow_eq (b : ℝ) (k : ℕ) : negPow b k = (b ^ k)⁻¹ := by
  induction k with
  | zero => simp [negPow]
  | succ k ih => simp [negPow, ih, pow_succ, div_eq_mul_inv, mul_comm]

theorem ipow_eq (b : ℝ) (n : ℤ) : ipow b n = b ^ n := by
  cases n with
  | ofNat k => simp [ipow, posPow_eq]
  | negSucc k => simp [ipow, negPow_eq, zpow_negSucc]

/-- The solution of exercise 1.2.2-7. -/
theorem solved : statement := by
  intro b hb x y
  simp only [ipow_eq]
  exact ⟨zpow_add₀ hb.ne' x y, (zpow_mul b x y).symm⟩

end TAOCP.S1_2_2.Ex7
