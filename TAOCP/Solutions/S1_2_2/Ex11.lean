/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex11

/-! # Exercise 1.2.2-11: a solution -/

namespace TAOCP.S1_2_2.Ex11

/-- The solution of exercise 1.2.2-11. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false, not_exists]
  intro d h
  set L := Real.logb 10 2 with hL
  have e : (10 : ℝ) ^ L = 2 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  set ε : ℝ := (1 / 10 : ℝ) ^ d / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεlt : ε < (1 / 10 : ℝ) ^ d := by
    have : 0 < (1 / 10 : ℝ) ^ d := by positivity
    rw [hε]; linarith
  have := h (L + ε) (L - ε) (by rw [add_sub_cancel_left, abs_of_pos hεpos]; exact hεlt)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hεpos]; exact hεlt)
  have h1 : (10 : ℝ) ^ (L - ε) < 2 := by
    rw [← e]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2 : 2 < (10 : ℝ) ^ (L + ε) := by
    rw [← e]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have a1 : ⌊1000 * (10 : ℝ) ^ (L - ε)⌋ < 2000 := by
    rw [Int.floor_lt]; push_cast; linarith
  have a2 : 2000 ≤ ⌊1000 * (10 : ℝ) ^ (L + ε)⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  omega

end TAOCP.S1_2_2.Ex11
