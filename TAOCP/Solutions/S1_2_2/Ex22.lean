/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex22

/-! # Exercise 1.2.2-22: a solution -/

namespace TAOCP.S1_2_2.Ex22

/-- The solution of exercise 1.2.2-22. -/
theorem solved : statement := by
  intro x hx hx1
  have hL : Real.log x ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · linarith
    · exact hx1 h
    · linarith
  have a1 := Real.log_two_gt_d9
  have a2 := Real.log_two_lt_d9
  have h54 : Real.log (5 / 4) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    linarith
  have h54' : 1 / 5 ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    norm_num at this
    linarith
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have l2pos : 0 < Real.log 2 := by linarith
  have l10pos : 0 < Real.log 10 := by rw [h10]; linarith
  have r1 : Real.log 2 / Real.log 10 < 0.3042 := by
    rw [div_lt_iff₀ l10pos, h10]; linarith
  have r2 : 0.2975 < Real.log 2 / Real.log 10 := by
    rw [lt_div_iff₀ l10pos, h10]; linarith
  set t := Real.log 2 + Real.log 2 / Real.log 10 - 1 with ht
  have ht1 : |t| < 1 / 100 := by
    rw [abs_lt]; constructor <;> linarith
  have e : Real.log x + Real.logb 10 x - lg x = lg x * t := by
    simp only [ht, lg, Real.logb]
    field_simp
  have hlg : 0 < |lg x| := by
    simp only [lg, Real.logb]
    exact abs_pos.mpr (div_ne_zero hL l2pos.ne')
  rw [e, abs_mul]
  nlinarith

end TAOCP.S1_2_2.Ex22
