/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex5

/-! # Exercise 1.2.5-5: a solution -/

namespace TAOCP.S1_2_5.Ex5

/-- The solution of exercise 1.2.5-5, with bounds on `π` and `e`. -/
theorem solved : statement := by
  have hpl := Real.pi_gt_d6
  have hph := Real.pi_lt_d6
  have hel := Real.exp_one_gt_d9
  have heh := Real.exp_one_lt_d9
  have hs1 : (7.0898 : ℝ) ≤ Real.sqrt (2 * Real.pi * (8 : ℕ)) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    nlinarith
  have hs2 : Real.sqrt (2 * Real.pi * (8 : ℕ)) ≤ 7.08982 := by
    rw [Real.sqrt_le_left (by norm_num)]
    push_cast
    nlinarith
  have hE1 : (2.7182818283 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hel.le 8
  have hE2 : (Real.exp 1) ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) heh.le 8
  have hEpos : (0 : ℝ) < (Real.exp 1) ^ 8 := by positivity
  have key : Ex5.stirlingRefined 8 =
      Real.sqrt (2 * Real.pi * (8 : ℕ)) * 16777216 / (Real.exp 1) ^ 8 * (97 / 96) := by
    unfold stirlingRefined
    rw [div_pow]
    push_cast
    norm_num
    ring
  unfold statement answer
  rw [key, abs_lt]
  constructor
  · have : (7.0898 : ℝ) * 16777216 / (2.7182818286) ^ 8 ≤
        Real.sqrt (2 * Real.pi * (8 : ℕ)) * 16777216 / (Real.exp 1) ^ 8 := by
      gcongr
    push_cast
    nlinarith [this]
  · have : Real.sqrt (2 * Real.pi * (8 : ℕ)) * 16777216 / (Real.exp 1) ^ 8 ≤
        (7.08982 : ℝ) * 16777216 / (2.7182818283) ^ 8 := by
      gcongr
    push_cast
    nlinarith [this]

end TAOCP.S1_2_5.Ex5
