/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex4

/-! # Exercise 1.2.2-4: a solution -/

namespace TAOCP.S1_2_2.Ex4

/-- The solution of exercise 1.2.2-4. -/
theorem solved : statement := by
  unfold statement
  have h : (0.125 : ℝ) = (2 : ℝ) ^ (((-3 : ℤ) : ℝ)) := by
    rw [Real.rpow_intCast]; norm_num
  rw [h, ← Real.rpow_mul (by norm_num)]
  rw [show ((-3 : ℤ) : ℝ) * (-2 / 3) = ((2 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast]
  norm_num [answer]

end TAOCP.S1_2_2.Ex4
