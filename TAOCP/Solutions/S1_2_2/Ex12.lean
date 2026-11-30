/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex12

/-! # Exercise 1.2.2-12: a solution -/

namespace TAOCP.S1_2_2.Ex12

/-- The solution of exercise 1.2.2-12. -/
theorem solved : statement := by
  intro h1 h2
  have h10 : (1 : ℝ) < 10 := by norm_num
  have lo : (0.30102999 : ℝ) < Real.logb 10 2 := by
    rw [Real.lt_logb_iff_rpow_lt h10 (by norm_num)]; exact h1
  have hi : Real.logb 10 2 < (0.30103 : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow h10 (by norm_num)]; exact h2
  rw [Int.floor_eq_iff]
  constructor
  · push_cast; norm_num at lo ⊢; linarith
  · push_cast; norm_num at hi ⊢; linarith

end TAOCP.S1_2_2.Ex12
