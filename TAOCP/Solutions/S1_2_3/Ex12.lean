/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex12

/-! # Exercise 1.2.3-12: a solution -/

namespace TAOCP.S1_2_3.Ex12

/-- The solution of exercise 1.2.3-12. -/
theorem solved : statement := by
  intro n
  rw [geom_sum_eq (by norm_num), one_div_pow]
  simp only [answer]
  have h : (1 / 7 : ℚ) - 1 = -6 / 7 := by norm_num
  rw [h]
  ring

end TAOCP.S1_2_3.Ex12
