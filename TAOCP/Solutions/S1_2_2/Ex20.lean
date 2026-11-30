/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex20

/-! # Exercise 1.2.2-20: a solution -/

namespace TAOCP.S1_2_2.Ex20

/-- The solution of exercise 1.2.2-20. -/
theorem solved : statement := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold statement
  simp only [answer, Real.logb]
  field_simp

end TAOCP.S1_2_2.Ex20
