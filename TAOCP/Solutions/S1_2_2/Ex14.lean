/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex14

/-! # Exercise 1.2.2-14: a solution -/

namespace TAOCP.S1_2_2.Ex14

/-- The solution of exercise 1.2.2-14. -/
theorem solved : statement := by
  intro b _ _ c hc y
  exact Real.logb_rpow_eq_mul_logb_of_pos hc

end TAOCP.S1_2_2.Ex14
