/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex15

/-! # Exercise 1.2.2-15: a solution -/

namespace TAOCP.S1_2_2.Ex15

/-- The solution of exercise 1.2.2-15. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, iff_true]
  intro b _ _ x y _ _
  exact Real.logb_div (by positivity) (by positivity)

end TAOCP.S1_2_2.Ex15
