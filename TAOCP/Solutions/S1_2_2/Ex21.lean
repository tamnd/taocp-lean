/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex21

/-! # Exercise 1.2.2-21: a solution -/

namespace TAOCP.S1_2_2.Ex21

/-- The solution of exercise 1.2.2-21. -/
theorem solved : statement := by
  intro b hb x hx
  simp only [answer, Real.logb]
  rw [Real.log_div (Real.log_pos hx).ne' (Real.log_pos hb).ne']

end TAOCP.S1_2_2.Ex21
