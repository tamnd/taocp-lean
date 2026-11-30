/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex15

/-! # Exercise 1.2.4-15: a solution -/

namespace TAOCP.S1_2_4.Ex15

/-- The solution of exercise 1.2.4-15. -/
theorem solved : statement := by
  intro x y z
  by_cases hz : z = 0
  · simp [hz, kmod]
  · simp only [kmod, mul_div_mul_left _ _ hz]
    ring

end TAOCP.S1_2_4.Ex15
