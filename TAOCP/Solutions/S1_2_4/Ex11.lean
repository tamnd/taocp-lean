/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex11

/-! # Exercise 1.2.4-11: a solution -/

namespace TAOCP.S1_2_4.Ex11

/-- The solution of exercise 1.2.4-11. -/
theorem solved : statement := by
  intro x y
  simp [answer, kmod_zero]

end TAOCP.S1_2_4.Ex11
