/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex19

/-! # Exercise 1.2.2-19: a solution -/

namespace TAOCP.S1_2_2.Ex19

/-- The solution of exercise 1.2.2-19. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, iff_true]
  intro n h
  have : (10 : ℤ) ^ 14 ≤ 2 ^ 47 := by norm_num
  omega

end TAOCP.S1_2_2.Ex19
