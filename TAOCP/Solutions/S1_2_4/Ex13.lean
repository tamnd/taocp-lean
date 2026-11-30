/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex13

/-! # Exercise 1.2.4-13: a solution -/

namespace TAOCP.S1_2_4.Ex13

/-- The solution of exercise 1.2.4-13. -/
theorem solved : statement := by
  ext n
  simp only [answer, Set.mem_setOf_eq, Int.gcd_zero_right, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end TAOCP.S1_2_4.Ex13
