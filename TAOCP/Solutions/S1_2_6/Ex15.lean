/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex15

/-! # Exercise 1.2.6-15: a solution -/

namespace TAOCP.S1_2_6.Ex15

/-- The solution of exercise 1.2.6-15. -/
theorem solved : statement := by
  intro x y r
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact eq13 x y r

end TAOCP.S1_2_6.Ex15
