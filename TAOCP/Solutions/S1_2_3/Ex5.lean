/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex5

/-! # Exercise 1.2.3-5: a solution -/

namespace TAOCP.S1_2_3.Ex5

/-- The solution of exercise 1.2.3-5. -/
theorem solved : statement := by
  intro R S a b _ _
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

end TAOCP.S1_2_3.Ex5
