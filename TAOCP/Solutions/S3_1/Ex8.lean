/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1
import TAOCP.Problems.S3_1.Ex8

/-! # Exercise 3.1-8: a solution -/

namespace TAOCP.S3_1.Ex8

open Function

/-- The solution of exercise 3.1-8. -/
theorem solved : statement := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := msq2_cycles
  exact ⟨msq2_basins.1, fun x hx => msq2_periodic hx, c1, c2, c3, c4, c5, c6,
    fun x hx => msq2_longest hx⟩

end TAOCP.S3_1.Ex8
