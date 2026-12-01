/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex5

/-! # Exercise 1.2.6-5: a solution -/

namespace TAOCP.S1_2_6.Ex5

/-- The solution of exercise 1.2.6-5. -/
theorem solved : statement := by
  unfold statement
  refine ⟨by decide +kernel, ?_⟩
  simp [List.range_succ, Nat.choose]

end TAOCP.S1_2_6.Ex5
