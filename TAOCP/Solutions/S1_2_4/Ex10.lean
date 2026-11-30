/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex10

/-! # Exercise 1.2.4-10: a solution -/

namespace TAOCP.S1_2_4.Ex10

/-- The solution of exercise 1.2.4-10. -/
theorem solved : statement := by
  unfold statement answer kmod
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Int.floor_eq_iff]

end TAOCP.S1_2_4.Ex10
