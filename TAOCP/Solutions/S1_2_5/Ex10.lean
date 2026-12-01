/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex10

/-! # Exercise 1.2.5-10: a solution -/

namespace TAOCP.S1_2_5.Ex10

/-- The solution of exercise 1.2.5-10. -/
theorem solved : statement := by
  unfold statement answer
  constructor
  · intro h
    exfalso
    have := h 0
    simp at this
  · intro h
    exact absurd h (by simp)

end TAOCP.S1_2_5.Ex10
