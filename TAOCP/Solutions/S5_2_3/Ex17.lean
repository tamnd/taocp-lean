/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_3.Ex17

namespace TAOCP.S5_2_3.Ex17

/-- The input `2 3 4 1` gives `4 3 2 1` by heap creation and `4 2 3 1` by insertion. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false]
  intro h
  have := h [2, 3, 4, 1]
  revert this
  decide +kernel

end TAOCP.S5_2_3.Ex17
