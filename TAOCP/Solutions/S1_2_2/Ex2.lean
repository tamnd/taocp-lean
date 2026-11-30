/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex2

/-! # Exercise 1.2.2-2: a solution -/

namespace TAOCP.S1_2_2.Ex2

/-- The solution of exercise 1.2.2-2. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false, IsDecimalExpansion, not_and, not_not]
  intro _
  exact ⟨2, fun i hi => by
    unfold digits
    rw [if_neg (by omega), if_neg (by omega)]⟩

end TAOCP.S1_2_2.Ex2
