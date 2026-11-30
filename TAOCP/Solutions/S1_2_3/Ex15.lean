/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex15

/-! # Exercise 1.2.3-15: a solution -/

namespace TAOCP.S1_2_3.Ex15

/-- The solution of exercise 1.2.3-15. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [answer]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [answer]
    push_cast
    ring

end TAOCP.S1_2_3.Ex15
