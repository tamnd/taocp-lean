/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex14

/-! # Exercise 1.2.6-14: a solution -/

namespace TAOCP.S1_2_6.Ex14

/-- The solution of exercise 1.2.6-14. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [answer]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [answer]
    push_cast
    ring

end TAOCP.S1_2_6.Ex14
