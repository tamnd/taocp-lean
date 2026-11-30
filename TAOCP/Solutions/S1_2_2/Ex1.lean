/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex1

/-! # Exercise 1.2.2-1: a solution -/

namespace TAOCP.S1_2_2.Ex1

/-- The solution of exercise 1.2.2-1. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false, not_exists, not_and]
  intro q hq h
  have := h (q / 2) (by positivity)
  linarith

end TAOCP.S1_2_2.Ex1
