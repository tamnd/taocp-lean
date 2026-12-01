/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10
import TAOCP.Problems.S1_2_10.Ex1

/-! # Exercise 1.2.10-1: a solution -/

namespace TAOCP.S1_2_10.Ex1

/-- The solution of exercise 1.2.10-1. -/
theorem solved : statement := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [answer, eq5]
  | succ n hn ih =>
    rw [eq4_zero n hn, ih]
    have : (n : ℚ) ≠ 0 := by positivity
    simp only [answer]
    push_cast
    field_simp

end TAOCP.S1_2_10.Ex1
