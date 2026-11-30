/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex3

/-! # Exercise 1.2.1-3: a solution -/

namespace TAOCP.S1_2_1.Ex3

/-- The solution of exercise 1.2.1-3. -/
theorem solved : statement := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [answer]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold answer
    have : (n : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end TAOCP.S1_2_1.Ex3
