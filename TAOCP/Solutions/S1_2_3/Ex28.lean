/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex28

/-! # Exercise 1.2.3-28: a solution -/

namespace TAOCP.S1_2_3.Ex28

/-- The solution of exercise 1.2.3-28. -/
theorem solved : statement := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [answer]
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    simp only [answer]
    have : (n : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end TAOCP.S1_2_3.Ex28
