/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex16

/-! # Exercise 1.2.3-16: a solution -/

namespace TAOCP.S1_2_3.Ex16

/-- The solution of exercise 1.2.3-16. -/
theorem solved : statement := by
  intro x n hx
  have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [eq_div_iff (pow_ne_zero 2 h)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

end TAOCP.S1_2_3.Ex16
