/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex11

/-! # Exercise 1.2.1-11: a solution -/

namespace TAOCP.S1_2_1.Ex11

/-- The solution of exercise 1.2.1-11. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => norm_num [answer]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold answer
    push_cast
    have h1 : (4 * ((n : ℚ) + 1) ^ 2 + 1) ≠ 0 := by positivity
    have h2 : (4 * ((n : ℚ) + 1 + 1) ^ 2 + 1) ≠ 0 := by positivity
    have h3 : ((2 * ((n + 1 : ℕ) : ℚ) + 1) ^ 4 + 4) ≠ 0 := by positivity
    push_cast at h3 ⊢
    rw [pow_succ (-1 : ℚ) n]
    field_simp
    ring

end TAOCP.S1_2_1.Ex11
