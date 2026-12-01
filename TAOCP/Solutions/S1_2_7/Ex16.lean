/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex16

/-! # Exercise 1.2.7-16: a solution -/

namespace TAOCP.S1_2_7.Ex16

/-- The solution of exercise 1.2.7-16. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [answer]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, answer, answer, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      harmonic_succ, harmonic_succ (2 * n), harmonic_succ n]
    have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end TAOCP.S1_2_7.Ex16
