/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex14

/-! # Exercise 1.2.7-14: a solution -/

namespace TAOCP.S1_2_7.Ex14

namespace a

/-- The solution of exercise 1.2.7-14 (a). -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [harmonicPow_zero_right]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ, harmonicPow_succ]
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end a

namespace b

/-- The solution of exercise 1.2.7-14 (b). -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [answer, harmonicPow_succ, harmonic_succ]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, answer, answer, harmonic_succ (n + 1),
      harmonicPow_succ 2 (n + 1)]
    have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end b

end TAOCP.S1_2_7.Ex14
