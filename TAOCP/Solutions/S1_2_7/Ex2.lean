/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex2

/-! # Exercise 1.2.7-2: a solution -/

namespace TAOCP.S1_2_7.Ex2

/-- The solution of exercise 1.2.7-2, from the bound `H_n ≤ 1 + ln n` of Mathlib. -/
theorem solved : statement := by
  intro m
  have h := harmonic_le_one_add_log (2 ^ m)
  have hl : Real.log ((2 ^ m : ℕ) : ℝ) ≤ m := by
    push_cast
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 : ((harmonic (2 ^ m) : ℚ) : ℝ) ≤ 1 + m := by linarith
  exact_mod_cast h2

end TAOCP.S1_2_7.Ex2
