/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex11

/-! # Exercise 1.2.7-11: a solution -/

namespace TAOCP.S1_2_7.Ex11

/-- The solution of exercise 1.2.7-11. -/
theorem solved : statement := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [answer]
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih, answer, answer, harmonic_succ]
    have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    simp only [add_sub_cancel_right]
    field_simp
    ring

end TAOCP.S1_2_7.Ex11
