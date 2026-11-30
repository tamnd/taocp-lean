/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex30

/-! # Exercise 1.2.2-30: a solution -/

namespace TAOCP.S1_2_2.Ex30

/-- The solution of exercise 1.2.2-30. -/
theorem solved : statement := by
  intro x hx hne
  have hl : 0 < Real.log x := Real.log_pos hx
  have hl1 : Real.log x ≠ 1 := by
    intro h
    apply hne
    rw [← Real.exp_log (by linarith : 0 < x), h]
  have hll : Real.log (Real.log x) ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hl1 h; linarith]
  simp only [answer]
  have e : Real.log (Real.log x) * (Real.log x / Real.log (Real.log x)) = Real.log x := by
    field_simp
  rw [Real.rpow_def_of_pos hl, e, Real.exp_log (by linarith)]

end TAOCP.S1_2_2.Ex30
