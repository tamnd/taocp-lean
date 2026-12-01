/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex23

/-! # Exercise 1.2.7-23: a solution -/

namespace TAOCP.S1_2_7.Ex23

/-- The solution of exercise 1.2.7-23. -/
theorem solved : statement := by
  intro n
  simp only [answer]
  rw [Real.deriv_Gamma_nat]
  have h : Real.Gamma ((n : ℝ) + 1) = n.factorial := Real.Gamma_nat_eq_factorial n
  rw [h]
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp
  ring

end TAOCP.S1_2_7.Ex23
