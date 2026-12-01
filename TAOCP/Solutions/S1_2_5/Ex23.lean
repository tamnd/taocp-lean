/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex23

/-! # Exercise 1.2.5-23: a solution -/

namespace TAOCP.S1_2_5.Ex23

/-- The solution of exercise 1.2.5-23. -/
theorem solved : statement := by
  intro z hz
  rw [mul_comm, Complex.Gamma_mul_Gamma_one_sub]

end TAOCP.S1_2_5.Ex23
