/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex9

/-! # Exercise 1.2.5-9: a solution -/

namespace TAOCP.S1_2_5.Ex9

namespace a

/-- The solution of exercise 1.2.5-9 (a). -/
theorem solved : statement := by
  exact Real.Gamma_one_half_eq

end a

namespace b

/-- The solution of exercise 1.2.5-9 (b). -/
theorem solved : statement := by
  have h : Real.Gamma (-1 / 2 + 1) = (-1 / 2) * Real.Gamma (-1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have h2 : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
  rw [h2, Real.Gamma_one_half_eq] at h
  simp only [statement, answer]
  linarith

end b

end TAOCP.S1_2_5.Ex9
