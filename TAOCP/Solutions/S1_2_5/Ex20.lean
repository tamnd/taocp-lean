/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex20

/-! # Exercise 1.2.5-20: a solution -/

namespace TAOCP.S1_2_5.Ex20

/-- The solution of exercise 1.2.5-20, by the sequence of Mathlib. -/
theorem solved : statement := by
  intro x hx
  rw [← Real.Gamma_eq_integral hx]
  exact Real.GammaSeq_tendsto_Gamma x

end TAOCP.S1_2_5.Ex20
