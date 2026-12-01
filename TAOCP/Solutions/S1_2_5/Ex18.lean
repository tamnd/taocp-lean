/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex18

/-! # Exercise 1.2.5-18: a solution -/

namespace TAOCP.S1_2_5.Ex18

/-- The solution of exercise 1.2.5-18. The value `Γ(3/2)` follows from `Γ(1/2) = √π`, so the
hypothesis on Wallis's product is not needed. -/
theorem solved : statement := by
  intro _
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

end TAOCP.S1_2_5.Ex18
