/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex18

/-! # Exercise 1.2.4-18: a solution -/

namespace TAOCP.S1_2_4.Ex18

/-- The solution of exercise 1.2.4-18. -/
theorem solved : statement := by
  intro r s a b hg h1 h2
  exact (Int.modEq_and_modEq_iff_modEq_mul hg).1 ⟨h1, h2⟩

end TAOCP.S1_2_4.Ex18
