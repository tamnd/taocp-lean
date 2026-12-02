/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_1.Ex1

/-! # Exercise 4.5.1-1: a solution -/

namespace TAOCP.S4_5_1.Ex1

/-- The solution of exercise 4.5.1-1. -/
theorem solved : statement := by
  intro u u' v v' hu hv
  have hu' : (0 : ℚ) < u' := by exact_mod_cast hu
  have hv' : (0 : ℚ) < v' := by exact_mod_cast hv
  rw [div_lt_div_iff₀ hu' hv']
  exact_mod_cast Iff.rfl

end TAOCP.S4_5_1.Ex1
