/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex10

/-! # Exercise 1.2.5-10: a solution -/

namespace TAOCP.S1_2_5.Ex10

/-- The solution of exercise 1.2.5-10. -/
theorem solved : statement := fun x hx =>
  Real.Gamma_add_one (by simpa using hx 0)

end TAOCP.S1_2_5.Ex10
