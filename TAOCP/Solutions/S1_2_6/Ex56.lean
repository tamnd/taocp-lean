/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex56

/-! # Exercise 1.2.6-56: a solution -/

namespace TAOCP.S1_2_6.Ex56

/-- The solution of exercise 1.2.6-56. -/
theorem solved : statement := by
  intro n hn
  interval_cases n <;> decide

end TAOCP.S1_2_6.Ex56
