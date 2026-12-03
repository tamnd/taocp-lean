/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex9

/-! # Exercise 4.1-9: a solution -/

namespace TAOCP.S4_1.Ex9

/-- The solution of exercise 4.1-9, by evaluation. -/
theorem solved : statement := by
  unfold statement octal hex
  decide

end TAOCP.S4_1.Ex9
