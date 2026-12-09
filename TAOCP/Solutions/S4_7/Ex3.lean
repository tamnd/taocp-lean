/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex3

/-! # Exercise 4.7-3: a solution -/

namespace TAOCP.S4_7.Ex3

open PowerSeries

/-- The solution of exercise 4.7-3: the cases `m = 0` and `m = 1` of `powL_natPow`. -/
theorem solved : statement := by
  intro K _ _ V hV n
  exact ⟨by simpa using powL_natPow 0 n hV, by simpa using powL_natPow 1 n hV⟩

end TAOCP.S4_7.Ex3
