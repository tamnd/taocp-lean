/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex32

/-! # Exercise 1.2.6-32: a solution -/

namespace TAOCP.S1_2_6.Ex32

/-- The solution of exercise 1.2.6-32. -/
theorem solved : statement := fun x n => (risingPow_eq_sum_stirling1 x n).symm

end TAOCP.S1_2_6.Ex32
