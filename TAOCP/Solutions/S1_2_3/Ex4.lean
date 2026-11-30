/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex4

/-! # Exercise 1.2.3-4: a solution -/

namespace TAOCP.S1_2_3.Ex4

/-- The solution of exercise 1.2.3-4. -/
theorem solved : statement := by
  intro a
  constructor <;> simp [Finset.sum_Icc_succ_top] <;> ring

end TAOCP.S1_2_3.Ex4
