/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3
import TAOCP.Problems.S3_2_1_3.Ex3

/-! # Exercise 3.2.1.3-3: a solution -/

namespace TAOCP.S3_2_1_3.Ex3

/-- The solution of exercise 3.2.1.3-3, by `decide` on the two powers. -/
theorem solved : statement := by
  constructor
  · apply potency_eq_iff
    · decide
    · decide
  · apply potency_eq_iff
    · decide
    · decide

end TAOCP.S3_2_1_3.Ex3
