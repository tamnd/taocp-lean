/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex9

/-! # Exercise 1.2.1-9: a solution -/

namespace TAOCP.S1_2_1.Ex9

/-- The solution of exercise 1.2.1-9. -/
theorem solved : statement := by
  intro a h0 h1 n
  have := one_add_mul_le_pow (a := -a) (by linarith) n
  simpa [sub_eq_add_neg, neg_mul, mul_comm] using this

end TAOCP.S1_2_1.Ex9
