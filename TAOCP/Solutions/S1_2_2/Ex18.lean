/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex18

/-! # Exercise 1.2.2-18: a solution -/

namespace TAOCP.S1_2_2.Ex18

/-- The solution of exercise 1.2.2-18. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false, not_forall]
  refine ⟨8, by norm_num, ?_⟩
  have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
  have e1 : Real.logb 8 8 = 1 := Real.logb_self_eq_one (by norm_num)
  have e2 : lg 8 = 3 := by
    rw [h8]; simpa using lg_two_pow 3
  rw [e1, e2]; norm_num

end TAOCP.S1_2_2.Ex18
