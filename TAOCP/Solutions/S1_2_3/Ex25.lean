/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex25

/-! # Exercise 1.2.3-25: a solution -/

namespace TAOCP.S1_2_3.Ex25

/-- The solution of exercise 1.2.3-25. -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false, not_forall]
  refine ⟨2, fun j => (j : ℚ) + 1, fun j => by positivity, ?_⟩
  norm_num [Finset.sum_Icc_succ_top]

end TAOCP.S1_2_3.Ex25
