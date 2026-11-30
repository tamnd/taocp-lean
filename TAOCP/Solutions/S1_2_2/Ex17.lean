/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex17

/-! # Exercise 1.2.2-17: a solution -/

namespace TAOCP.S1_2_2.Ex17

/-- The solution of exercise 1.2.2-17. -/
theorem solved : statement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (32 : ℝ) = 2 ^ 5 := by norm_num
    rw [this]
    simpa [answer] using lg_two_pow 5
  · have := Real.logb_self_eq_one (b := Real.pi) (by linarith [Real.pi_gt_three])
    simpa [answer] using this
  · simp [answer]
  · intro b _ _
    simp [answer]
  · simp only [defined, Bool.false_eq_true, iff_false]
    rintro ⟨b, hb, _, y, hy⟩
    have := Real.rpow_pos_of_pos hb y
    linarith

end TAOCP.S1_2_2.Ex17
