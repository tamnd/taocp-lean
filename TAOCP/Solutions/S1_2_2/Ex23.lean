/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex23

/-! # Exercise 1.2.2-23: a solution -/

namespace TAOCP.S1_2_2.Ex23

/-- The solution of exercise 1.2.2-23. -/
theorem solved : statement := by
  have key : ∀ x : ℝ, 0 < x → area x = Real.log x := by
    intro x hx
    unfold area
    rw [integral_one_div_of_pos one_pos hx]
    simp
  intro x y hx hy
  rw [key _ (mul_pos hx hy), key x hx, key y hy, Real.log_mul hx.ne' hy.ne']

end TAOCP.S1_2_2.Ex23
