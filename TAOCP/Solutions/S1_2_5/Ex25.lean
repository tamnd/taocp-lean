/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex25

/-! # Exercise 1.2.5-25: a solution -/

namespace TAOCP.S1_2_5.Ex25

namespace a

/-- The solution of exercise 1.2.5-25 (a). -/
theorem solved : statement := by
  intro x m n
  induction n with
  | zero => simp [fallingPow]
  | succ n ih =>
    rw [← add_assoc, fallingPow_succ, ih, fallingPow_succ]
    push_cast
    ring

end a

namespace b

/-- The solution of exercise 1.2.5-25 (b). -/
theorem solved : statement := by
  intro x m n
  induction n with
  | zero => simp [risingPow]
  | succ n ih =>
    rw [← add_assoc, risingPow_succ, ih, risingPow_succ]
    push_cast
    ring

end b

namespace c

/-- The solution of exercise 1.2.5-25 (c): `x = 1`, `m = n = 1`. -/
theorem solved : statement := by
  intro h
  have h1 : fallingPow (1 : ℝ) 1 = 1 := by
    have := fallingPow_succ (1 : ℝ) 0
    simpa [fallingPow_zero] using this
  have := h 1 1 1
  rw [fallingPow_succ 1 1, h1] at this
  norm_num at this

end c

end TAOCP.S1_2_5.Ex25
