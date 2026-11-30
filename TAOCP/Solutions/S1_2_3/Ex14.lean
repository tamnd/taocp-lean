/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_3.Ex13
import TAOCP.Problems.S1_2_3.Ex14

/-! # Exercise 1.2.3-14: a solution -/

namespace TAOCP.S1_2_3.Ex14

/-- The solution of exercise 1.2.3-14. -/
theorem solved : statement := by
  intro m n r s hmn hrs
  have h1 := TAOCP.S1_2_3.Ex13.solved m n hmn
  have h2 := TAOCP.S1_2_3.Ex13.solved r s hrs
  simp only [TAOCP.S1_2_3.Ex13.answer] at h1 h2
  simp only [answer]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h1, h2]
  ring

end TAOCP.S1_2_3.Ex14
