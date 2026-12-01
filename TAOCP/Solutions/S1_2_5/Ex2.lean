/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex2

/-! # Exercise 1.2.5-2: a solution -/

namespace TAOCP.S1_2_5.Ex2

/-- The solution of exercise 1.2.5-2. -/
theorem solved : statement := by
  intro m
  rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right,
    Nat.factorial_succ]
  ring

end TAOCP.S1_2_5.Ex2
