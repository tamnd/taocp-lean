/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex27

/-! # Exercise 1.2.3-27: a solution -/

namespace TAOCP.S1_2_3.Ex27

/-- The solution of exercise 1.2.3-27. -/
theorem solved : statement := by
  intro n a h
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ j ∈ Finset.Icc 1 n, 0 < a j ∧ a j < 1 := fun j hj =>
      h j (by simp at hj ⊢; omega)
    have ha := h (n + 1) (by simp)
    have ih := ih h'
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have hp : 0 ≤ ∏ j ∈ Finset.Icc 1 n, (1 - a j) :=
      Finset.prod_nonneg fun j hj => by have := (h' j hj).2; linarith
    have hS : 0 ≤ ∑ j ∈ Finset.Icc 1 n, a j :=
      Finset.sum_nonneg fun j hj => (h' j hj).1.le
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.2 ha.2.le), mul_nonneg hS ha.1.le]

end TAOCP.S1_2_3.Ex27
