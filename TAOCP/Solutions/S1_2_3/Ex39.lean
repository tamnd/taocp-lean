/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex39

/-! # Exercise 1.2.3-39: a solution -/

namespace TAOCP.S1_2_3.Ex39

/-- The solution of exercise 1.2.3-39. -/
theorem solved : statement := by
  intro K _ n x y hx hxy
  refine Matrix.inv_eq_right_inv
    (B := Matrix.of fun i j => (-y + if i = j then x + n * y else 0) / (x * (x + n * y))) ?_
  ext i k
  simp only [Matrix.mul_apply, comb, Matrix.one_apply, Matrix.of_apply]
  have hD : x * (x + n * y) ≠ 0 := mul_ne_zero hx hxy
  have num : ∑ j : Fin n, (y + if i = j then x else 0) * (-y + if j = k then x + n * y else 0) =
      n * (-(y * y)) + y * (x + n * y) - x * y + if i = k then x * (x + n * y) else 0 := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    split_ifs <;> ring
  have e : ∀ j : Fin n, (y + if i = j then x else 0) *
      ((-y + if j = k then x + n * y else 0) / (x * (x + n * y))) =
      ((y + if i = j then x else 0) * (-y + if j = k then x + n * y else 0)) / (x * (x + n * y)) :=
    fun j => by ring
  simp only [e]
  rw [← Finset.sum_div, num]
  split_ifs with h
  · field_simp
    ring
  · field_simp
    ring

end TAOCP.S1_2_3.Ex39
