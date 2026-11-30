/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_3.Ex39
import TAOCP.Problems.S1_2_3.Ex42

/-! # Exercise 1.2.3-42: a solution -/

namespace TAOCP.S1_2_3.Ex42

/-- The solution of exercise 1.2.3-42. -/
theorem solved : statement := by
  intro K _ n x y hx hxy
  have h : (TAOCP.S1_2_3.Ex39.comb K n x y)⁻¹ = _ := TAOCP.S1_2_3.Ex39.solved K n x y hx hxy
  have hc : comb K n x y = TAOCP.S1_2_3.Ex39.comb K n x y := rfl
  rw [hc, h]
  have hD : x * (x + n * y) ≠ 0 := mul_ne_zero hx hxy
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold answer
  field_simp
  ring

end TAOCP.S1_2_3.Ex42
