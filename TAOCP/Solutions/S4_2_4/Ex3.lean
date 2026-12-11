/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex3

namespace TAOCP.S4_2_4.Ex3

open MeasureTheory Real Set

theorem solved : statement := by
  intro μ _ h
  have hset : {x | 23 ≤ 100 * frac 10 x ∧ 100 * frac 10 x < 24} =
      {x | 23 / 10 ≤ 10 * frac 10 x ∧ 10 * frac 10 x < 24 / 10} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, h.prob_Ico (r := 23 / 10) (s := 24 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), logb_div (x := 24) (y := 10) (by norm_num) (by norm_num),
    logb_div (x := 23) (y := 10) (by norm_num) (by norm_num)]
  ring

end TAOCP.S4_2_4.Ex3
