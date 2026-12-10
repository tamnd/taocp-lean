/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex6

namespace TAOCP.S4_2_2.Ex6

open TAOCP.S4_2_1

/-- With `u = 0.99999999`: `1 ⊘ u = 1`, so `1 ⊘ (1 ⊘ u) = 1 ≠ u`. -/
theorem fdiv_example : fdiv 10 8 1 (fdiv 10 8 1 (99999999 / 10 ^ 8 : ℚ)) = 1 := by
  decide +kernel

theorem solved : statement := by
  refine ⟨fun b p hb _ u hu => ?_, fun h => ?_⟩
  · simp only [fsub, zero_sub, roundTo_neg, neg_neg, roundTo_of_isFP hb hu]
  · have := h (99999999 / 10 ^ 8) ⟨99999999, -8, by norm_num, by norm_num⟩ (by norm_num)
    rw [fdiv_example] at this
    norm_num at this

end TAOCP.S4_2_2.Ex6
