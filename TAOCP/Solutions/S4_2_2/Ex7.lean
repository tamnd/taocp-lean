/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex7

namespace TAOCP.S4_2_2.Ex7

open TAOCP.S4_2_1

/-- With four bits, `u = 9/8` and `v = 5/4`: `u ⊕ v = 5/2`, `(u ⊕ v)⊗² = 6`, `u⊗² = 5/4` and
`v⊗² = 3/2`, so the right side is `11/2`. -/
theorem example4 :
    fmul 2 4 (fadd 2 4 (9 / 8 : ℚ) (5 / 4)) (fadd 2 4 (9 / 8) (5 / 4)) = 6 ∧
      fmul 2 4 (9 / 8 : ℚ) (9 / 8) = 5 / 4 ∧ fmul 2 4 (5 / 4 : ℚ) (5 / 4) = 3 / 2 := by
  decide +kernel

theorem solved : statement := by
  refine ⟨4, by norm_num, 9 / 8, 5 / 4, ⟨9, -3, by norm_num, by norm_num⟩,
    ⟨5, -2, by norm_num, by norm_num⟩, ?_⟩
  rw [example4.1, example4.2.1, example4.2.2]
  norm_num

end TAOCP.S4_2_2.Ex7
