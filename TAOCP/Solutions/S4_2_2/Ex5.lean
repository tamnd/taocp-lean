/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex5

namespace TAOCP.S4_2_2.Ex5

open TAOCP.S4_2_1

/-- With `u = v = 7`: `7 ⊘ 7 = 1`, but `1 ⊘ 7 = 0.14285714` and `7 ⊗ 0.14285714 = 0.99999998`. -/
theorem fdiv_example :
    fdiv 10 8 (7 : ℚ) 7 = 1 ∧ fmul 10 8 (7 : ℚ) (fdiv 10 8 1 7) = 99999998 / 10 ^ 8 := by
  decide +kernel

theorem solved : statement := by
  intro h
  have h7 : IsFP 10 8 (7 : ℚ) := ⟨7, 0, by norm_num, by norm_num⟩
  have := h 7 7 h7 h7 (by norm_num)
  rw [fdiv_example.1, fdiv_example.2] at this
  norm_num at this

end TAOCP.S4_2_2.Ex5
