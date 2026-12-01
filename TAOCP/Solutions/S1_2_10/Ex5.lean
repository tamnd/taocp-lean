/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10
import TAOCP.Problems.S1_2_10.Ex5

/-! # Exercise 1.2.10-5: a solution -/

namespace TAOCP.S1_2_10.Ex5

/-- The solution of exercise 1.2.10-5. -/
theorem solved : statement := by
  obtain ⟨h1, h2⟩ := eq19 (3 / 5) 12
  refine ⟨by rw [h1]; norm_num [answer], ?_⟩
  rw [h2]
  simp only [answer]
  have : (((3 / 5 : ℚ) * (1 - 3 / 5) * ((12 : ℕ) : ℚ) : ℚ) : ℝ) = (6 / 5) ^ 2 * 2 := by
    push_cast; norm_num
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

end TAOCP.S1_2_10.Ex5
