/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_6.Ex40
import TAOCP.Problems.S1_2_6.Ex43

/-! # Exercise 1.2.6-43: a solution -/

namespace TAOCP.S1_2_6.Ex43

/-- The solution of exercise 1.2.6-43, from `Γ(1/2) = √π`. -/
theorem solved : statement := by
  unfold statement
  rw [Ex40.beta_eq_Gamma (by norm_num) (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.Gamma_one, Real.Gamma_one_half_eq, div_one, Real.mul_self_sqrt Real.pi_pos.le]

end TAOCP.S1_2_6.Ex43
