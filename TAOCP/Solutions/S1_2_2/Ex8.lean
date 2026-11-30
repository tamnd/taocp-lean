/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex8

/-! # Exercise 1.2.2-8: a solution -/

namespace TAOCP.S1_2_2.Ex8

/-- The solution of exercise 1.2.2-8. -/
theorem solved : statement := by
  intro m hm u hu
  refine ⟨u ^ ((1 : ℝ) / m), ⟨Real.rpow_pos_of_pos hu _, ?_⟩, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    have : (m : ℝ) ≠ 0 := by positivity
    rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]
  · rintro y ⟨hy, hyu⟩
    have : (u ^ ((1 : ℝ) / m)) ^ m = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
      have : (m : ℝ) ≠ 0 := by positivity
      rw [one_div, inv_mul_cancel₀ this, Real.rpow_one]
    exact (pow_left_inj₀ hy.le (Real.rpow_pos_of_pos hu _).le hm.ne').mp (hyu.trans this.symm)

end TAOCP.S1_2_2.Ex8
