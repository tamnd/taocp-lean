/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex6

/-! # Exercise 4.7-6: a solution -/

namespace TAOCP.S4_7.Ex6

open PowerSeries

/-- The solution of exercise 4.7-6. The key identity is
`V⁻¹ - x (2 - V x) = V (V⁻¹ - x)²`. -/
theorem solved : statement := by
  intro K _ V hV
  have hVV : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel V hV
  have step : ∀ (x : K⟦X⟧) (N : ℕ), X ^ N ∣ V⁻¹ - x → X ^ (2 * N) ∣ V⁻¹ - x * (2 - V * x) := by
    rintro x N ⟨c, hc⟩
    refine ⟨V * c ^ 2, ?_⟩
    have e : V⁻¹ - x * (2 - V * x) = V * (V⁻¹ - x) ^ 2 := by
      linear_combination (2 * x - V⁻¹) * hVV
    rw [e, hc]
    ring
  refine ⟨step, fun k => ?_⟩
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, pow_one, X_dvd_iff, map_sub, constantCoeff_inv,
      constantCoeff_C, sub_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 ^ (k + 1) = 2 * 2 ^ k from pow_succ' 2 k]
    exact step _ _ ih

end TAOCP.S4_7.Ex6
