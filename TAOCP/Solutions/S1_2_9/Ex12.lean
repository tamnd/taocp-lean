/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex12

/-! # Exercise 1.2.9-12: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex12

/-- The solution of exercise 1.2.9-12. -/
theorem solved : statement := by
  unfold statement answer
  set G : ℚ⟦X⟧⟦X⟧ := PowerSeries.mk fun n : ℕ => PowerSeries.mk fun m : ℕ => (n.choose m : ℚ)
    with hG
  have e1 : G * (1 - C (1 + X : ℚ⟦X⟧) * X) = G - X * (C (1 + X : ℚ⟦X⟧) * G) := by ring
  rw [e1]
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | n
  · refine PowerSeries.ext fun m => ?_
    rcases m with _ | m <;> simp [hG]
  · rw [map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_one, if_neg (by omega)]
    have g1 : coeff (n + 1) G = PowerSeries.mk fun m : ℕ => (((n + 1).choose m : ℕ) : ℚ) := by
      simp [hG]
    have g0 : coeff n G = PowerSeries.mk fun m : ℕ => ((n.choose m : ℕ) : ℚ) := by
      simp [hG]
    rw [g1, g0]
    refine PowerSeries.ext fun m => ?_
    rcases m with _ | m
    · simp
    · simp [add_mul, Nat.choose_succ_succ, coeff_succ_X_mul]
      ring

end TAOCP.S1_2_9.Ex12
