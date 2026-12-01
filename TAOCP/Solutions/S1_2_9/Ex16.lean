/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex16

/-! # Exercise 1.2.9-16: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex16

/-- The solution of exercise 1.2.9-16. -/
theorem solved : statement := by
  intro n r
  refine ⟨?_, ?_⟩
  · ext k
    have e : answer n r = ∏ _i : Fin n, ∑ j ∈ Finset.range (r + 1), (X : ℚ⟦X⟧) ^ j := by
      simp [answer]
    rw [e, Finset.prod_univ_sum, map_sum]
    simp only [Finset.prod_pow_eq_pow_sum, coeff_X_pow, coeff_ogf, count, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [eq_comm]
  · rw [answer, ← mul_pow, geom_sum_mul_neg]

end TAOCP.S1_2_9.Ex16
