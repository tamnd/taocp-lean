/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex3

/-! # Exercise 1.2.9-3: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex3

/-- The solution of exercise 1.2.9-3. -/
theorem solved : statement := by
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), harmonic k =
      ((n : ℚ) + 1) * harmonic (n + 1) - ((n : ℚ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ (n + 1)]
      push_cast
      field_simp
      ring
  refine ⟨?_, key⟩
  ext n
  rw [coeff_derivative, map_add, coeff_ogf, coeff_ogf, coeff_ogf, key n]
  ring

end TAOCP.S1_2_9.Ex3
