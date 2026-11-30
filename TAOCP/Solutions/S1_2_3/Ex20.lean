/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex20

/-! # Exercise 1.2.3-20: a solution -/

namespace TAOCP.S1_2_3.Ex20

/-- The solution of exercise 1.2.3-20. -/
theorem solved : statement := by
  intro b n
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : ∑ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℤ) - k) * b ^ k =
        ∑ k ∈ Finset.range n, ((n : ℤ) - k) * b ^ k + ∑ k ∈ Finset.range (n + 1), b ^ k := by
      have : ∀ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℤ) - k) * b ^ k =
          ((n : ℤ) - k) * b ^ k + b ^ k := by
        intro k _; push_cast; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_range_succ _ n]
      simp
    rw [hA]
    have g : (∑ k ∈ Finset.range (n + 1), b ^ k) * (b - 1) = b ^ (n + 1) - 1 := geom_sum_mul b (n + 1)
    rw [Finset.sum_range_succ _ (n + 1)]
    push_cast
    linear_combination ih + g

end TAOCP.S1_2_3.Ex20
