/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex7

/-! # Exercise 1.2.1-7: a solution -/

namespace TAOCP.S1_2_1.Ex7

/-- The solution of exercise 1.2.1-7. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero => simp [answer]
  | succ n ih =>
    have : ∑ k ∈ Finset.Icc 1 (n + 1), (-1 : ℚ) ^ (n + 1 + k) * (k : ℚ) ^ 2 =
        ((n : ℚ) + 1) ^ 2 * (-1) ^ (2 * (n + 1)) -
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + k) * (k : ℚ) ^ 2 := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : ∀ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + 1 + k) * (k : ℚ) ^ 2 =
          -((-1 : ℚ) ^ (n + k) * (k : ℚ) ^ 2) := by
        intro k _
        rw [show n + 1 + k = (n + k) + 1 by ring, pow_succ]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
      rw [show n + 1 + (n + 1) = 2 * (n + 1) by ring]
      push_cast; ring
    rw [this, ih]
    simp [answer, pow_mul]
    ring

end TAOCP.S1_2_1.Ex7
