/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex4

/-! # Exercise 1.2.1-4: a solution -/

namespace TAOCP.S1_2_1.Ex4

/-- The solution of exercise 1.2.1-4. -/
theorem solved : statement := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have key : ∀ n : ℕ, 1 ≤ n → Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ) ∧
      Real.goldenRatio ^ ((n : ℤ) - 1) ≤ (Nat.fib (n + 1) : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨?_, ?_⟩
      · rw [show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
        simpa using inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le
      · norm_num
    | succ n hn ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨by rw [show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by push_cast; ring]; exact h1, ?_⟩
      have e : Real.goldenRatio ^ (((n + 1 : ℕ) : ℤ) - 1) =
          Real.goldenRatio ^ ((n : ℤ) - 2) + Real.goldenRatio ^ ((n : ℤ) - 1) := by
        have : Real.goldenRatio ^ (((n + 1 : ℕ) : ℤ) - 1) =
            Real.goldenRatio ^ ((n : ℤ) - 2) * Real.goldenRatio ^ (2 : ℤ) := by
          rw [← zpow_add₀ hφ]; congr 1; push_cast; ring
        rw [this, show Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio + 1 by
          rw [zpow_ofNat]; exact Real.goldenRatio_sq]
        rw [mul_add, mul_one, ← zpow_add_one₀ hφ, show (n : ℤ) - 2 + 1 = n - 1 by ring, add_comm]
      rw [e, Nat.fib_add_two (n := n)]
      push_cast
      linarith
  intro n hn
  exact (key n hn).1

end TAOCP.S1_2_1.Ex4
