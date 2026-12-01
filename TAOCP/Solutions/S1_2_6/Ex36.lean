/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex36

/-! # Exercise 1.2.6-36: a solution -/

namespace TAOCP.S1_2_6.Ex36

open Finset

/-- The solution of exercise 1.2.6-36. -/
theorem solved : statement := by
  intro n
  have h1 : ∑ᶠ k : ℤ, binom (n : ℝ) k = 2 ^ n := by
    have := finsum_binom_natCast (R := ℝ) n (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    exact_mod_cast Nat.sum_range_choose n
  have h2 : ∑ᶠ k : ℤ, binom (n : ℝ) k * (-1 : ℝ) ^ k = if n = 0 then 1 else 0 := by
    rw [finsum_binom_natCast (R := ℝ) n (fun k => (-1 : ℝ) ^ k)]
    simp only [zpow_natCast]
    have h := Int.alternating_sum_range_choose (n := n)
    have h' : ((∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) : ℤ) : ℝ) =
        ((if n = 0 then 1 else 0 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    have e : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ k =
        ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) := sum_congr rfl fun k _ => mul_comm _ _
    rw [e]
    exact h'
  exact Prod.ext h1 h2

end TAOCP.S1_2_6.Ex36
