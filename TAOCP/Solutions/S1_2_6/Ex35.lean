/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex35

/-! # Exercise 1.2.6-35: a solution -/

namespace TAOCP.S1_2_6.Ex35

open Finset

/-- The solution of exercise 1.2.6-35. -/
theorem solved : statement := by
  intro c d hc hd h1 h2
  have hc' : ∀ n k : ℕ, c n k = stirling1 n k := by
    intro n k
    by_cases hk : k ≤ n
    · have hz : ∀ x : ℝ, ∑ k ∈ range (n + 1),
          ((-1 : ℝ) ^ (n - k) * ((c n k : ℝ) - (stirling1 n k : ℝ))) * x ^ k = 0 := by
        intro x
        have e1 := h1 n x
        have e2 := eq44 x n
        have : ∑ k ∈ range (n + 1), ((-1 : ℝ) ^ (n - k) * ((c n k : ℝ) - (stirling1 n k : ℝ))) * x ^ k =
            ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (c n k : ℝ) * x ^ k -
              ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (stirling1 n k : ℝ) * x ^ k := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl (fun k _ => by ring)
        rw [this, ← e1, ← e2]; ring
      have h := coeff_eq_zero_of_eval_zero _ n hz k hk
      have h' : ((c n k : ℝ) - (stirling1 n k : ℝ)) = 0 :=
        (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
      have : (c n k : ℝ) = (stirling1 n k : ℝ) := by linarith
      exact_mod_cast this
    · push Not at hk
      rw [hc n k hk, stirling1_eq_zero_of_lt hk]; simp
  have hd' : ∀ n k : ℕ, d n k = stirling2 n k := by
    intro n k
    by_cases hk : k ≤ n
    · have hz : ∀ x : ℝ, ∑ k ∈ range (n + 1),
          ((d n k : ℝ) - (stirling2 n k : ℝ)) * fallingPow x k = 0 := by
        intro x
        have e1 := h2 n x
        have e2 := eq45 x n
        have : ∑ k ∈ range (n + 1), ((d n k : ℝ) - (stirling2 n k : ℝ)) * fallingPow x k =
            ∑ k ∈ range (n + 1), (d n k : ℝ) * fallingPow x k -
              ∑ k ∈ range (n + 1), (stirling2 n k : ℝ) * fallingPow x k := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl (fun k _ => by ring)
        rw [this, ← e1, ← e2]; ring
      have h := falling_coeff_eq_zero _ n hz k hk
      have : (d n k : ℝ) = (stirling2 n k : ℝ) := by linarith
      exact_mod_cast this
    · push Not at hk
      rw [hd n k hk, stirling2_eq_zero_of_lt hk]; simp
  intro n m
  simp only [hc', hd']
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast stirling1_succ_succ n m
  · rcases n with _ | n
    · simp [stirling1, Nat.stirlingFirst_succ_zero]
    · simp [stirling1, Nat.stirlingFirst_succ_zero, Nat.stirlingFirst_zero_succ]
  · exact_mod_cast stirling2_succ_succ n m
  · simp [stirling2, Nat.stirlingSecond_succ_zero]

end TAOCP.S1_2_6.Ex35
