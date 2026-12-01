/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex24

/-! # Exercise 1.2.9-24: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex24

/-- The solution of exercise 1.2.9-24. -/
theorem solved : statement := by
  have general : ∀ (G : ℚ⟦X⟧) (m n : ℕ), lhs G m n = coeff n ((1 + X * G) ^ m) := by
    intro G m n
    rw [add_comm, add_pow, map_sum]
    have e1 : lhs G m n = ∑ k ∈ Finset.range (n + 1),
        (m.choose k : ℚ) * coeff (n - k) (G ^ k) := by
      rw [lhs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have e2 : ∀ k : ℕ, coeff n ((X * G) ^ k * 1 ^ (m - k) * (m.choose k : ℚ⟦X⟧)) =
        (m.choose k : ℚ) * (if k ≤ n then coeff (n - k) (G ^ k) else 0) := by
      intro k
      rw [one_pow, mul_one, mul_pow, mul_comm, ← map_natCast (C (R := ℚ)), coeff_C_mul,
        coeff_X_pow_mul']
    simp only [e2]
    set F : ℕ → ℚ := fun k => (m.choose k : ℚ) * (if k ≤ n then coeff (n - k) (G ^ k) else 0)
      with hF
    have hz : ∀ k, m < k ∨ n < k → F k = 0 := by
      intro k hk
      rcases hk with hk | hk
      · simp [hF, Nat.choose_eq_zero_of_lt hk]
      · simp [hF, not_le.2 hk]
    have s1 : ∑ k ∈ Finset.range (m + 1), F k = ∑ k ∈ Finset.range (m + n + 1), F k :=
      Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        (fun k hk hk' => hz k (Or.inl (by rw [Finset.mem_range] at hk'; omega)))
    have s2 : ∑ k ∈ Finset.range (n + 1), F k = ∑ k ∈ Finset.range (m + n + 1), F k :=
      Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        (fun k hk hk' => hz k (Or.inr (by rw [Finset.mem_range] at hk'; omega)))
    rw [e1, s1, ← s2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [hF, show k ≤ n by omega]
  have one_sub : ogf (fun _ : ℕ => (1 : ℚ)) * (1 - X) = 1 := eq5
  have hpow : ∀ k : ℕ, ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) =
      ogf (fun j => ((k + j).choose k : ℚ)) := by
    intro k
    have hA : ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) * (1 - X) ^ (k + 1) = 1 := by
      rw [← mul_pow, one_sub, one_pow]
    have hB := eq20 k
    calc ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1)
        = ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) *
            (ogf (fun j => ((k + j).choose k : ℚ)) * (1 - X) ^ (k + 1)) := by rw [hB, mul_one]
      _ = (ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) * (1 - X) ^ (k + 1)) *
            ogf (fun j => ((k + j).choose k : ℚ)) := by ring
      _ = _ := by rw [hA, one_mul]
  refine ⟨general, ?_, ?_⟩
  · intro m n
    rw [general]
    have h1 : 1 + X * ogf (fun _ : ℕ => (1 : ℚ)) = ogf (fun _ : ℕ => (1 : ℚ)) := by
      linear_combination -one_sub
    rw [h1]
    rcases m with _ | m
    · rcases n with _ | n <;> simp [answerA]
    · rw [hpow m, coeff_ogf, answerA, Nat.multichoose_eq]
      have : m + 1 + n - 1 = m + n := by omega
      rw [this]
      exact_mod_cast Nat.choose_symm_add
  · intro m n
    rw [general]
    have h1 : 1 + X * ogf (fun k : ℕ => 1 / ((k + 1).factorial : ℚ)) = exp ℚ := by
      ext k
      rcases k with _ | k
      · simp
      · rw [map_add, coeff_succ_X_mul]; simp [coeff_exp, Nat.factorial_succ]
    rw [h1, exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
    simp [answerB, div_eq_inv_mul, mul_comm]

end TAOCP.S1_2_9.Ex24
