/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex55

/-! # Exercise 1.2.6-55: a solution -/

namespace TAOCP.S1_2_6.Ex55

open Finset

/-- Eq. (44) with the sum extended to `range (i + 1)`, for `k ≤ i`, and with sign `(-1)^(k+j)`. -/
theorem falling_eq_sum_ext (x : ℝ) (i k : ℕ) (hk : k ≤ i) :
    fallingPow x k = ∑ j ∈ range (i + 1), (-1 : ℝ) ^ (k + j) * (stirling1 k j : ℝ) * x ^ j := by
  rw [eq44 x k]
  have h1 : ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (stirling1 k j : ℝ) * x ^ j =
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k + j) * (stirling1 k j : ℝ) * x ^ j := by
    refine sum_congr rfl (fun j hj => ?_)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
    subst hd
    rw [Nat.add_sub_cancel_left, show j + d + j = d + 2 * j by ring, pow_add, pow_mul]
    simp
  rw [h1]
  refine sum_subset (range_subset_range.2 (by omega)) (fun j hj hj' => ?_)
  rw [stirling1_eq_zero_of_lt (by have := mem_range.not.1 hj'; omega)]
  simp

/-- The inversion of the Stirling triangles: `∑_k {i, k} (-1)^(k+j) [k, j] = [i = j]`. -/
theorem sum_stirling2_signed_stirling1 (i j : ℕ) :
    ∑ k ∈ range (i + 1), (stirling2 i k : ℤ) * ((-1) ^ (k + j) * (stirling1 k j : ℤ)) =
      if i = j then 1 else 0 := by
  by_cases hj : i < j
  · rw [if_neg (by omega)]
    refine sum_eq_zero (fun k hk => ?_)
    rw [stirling1_eq_zero_of_lt (by have := mem_range.1 hk; omega)]
    simp
  push Not at hj
  set c : ℕ → ℤ := fun j => ∑ k ∈ range (i + 1),
    (stirling2 i k : ℤ) * ((-1) ^ (k + j) * (stirling1 k j : ℤ)) with hc
  have hU : ∀ x : ℝ, ∑ j ∈ range (i + 1), ((c j : ℤ) : ℝ) * x ^ j = x ^ i := by
    intro x
    have hr : x ^ i = ∑ k ∈ range (i + 1), ∑ j ∈ range (i + 1),
        (stirling2 i k : ℝ) * ((-1) ^ (k + j) * (stirling1 k j : ℝ) * x ^ j) := by
      rw [eq45 x i]
      refine sum_congr rfl (fun k hk => ?_)
      rw [falling_eq_sum_ext x i k (by have := mem_range.1 hk; omega), mul_sum]
    rw [hr, sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [hc]
    push_cast
    rw [sum_mul]
    exact sum_congr rfl (fun k _ => by ring)
  have hz : ∀ x : ℝ, ∑ j ∈ range (i + 1),
      (((c j : ℤ) : ℝ) - (if j = i then 1 else 0)) * x ^ j = 0 := by
    intro x
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range]
    rw [hU x, if_pos (by omega)]
    ring
  have h := coeff_eq_zero_of_eval_zero _ i hz j hj
  show c j = _
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl] at h ⊢
    have : ((c j : ℤ) : ℝ) = 1 := by linarith
    exact_mod_cast this
  · rw [if_neg hji] at h
    rw [if_neg (fun h' => hji h'.symm)]
    have : ((c j : ℤ) : ℝ) = 0 := by linarith
    exact_mod_cast this

/-- The solution of exercise 1.2.6-55. -/
theorem solved : statement := by
  have hA : ∀ N : ℕ, second N * answerSecond N = 1 := by
    intro N
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [second, answerSecond]
    rw [sum_fin_eq_sum_range N i i.2
      (fun k => (stirling2 i k : ℤ) * ((-1) ^ (k + (j : ℕ)) * (stirling1 k j : ℤ)))
      (fun k hk => by rw [stirling2_eq_zero_of_lt hk]; simp),
      sum_stirling2_signed_stirling1]
    simp [Fin.ext_iff]
  have hB : ∀ N : ℕ, answerSecond N * second N = 1 := fun N => mul_eq_one_comm.1 (hA N)
  have hC : ∀ N : ℕ, first N * answerFirst N = 1 := by
    intro N
    ext i j
    have h := congrFun (congrFun (hB N) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    simp only [first, answerFirst, second, answerSecond] at h ⊢
    have e : ∀ k : Fin N, (stirling1 i k : ℤ) * ((-1) ^ ((k : ℕ) + (j : ℕ)) * (stirling2 k j : ℤ)) =
        (-1) ^ ((i : ℕ) + (j : ℕ)) *
          (((-1) ^ ((i : ℕ) + (k : ℕ)) * (stirling1 i k : ℤ)) * (stirling2 k j : ℤ)) := by
      intro k
      have : ((-1 : ℤ) ^ ((k : ℕ) + (j : ℕ))) =
          (-1) ^ ((i : ℕ) + (j : ℕ)) * (-1) ^ ((i : ℕ) + (k : ℕ)) := by
        rw [← pow_add, show (i : ℕ) + (j : ℕ) + ((i : ℕ) + (k : ℕ)) = 2 * (i : ℕ) + ((k : ℕ) + (j : ℕ)) by ring,
          pow_add (-1 : ℤ) (2 * (i : ℕ)), pow_mul]
        simp
      rw [this]; ring
    rw [sum_congr rfl (fun k _ => e k), ← mul_sum, h]
    by_cases hij : i = j
    · subst hij
      simp [← pow_add, ← two_mul, pow_mul]
    · simp [hij]
  exact fun N => ⟨⟨hC N, mul_eq_one_comm.1 (hC N)⟩, hA N, hB N⟩

end TAOCP.S1_2_6.Ex55
