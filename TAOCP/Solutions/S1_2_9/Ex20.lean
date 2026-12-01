/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex20

/-! # Exercise 1.2.9-20: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex20

/-- The solution of exercise 1.2.9-20. -/
theorem solved : statement := by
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
  have hk : ∀ k : ℕ, C ((k.factorial : ℕ) : ℚ) * X ^ k * ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) =
      ogf (fun n => (n.descFactorial k : ℚ)) := by
    intro k
    rw [hpow, mul_assoc]
    ext n
    rw [coeff_C_mul, coeff_X_pow_mul', coeff_ogf]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, coeff_ogf, Nat.descFactorial_eq_factorial_mul_choose]
      have : k + (n - k) = n := by omega
      rw [this]
      push_cast
      rfl
    · rw [if_neg hkn, mul_zero]
      simp [coeff_ogf, Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < k)]
  intro m
  ext n
  rw [coeff_ogf, map_sum]
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
  have h' : ((n : ℚ) ^ m) = ∑ k ∈ Finset.range (m + 1), (stirling2 m k : ℚ) * n.descFactorial k := by
    exact_mod_cast h
  rw [h']
  refine Finset.sum_congr rfl fun k _ => ?_
  have : C ((answer m k : ℕ) : ℚ) * X ^ k * ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1) =
      C (stirling2 m k : ℚ) * (C ((k.factorial : ℕ) : ℚ) * X ^ k *
        ogf (fun _ : ℕ => (1 : ℚ)) ^ (k + 1)) := by
    simp only [answer, Nat.cast_mul, map_mul]
    ring
  rw [this, hk, coeff_C_mul, coeff_ogf]

end TAOCP.S1_2_9.Ex20
