/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_3.Ex30
import TAOCP.Problems.S1_2_3.Ex31

/-! # Exercise 1.2.3-31: a solution -/

namespace TAOCP.S1_2_3.Ex31

/-- The solution of exercise 1.2.3-31. -/
theorem solved : statement := by
  intro n u v
  have h := TAOCP.S1_2_3.Ex30.solved ℚ n u (fun _ => 1) (fun _ => 1) v
  beta_reduce at h
  have e : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n, (u j * 1 - u k * 1) * (1 * v k - 1 * v j) =
      -∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n, (u j - u k) * (v j - v k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have s1 : ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) * 1 = n := by simp
  have s2 : ∑ j ∈ Finset.Icc 1 n, u j * 1 = ∑ j ∈ Finset.Icc 1 n, u j := by simp
  have s3 : ∑ j ∈ Finset.Icc 1 n, (1 : ℚ) * v j = ∑ j ∈ Finset.Icc 1 n, v j := by simp
  rw [s1, s2, s3, e] at h
  simp only [answer]
  linear_combination h

end TAOCP.S1_2_3.Ex31
