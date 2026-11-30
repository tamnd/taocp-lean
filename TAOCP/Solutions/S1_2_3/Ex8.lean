/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex8

/-! # Exercise 1.2.3-8: a solution -/

namespace TAOCP.S1_2_3.Ex8

/-- The solution of exercise 1.2.3-8. -/
theorem solved : statement := by
  let a : ℕ → ℕ → ℝ := fun i j => if j = i then 1 else if j = i + 1 then -1 else 0
  have row : ∀ i, ∑' j, a i j = 0 := by
    intro i
    rw [tsum_eq_sum (s := {i, i + 1})]
    · simp [a]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [a, hj.1, hj.2]
  have col : ∀ j, ∑' i, a i j = if j = 0 then 1 else 0 := by
    intro j
    cases j with
    | zero =>
      rw [tsum_eq_single 0]
      · simp [a]
      · intro i hi; simp [a, hi.symm]
    | succ k =>
      rw [tsum_eq_sum (s := {k, k + 1})]
      · simp [a]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp only [a]
        split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine summable_of_ne_finset_zero (s := {i, i + 1}) ?_
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a, hj.1, hj.2]
  · intro j
    refine summable_of_ne_finset_zero (s := {j, j - 1}) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [a]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [row]; exact summable_zero
  · simp only [col]
    exact summable_of_ne_finset_zero (s := {0}) (fun j hj => by simpa using hj)
  · simp only [row, col]
    simp

end TAOCP.S1_2_3.Ex8
