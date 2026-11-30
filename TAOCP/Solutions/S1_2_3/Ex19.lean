/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex19

/-! # Exercise 1.2.3-19: a solution -/

namespace TAOCP.S1_2_3.Ex19

/-- Peel off the top term of a sum over an integer interval. -/
theorem sumIccSucc {M : Type} [AddCommMonoid M] (f : ℤ → M) (a b : ℤ) (h : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a (b + 1), f j = ∑ j ∈ Finset.Icc a b, f j + f (b + 1) := by
  have e : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [e, Finset.sum_insert (by simp), add_comm]

/-- The solution of exercise 1.2.3-19. -/
theorem solved : statement := by
  intro a m n
  simp only [answer]
  by_cases h : m ≤ n
  · rw [iverson_true h, mul_one]
    have key : ∀ k : ℕ, ∑ j ∈ Finset.Icc m (m + k), (a j - a (j - 1)) = a (m + k) - a (m - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show m + ((k + 1 : ℕ) : ℤ) = (m + k) + 1 by push_cast; ring,
          sumIccSucc _ _ _ (by omega), ih]
        simp only [add_sub_cancel_right]
        ring
    obtain ⟨k, hk⟩ := Int.le.dest h
    subst hk
    exact key k
  · rw [iverson_false h, mul_zero, Finset.Icc_eq_empty h]
    simp

end TAOCP.S1_2_3.Ex19
