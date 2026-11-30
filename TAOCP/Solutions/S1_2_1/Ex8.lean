/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex8

/-! # Exercise 1.2.1-8: a solution -/

namespace TAOCP.S1_2_1.Ex8

namespace a

/-- Part (a) of exercise 1.2.1-8. -/
theorem solved : statement := by
  have key : ∀ (c : ℤ) (n : ℕ), ∑ k ∈ Finset.range n, (c + 2 * (k : ℤ)) = n * c + n * (n - 1) := by
    intro c n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  intro n _
  have := key ((n : ℤ) ^ 2 - n + 1) n
  rw [this]
  ring

end a

namespace b

/-- Part (b) of exercise 1.2.1-8. -/
theorem solved : statement := by
  have gauss : ∀ n : ℕ, 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    have h := gauss n
    generalize ∑ k ∈ Finset.Icc 1 n, k = S at h ⊢
    have : (S + (n + 1)) ^ 2 = S ^ 2 + (2 * S) * (n + 1) + (n + 1) ^ 2 := by ring
    rw [this, h]; ring

end b

end TAOCP.S1_2_1.Ex8
