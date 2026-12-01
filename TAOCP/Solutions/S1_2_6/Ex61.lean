/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Solutions.S1_2_6.Ex55
import TAOCP.Problems.S1_2_6.Ex61

/-! # Exercise 1.2.6-61: a solution -/

namespace TAOCP.S1_2_6.Ex61

open Finset

/-- The inversion of the Stirling triangles in the order `∑_k [i, k] (-1)^(k+j) {k, j} = [i = j]`, read off from exercise 55. -/
theorem sum_stirling1_signed_stirling2 (i j : ℕ) :
    ∑ k ∈ range (i + 1), (stirling1 i k : ℤ) * ((-1) ^ (k + j) * (stirling2 k j : ℤ)) =
      if i = j then 1 else 0 := by
  have hi : i < i + j + 1 := by omega
  have hj : j < i + j + 1 := by omega
  have h := congrFun (congrFun (Ex55.solved (i + j + 1)).1.1 ⟨i, hi⟩) ⟨j, hj⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Ex55.first, Ex55.answerFirst, Fin.val_mk, Fin.mk.injEq] at h
  rw [sum_fin_eq_sum_range (i + j + 1) i hi
    (fun k => (stirling1 i k : ℤ) * ((-1) ^ (k + j) * (stirling2 k j : ℤ)))
    (fun k hk => by simp [stirling1_eq_zero_of_lt hk])] at h
  exact h

/-- The same inversion in `ℚ`, with the factors in the order of the exercise. -/
theorem orth (i j : ℕ) :
    ∑ k ∈ range (i + 1), (stirling1 i k : ℚ) * stirling2 k j * (-1) ^ (k + j) =
      if i = j then 1 else 0 := by
  calc _ = (((∑ k ∈ range (i + 1), (stirling1 i k : ℤ) * ((-1) ^ (k + j) * (stirling2 k j : ℤ)) : ℤ)) : ℚ) := by
        push_cast
        exact sum_congr rfl (fun k _ => by ring)
    _ = _ := by
        rw [sum_stirling1_signed_stirling2]
        split_ifs <;> simp

/-- The recurrence `a(n + 1, m) = (n + 1) a(n, m) + [n + 1 = m]` of the sum. -/
theorem step (n m : ℕ) :
    ∑ k ∈ range (n + 1 + 1), (stirling1 (n + 1 + 1) (k + 1) : ℚ) * stirling2 k m * (-1) ^ (k + m) =
      (n + 1) * ∑ k ∈ range (n + 1), (stirling1 (n + 1) (k + 1) : ℚ) * stirling2 k m * (-1) ^ (k + m) +
        if n + 1 = m then 1 else 0 := by
  rw [← orth (n + 1) m]
  have e : ∀ k : ℕ, (stirling1 (n + 1 + 1) (k + 1) : ℚ) * stirling2 k m * (-1) ^ (k + m) =
      (n + 1) * ((stirling1 (n + 1) (k + 1) : ℚ) * stirling2 k m * (-1) ^ (k + m)) +
        (stirling1 (n + 1) k : ℚ) * stirling2 k m * (-1) ^ (k + m) := by
    intro k
    rw [stirling1_succ_succ]
    push_cast
    ring
  rw [sum_congr rfl (fun k _ => e k), sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ _ (n + 1), stirling1_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1)]
  simp

/-- The solution of exercise 1.2.6-61. -/
theorem solved : statement := by
  intro n
  induction n with
  | zero =>
    intro m
    rcases m with _ | m
    · simp [answer, stirling1, stirling2, Nat.stirlingFirst_succ_succ]
    · simp [answer, stirling1, stirling2, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    intro m
    rw [step, ih m]
    unfold answer
    rcases lt_trichotomy m (n + 1) with h | h | h
    · rw [if_pos (show m ≤ n by omega), if_neg (show ¬(n + 1 = m) by omega),
        if_pos (show m ≤ n + 1 by omega), Nat.factorial_succ]
      push_cast
      ring
    · subst h
      rw [if_neg (show ¬(n + 1 ≤ n) by omega), if_pos (show n + 1 = n + 1 from rfl),
        if_pos (show n + 1 ≤ n + 1 from le_rfl)]
      have : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [div_self this]
      ring
    · rw [if_neg (show ¬(m ≤ n) by omega), if_neg (show ¬(n + 1 = m) by omega),
        if_neg (show ¬(m ≤ n + 1) by omega)]
      ring

end TAOCP.S1_2_6.Ex61
