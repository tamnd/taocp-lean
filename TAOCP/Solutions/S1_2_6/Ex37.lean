/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex37

/-! # Exercise 1.2.6-37: a solution -/

namespace TAOCP.S1_2_6.Ex37

open Finset

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), g j = ∑ k ∈ range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ m, add_assoc]

theorem sum_even_choose (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose (2 * k) : ℤ)) * 2 = 2 ^ n + if n = 0 then 1 else 0 := by
  have h1 : ∑ j ∈ range (n + 1), (n.choose j : ℤ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  have h2 := Int.alternating_sum_range_choose (n := n)
  have key : ∑ j ∈ range (2 * (n + 1)), (n.choose j : ℤ) * (1 + (-1 : ℤ) ^ j)
      = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (1 + (-1 : ℤ) ^ j) := by
    symm
    refine sum_subset (fun k hk => mem_range.2 (by have := mem_range.1 hk; omega)) (fun k _ hk => ?_)
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.not.1 hk; omega)]
    simp
  rw [sum_range_two_mul] at key
  have e : ∀ k ∈ range (n + 1),
      ((n.choose (2 * k) : ℤ) * (1 + (-1 : ℤ) ^ (2 * k)) +
        (n.choose (2 * k + 1) : ℤ) * (1 + (-1 : ℤ) ^ (2 * k + 1))) = (n.choose (2 * k) : ℤ) * 2 := by
    intro k _
    rw [pow_succ, pow_mul]
    simp
    try ring
  rw [sum_congr rfl e, ← sum_mul] at key
  rw [key]
  simp only [mul_add, mul_one, sum_add_distrib, h1]
  have : ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (-1 : ℤ) ^ j = if n = 0 then 1 else 0 := by
    rw [← h2]; exact sum_congr rfl (fun k _ => mul_comm _ _)
  rw [this]

/-- The solution of exercise 1.2.6-37. -/
theorem solved : statement := by
  intro n
  have hf : ∑ᶠ k : ℤ, binom (n : ℝ) (2 * k) = ∑ k ∈ range (n + 1), (n.choose (2 * k) : ℝ) := by
    rw [finsum_int_eq_sum_range _ n]
    · refine sum_congr rfl (fun k _ => ?_)
      have : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
      rw [this, binom_natCast]
    · intro k hk; rw [binom_of_neg _ (by omega)]
    · intro k hk; rw [binom_natCast_of_gt n (by omega)]
  rw [hf]
  have h := sum_even_choose n
  have : ((∑ k ∈ range (n + 1), (n.choose (2 * k) : ℝ)) * 2 : ℝ) =
      (2 : ℝ) ^ n + if n = 0 then 1 else 0 := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    exact h'
  rcases n with _ | n
  · simp [answer]
  · simp only [answer]
    rw [if_neg (by omega)] at this
    push_cast
    rw [pow_succ] at this
    linarith

end TAOCP.S1_2_6.Ex37
