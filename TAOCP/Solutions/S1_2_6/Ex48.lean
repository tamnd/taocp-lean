/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex48

/-! # Exercise 1.2.6-48: a solution -/

namespace TAOCP.S1_2_6.Ex48

open Finset

open TAOCP.S1_2_6 in
/-- The finite sum, with real shift `x`. -/
noncomputable def S (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1) ^ k / ((k : ℝ) + x)

theorem S_succ (n : ℕ) (x : ℝ) : S (n + 1) x = S n x - S n (x + 1) := by
  have A : ∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : ℕ) : ℝ) * (-1) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + x)
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1) ^ (k + 1) / ((k : ℝ) + 1 + x)
        + ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * (-1) ^ (k + 1) / ((k : ℝ) + 1 + x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ']
    push_cast
    ring
  have B : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (-1) ^ (k + 1) / ((k : ℝ) + 1 + x) = -S n (x + 1) := by
    rw [S, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring
  have C : S n x = ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * (-1) ^ (k + 1) / ((k : ℝ) + 1 + x)
      + 1 / x := by
    unfold S
    rw [sum_range_succ' _ n, sum_range_succ _ n]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, zero_add]
    push_cast
    rfl
  have D : S (n + 1) x = ∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : ℕ) : ℝ) * (-1) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) + x) + 1 / x := by
    unfold S
    rw [sum_range_succ' _ (n + 1)]
    simp
  rw [D, A, B, C]
  ring

theorem S_eq (n : ℕ) : ∀ x : ℝ, (∀ k : ℕ, k ≤ n → x + k ≠ 0) →
    S n x = (n.factorial : ℝ) / ∏ j ∈ range (n + 1), (x + j) := by
  induction n with
  | zero =>
    intro x hx
    have := hx 0 le_rfl
    simp [S]
  | succ n ih =>
    intro x hx
    rw [S_succ, ih x (fun k hk => hx k (by omega)),
      ih (x + 1) (fun k hk => by
        have := hx (k + 1) (by omega)
        push_cast at this
        intro h; apply this; linarith)]
    have h0 : ∀ k : ℕ, k ≤ n + 1 → x + k ≠ 0 := hx
    have hp : ∏ j ∈ range (n + 1), (x + j) ≠ 0 :=
      prod_ne_zero_iff.2 fun j hj => h0 j (by have := mem_range.1 hj; omega)
    have hq : ∏ j ∈ range (n + 1), (x + 1 + j) ≠ 0 :=
      prod_ne_zero_iff.2 fun j hj => by
        have := h0 (j + 1) (by have := mem_range.1 hj; omega)
        push_cast at this
        intro h; apply this; linarith
    have e1 : ∏ j ∈ range (n + 1 + 1), (x + j) = (∏ j ∈ range (n + 1), (x + j)) * (x + (n + 1 : ℕ)) :=
      prod_range_succ _ _
    have e2 : ∏ j ∈ range (n + 1 + 1), (x + j) = x * ∏ j ∈ range (n + 1), (x + 1 + j) := by
      rw [prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      ring
    have hx0 : x ≠ 0 := by simpa using h0 0 (by omega)
    have hl : x + ((n + 1 : ℕ) : ℝ) ≠ 0 := h0 (n + 1) le_rfl
    have hq' : ∏ j ∈ range (n + 1), (x + 1 + j) = (∏ j ∈ range (n + 1), (x + j)) * (x + (n + 1 : ℕ)) / x := by
      rw [← e1, e2]; field_simp
    rw [hq', e1, Nat.factorial_succ]
    generalize ∏ j ∈ range (n + 1), (x + (j : ℝ)) = P at hp ⊢
    field_simp
    push_cast
    ring

theorem prod_eq (x : ℝ) (n : ℕ) : ∏ j ∈ range (n + 1), (x + j) = x * risingPow (x + 1) n := by
  induction n with
  | zero => simp [risingPow_zero]
  | succ n ih =>
    rw [prod_range_succ, ih, risingPow_succ]
    push_cast
    ring

/-- The solution of exercise 1.2.6-48. -/
theorem solved : statement := by
  intro n x hx
  constructor
  · have : ∑ᶠ k : ℤ, binom (n : ℝ) k * (-1 : ℝ) ^ k / ((k : ℝ) + x) =
        ∑ᶠ k : ℤ, binom (n : ℝ) k * ((-1 : ℝ) ^ k / ((k : ℝ) + x)) := by
      refine finsum_congr fun k => ?_
      rw [mul_div_assoc]
    rw [this, finsum_binom_natCast n (fun k : ℤ => (-1 : ℝ) ^ k / ((k : ℝ) + x))]
    rw [← S_eq n x hx, S]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc]
    simp
  · rw [prod_eq, binom_eq_fallingPow_div, fallingPow_eq_risingPow]
    have e : (n : ℝ) + x - n + 1 = x + 1 := by ring
    rw [e]
    rw [one_div, mul_div_assoc', inv_div]

end TAOCP.S1_2_6.Ex48
