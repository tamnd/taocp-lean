/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex33

/-! # Exercise 1.2.6-33: a solution -/

namespace TAOCP.S1_2_6.Ex33

theorem falling_add (x y : ℝ) (n : ℕ) :
    fallingPow (x + y) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n p.1 : ℝ) * fallingPow x p.1 * fallingPow y p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := eq21 x y n
  have h' : fallingPow (x + y) n = (n.factorial : ℝ) * binom (x + y) n := by
    rw [binom_eq_fallingPow_div]
    have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  rw [h', ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by omega
  rw [e, binom_eq_fallingPow_div, binom_eq_fallingPow_div]
  have hc := Nat.choose_mul_factorial_mul_factorial hk'
  have hc' : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hc
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← hc']
  field_simp

/-- The solution of exercise 1.2.6-33. -/
theorem solved : statement := by
  intro x y n
  refine ⟨falling_add x y n, ?_⟩
  have h := falling_add (-x) (-y) n
  have e : ∀ (z : ℝ) (k : ℕ), risingPow z k = (-1) ^ k * fallingPow (-z) k := by
    intro z k
    rw [← risingPow_neg, neg_neg]
  rw [e (x + y) n, neg_add, h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [e x, e y]
  have : ((-1 : ℝ) ^ n) = (-1) ^ p.1 * (-1) ^ p.2 := by rw [← pow_add, hp']
  rw [this]
  ring

end TAOCP.S1_2_6.Ex33
