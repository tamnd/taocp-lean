/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex12

/-! # Exercise 1.2.5-12: a solution -/

namespace TAOCP.S1_2_5.Ex12

/-- The sum of the digits of a number given by a digit function. -/
theorem digits_sum_eq (p : ℕ) (hp : 1 < p) :
    ∀ (k : ℕ) (a : ℕ → ℕ), (∀ i, a i < p) → ∀ n : ℕ,
      n = ∑ i ∈ Finset.range (k + 1), a i * p ^ i →
        (Nat.digits p n).sum = ∑ i ∈ Finset.range (k + 1), a i := by
  intro k
  induction k with
  | zero =>
    intro a ha n hn
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hn ⊢
    subst hn
    by_cases h0 : a 0 = 0
    · simp [h0]
    · rw [Nat.digits_of_lt p (a 0) h0 (ha 0)]
      simp
  | succ k ih =>
    intro a ha n hn
    have hn' : n = a 0 + p * ∑ i ∈ Finset.range (k + 1), a (i + 1) * p ^ i := by
      rw [hn, Finset.sum_range_succ' _ (k + 1)]
      simp only [pow_zero, mul_one, pow_succ, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    set y := ∑ i ∈ Finset.range (k + 1), a (i + 1) * p ^ i with hy
    have ihy := ih (fun i => a (i + 1)) (fun i => ha _) y hy
    rw [Finset.sum_range_succ' _ (k + 1)]
    by_cases h : a 0 ≠ 0 ∨ y ≠ 0
    · rw [hn', Nat.digits_add p hp _ _ (ha 0) h]
      simp [ihy, add_comm]
    · push Not at h
      rw [hn', h.1, h.2]
      simp only [mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
      rw [h.2] at ihy
      simp at ihy
      simp [← ihy, h.1]

/-- The solution of exercise 1.2.5-12. -/
theorem solved : statement := by
  intro p hp k a ha n hn
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) hp
  rw [← Nat.padicValNat_def] at h1
  rw [digits_sum_eq p hp.one_lt k a ha n hn] at h1
  have hle : ∑ i ∈ Finset.range (k + 1), a i ≤ n := by
    rw [← digits_sum_eq p hp.one_lt k a ha n hn]
    exact Nat.digit_sum_le p n
  have h2 : ((p : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [answer, eq_div_iff h2]
  have h3 : ((p - 1 : ℕ) : ℚ) * (padicValNat p n.factorial : ℚ) = ((n - ∑ i ∈ Finset.range (k + 1), a i : ℕ) : ℚ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub hle, Nat.cast_sub hp.one_lt.le] at h3
  push_cast at h3
  linarith

end TAOCP.S1_2_5.Ex12
