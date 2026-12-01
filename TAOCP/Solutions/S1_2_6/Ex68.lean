/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_6.Ex68

/-! # Exercise 1.2.6-68: a solution -/

namespace TAOCP.S1_2_6.Ex68

open Finset

/-- The term `C(n, k) p ^ k (1 - p) ^ (n - k)` of the binomial distribution. -/
noncomputable def bt (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The telescoping sum `∑_{k < m} t_k (n p - k) = m C(n, m) p ^ m (1 - p) ^ (n + 1 - m)` for `m ≤ n + 1`. -/
theorem partial_sum (n : ℕ) (p : ℝ) (m : ℕ) (hm : m ≤ n + 1) :
    ∑ k ∈ range m, bt n p k * (n * p - k) =
      m * (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    have hmn : m ≤ n := by omega
    have hc : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
      have h := Nat.choose_succ_right_eq n m
      have h' : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by
        rw [h]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hmn, Nat.cast_add, Nat.cast_one] at h'
      exact h'
    have he : n + 1 - m = (n - m) + 1 := by omega
    have he2 : n + 1 - (m + 1) = n - m := by omega
    rw [he, he2, bt]
    push_cast
    linear_combination (-(p ^ (m + 1) * (1 - p) ^ (n - m))) * hc

/-- The mean of the binomial distribution is `n p`. -/
theorem total (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), bt n p k * (n * p - k) = 0 := by
  rw [partial_sum n p (n + 1) le_rfl, Nat.choose_succ_self]
  simp

/-- The solution of exercise 1.2.6-68. -/
theorem solved : statement := by
  intro n p
  have hL : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * |(k : ℝ) - n * p| =
      ∑ k ∈ range (n + 1), bt n p k * |(k : ℝ) - n * p| := rfl
  rw [hL]
  set m := ⌈(n : ℝ) * p⌉ with hm
  have hlt : ∀ k : ℕ, (k : ℤ) < m → |(k : ℝ) - n * p| = n * p - k := by
    intro k hk
    have h : ((k : ℤ) : ℝ) < n * p := Int.lt_ceil.1 hk
    rw [Int.cast_natCast] at h
    rw [abs_of_neg (by linarith : (k : ℝ) - n * p < 0)]
    ring
  have hge : ∀ k : ℕ, m ≤ (k : ℤ) → |(k : ℝ) - n * p| = k - n * p := by
    intro k hk
    have h : (n : ℝ) * p ≤ ((k : ℤ) : ℝ) := Int.ceil_le.1 hk
    rw [Int.cast_natCast] at h
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ k - n * p)]
  have hT := total n p
  have hneg : ∀ s : Finset ℕ, ∑ k ∈ s, bt n p k * ((k : ℝ) - n * p) =
      -∑ k ∈ s, bt n p k * (n * p - k) := by
    intro s
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rcases le_or_gt m 0 with h0 | h0
  · have A : ∑ k ∈ range (n + 1), bt n p k * |(k : ℝ) - n * p| =
        ∑ k ∈ range (n + 1), bt n p k * ((k : ℝ) - n * p) :=
      sum_congr rfl (fun k _ => by rw [hge k (by omega)])
    rw [A, hneg, hT, neg_zero]
    rcases h0.lt_or_eq with h0 | h0
    · rw [binom_of_neg _ h0]
      ring
    · rw [h0]
      simp
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, m = j := ⟨m.toNat, by omega⟩
    rcases le_or_gt j (n + 1) with hjn | hjn
    · rw [← sum_range_add_sum_Ico _ (by omega : j ≤ n + 1)]
      have A : ∑ k ∈ range j, bt n p k * |(k : ℝ) - n * p| =
          ∑ k ∈ range j, bt n p k * (n * p - k) :=
        sum_congr rfl (fun k hk => by rw [hlt k (by have := mem_range.1 hk; omega)])
      have B : ∑ k ∈ Ico j (n + 1), bt n p k * |(k : ℝ) - n * p| =
          ∑ k ∈ Ico j (n + 1), bt n p k * ((k : ℝ) - n * p) :=
        sum_congr rfl (fun k hk => by rw [hge k (by have := (mem_Ico.1 hk).1; omega)])
      have hP := partial_sum n p j hjn
      rw [← sum_range_add_sum_Ico _ (by omega : j ≤ n + 1), hP] at hT
      rw [A, B, hneg, hP, hj, binom_natCast]
      have he : ((n : ℤ) + 1 - (j : ℤ)) = ((n + 1 - j : ℕ) : ℤ) := by omega
      rw [he, zpow_natCast, zpow_natCast]
      push_cast
      linear_combination (-1 : ℝ) * hT
    · have A : ∑ k ∈ range (n + 1), bt n p k * |(k : ℝ) - n * p| =
          ∑ k ∈ range (n + 1), bt n p k * (n * p - k) :=
        sum_congr rfl (fun k hk => by rw [hlt k (by have := mem_range.1 hk; omega)])
      rw [A, hT, hj, binom_natCast, Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

end TAOCP.S1_2_6.Ex68
