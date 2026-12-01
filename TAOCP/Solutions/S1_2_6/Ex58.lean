/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_6.Ex58

/-! # Exercise 1.2.6-58: a solution -/

namespace TAOCP.S1_2_6.Ex58

open Finset

theorem qbinom_zero (q : ℂ) (n : ℕ) : qbinom q n 0 = 1 := by
  simp [qbinom]

theorem qbinom_of_lt (q : ℂ) {n k : ℕ} (h : n < k) : qbinom q n k = 0 := by
  unfold qbinom
  exact prod_eq_zero (i := n) (mem_range.2 h) (by simp)

/-- The addition formula `C(n+1, k+1)_q = C(n, k+1)_q + C(n, k)_q q ^ (n - k)`. -/
theorem qbinom_succ_succ (q : ℂ) (n k : ℕ) (hq : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → q ^ j ≠ 1) :
    qbinom q (n + 1) (k + 1) = qbinom q n (k + 1) + qbinom q n k * q ^ (n - k) := by
  rcases lt_or_ge n k with hk | hk
  · rw [qbinom_of_lt q (by omega : n + 1 < k + 1), qbinom_of_lt q (by omega : n < k + 1),
      qbinom_of_lt q hk]
    simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    unfold qbinom
    simp only [prod_div_distrib]
    rw [prod_range_succ' (fun j => 1 - q ^ (k + d + 1 - j)), prod_range_succ (fun j => 1 - q ^ (j + 1)),
      prod_range_succ (fun j => 1 - q ^ (k + d - j))]
    have e : ∀ j ∈ range k, (1 - q ^ (k + d + 1 - (j + 1))) = 1 - q ^ (k + d - j) := by
      intro j _
      rw [Nat.add_sub_add_right]
    rw [prod_congr rfl e]
    have hF : ∏ j ∈ range k, (1 - q ^ (j + 1)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.2 (hq (j + 1) (by omega) (by have := mem_range.1 hj; omega)).symm
    have hD : (1 - q ^ (k + 1)) ≠ 0 := sub_ne_zero.2 (hq (k + 1) (by omega) (by omega)).symm
    rw [show k + d - k = d by omega, show k + d + 1 - 0 = k + d + 1 by omega]
    field_simp
    ring

/-- The solution of exercise 1.2.6-58. -/
theorem solved : statement := by
  intro q x n
  induction n with
  | zero => intro _; simp [qbinom]
  | succ n ih =>
    intro hq
    have hq' : ∀ j : ℕ, 1 ≤ j → j ≤ n → q ^ j ≠ 1 := fun j h1 h2 => hq j h1 (by omega)
    rw [prod_range_succ, ih hq', sum_range_succ' _ (n + 1)]
    have h1 : ∑ k ∈ range (n + 1), qbinom q n (k + 1) * q ^ (k + 1).choose 2 * x ^ (k + 1) +
        qbinom q n 0 * q ^ (0 : ℕ).choose 2 * x ^ 0 =
        ∑ k ∈ range (n + 1), qbinom q n k * q ^ k.choose 2 * x ^ k := by
      rw [← sum_range_succ' (fun k => qbinom q n k * q ^ k.choose 2 * x ^ k) (n + 1), sum_range_succ,
        qbinom_of_lt q (by omega : n < n + 1)]
      simp
    symm
    have h2 : ∀ k ∈ range (n + 1), qbinom q n k * q ^ (n - k) * q ^ (k + 1).choose 2 * x ^ (k + 1) =
        qbinom q n k * q ^ k.choose 2 * x ^ k * (q ^ n * x) := by
      intro k hk
      have hk' : k ≤ n := by have := mem_range.1 hk; omega
      have hc : (k + 1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      have hp : q ^ (n - k) * q ^ (k + 1).choose 2 = q ^ k.choose 2 * q ^ n := by
        rw [← pow_add, ← pow_add, hc]
        congr 1
        omega
      calc qbinom q n k * q ^ (n - k) * q ^ (k + 1).choose 2 * x ^ (k + 1)
          = qbinom q n k * (q ^ (n - k) * q ^ (k + 1).choose 2) * x ^ (k + 1) := by ring
        _ = _ := by rw [hp]; ring
    calc ∑ k ∈ range (n + 1), qbinom q (n + 1) (k + 1) * q ^ (k + 1).choose 2 * x ^ (k + 1) +
          qbinom q (n + 1) 0 * q ^ (0 : ℕ).choose 2 * x ^ 0
        = (∑ k ∈ range (n + 1), qbinom q n (k + 1) * q ^ (k + 1).choose 2 * x ^ (k + 1) +
            qbinom q n 0 * q ^ (0 : ℕ).choose 2 * x ^ 0) +
            ∑ k ∈ range (n + 1), qbinom q n k * q ^ (n - k) * q ^ (k + 1).choose 2 * x ^ (k + 1) := by
          have hs : ∀ k : ℕ, qbinom q (n + 1) (k + 1) = qbinom q n (k + 1) + qbinom q n k * q ^ (n - k) :=
            fun k => qbinom_succ_succ q n k hq
          rw [qbinom_zero, qbinom_zero]
          simp_rw [hs, add_mul, sum_add_distrib]
          ring
      _ = (∑ k ∈ range (n + 1), qbinom q n k * q ^ k.choose 2 * x ^ k) * (1 + q ^ n * x) := by
          rw [h1, sum_congr rfl h2, ← sum_mul]
          ring

end TAOCP.S1_2_6.Ex58
