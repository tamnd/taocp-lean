/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex30
import TAOCP.Solutions.S1_2_6.Ex24

/-! # Exercise 1.2.6-30: a solution

Let `N = n - m`. By symmetry and by negating the upper index, `C(n + k, m + 2 k) = (-1) ^ (N - k) C(-m - 2 k - 1, N - k)`, and `C(2 k, k) / (k + 1) = C(2 k + 1, k) / (2 k + 1)`, the factor of Eq. (26) for `r = 1` and `t = -2`. So the sum is `(-1) ^ N` times the left side of Eq. (26) for `(r, s, t, n) = (1, m - 2 n - 1, -2, N)`, which is `(-1) ^ N C(-m, N) = C(n - 1, N)`.
-/

namespace TAOCP.S1_2_6.Ex30

/-- `C(2 k, k) / (k + 1)` is the factor `term 1 (-2) k` of Eq. (26). -/
theorem central (j : ℕ) :
    binom (((2 * (j : ℤ) : ℤ)) : ℝ) (j : ℤ) / ((j : ℝ) + 1) = Ex24.term 1 (-2) j := by
  have e : (((2 * (j : ℤ) : ℤ)) : ℝ) = ((2 * j : ℕ) : ℝ) := by push_cast; ring
  rw [e, binom_natCast]
  rcases j with _ | i
  · simp [Ex24.term]
  · rw [Ex24.term, if_neg (by omega)]
    have e2 : (1 : ℝ) - -2 * (((i + 1 : ℕ) : ℤ) : ℝ) - 1 = ((2 * (i + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have e3 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
    rw [e2, e3, binom_natCast]
    have h := Nat.choose_succ_right_eq (2 * (i + 1)) i
    have h' : ((2 * (i + 1)).choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        ((2 * (i + 1)).choose i : ℝ) * ((i : ℝ) + 2) := by
      have e4 : 2 * (i + 1) - i = i + 2 := by omega
      rw [e4] at h
      exact_mod_cast h
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((i + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast at h2 ⊢
    field_simp
    linear_combination h'

/-- The `k`-th term of the sum is `(-1) ^ (n - m)` times the `k`-th term of Eq. (26). -/
theorem term_eq (m : ℤ) (n : ℕ) (k : ℤ) :
    binom ((n : ℝ) + k) (m + 2 * k) * binom ((2 * k : ℤ) : ℝ) k * ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (-1 : ℝ) ^ ((n : ℤ) - m) * (Ex24.term 1 (-2) k *
        binom ((m : ℝ) - 2 * n - 1 - -2 * ((((n : ℤ) - m : ℤ) : ℝ) - k)) (((n : ℤ) - m) - k)) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binom_of_neg (((2 * k : ℤ)) : ℝ) hk, Ex24.term_of_neg 1 (-2) hk]
    simp
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hc := central j
    have e1 : (n : ℝ) + ((j : ℤ) : ℝ) = ((n + j : ℕ) : ℝ) := by push_cast; ring
    rw [e1, eq6 (n + j) (m + 2 * (j : ℤ))]
    have e2 : ((n + j : ℕ) : ℤ) - (m + 2 * (j : ℤ)) = ((n : ℤ) - m) - j := by push_cast; ring
    rw [e2, eq17 ((n + j : ℕ) : ℝ) (((n : ℤ) - m) - j)]
    have e3 : ((((n : ℤ) - m - j : ℤ)) : ℝ) - ((n + j : ℕ) : ℝ) - 1 =
        (m : ℝ) - 2 * n - 1 - -2 * ((((n : ℤ) - m : ℤ) : ℝ) - ((j : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e3, ← hc]
    have hs : (-1 : ℝ) ^ ((n : ℤ) - m - j) * (-1 : ℝ) ^ (j : ℤ) = (-1 : ℝ) ^ ((n : ℤ) - m) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      congr 1
      ring
    rw [← hs]
    push_cast
    ring

/-- The solution of exercise 1.2.6-30. -/
theorem solved : statement := by
  intro m n
  set N : ℤ := (n : ℤ) - m with hN
  rw [finsum_congr (term_eq m n), ← hN, ← mul_finsum]
  have h26 := Ex24.solved 1 ((m : ℝ) - 2 * n - 1) (-2) N
  unfold Ex24.rothe at h26
  rw [h26]
  have e : (1 : ℝ) + ((m : ℝ) - 2 * n - 1) - -2 * (N : ℝ) = -(m : ℝ) := by
    rw [hN]; push_cast; ring
  rw [e, eq17 (-(m : ℝ)) N, answer, ← hN]
  have e2 : (N : ℝ) - -(m : ℝ) - 1 = (n : ℝ) - 1 := by rw [hN]; push_cast; ring
  rw [e2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  have hev : Even (N + N) := ⟨N, rfl⟩
  rw [hev.neg_one_zpow, one_mul]

end TAOCP.S1_2_6.Ex30
