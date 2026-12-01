/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex34
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Solutions.S1_2_6.Ex24

/-! # Exercise 1.2.6-34: a solution

A rising power is a binomial coefficient times a factorial: `a ^ (m rising) = m! C(a + m - 1, m)`. With this, the `k`-th term of the sum is `n!` times the `k`-th term of Eq. (26) for `(r, s, t) = (x, y + n - 1 + (z - 1) n, z - 1)`. So the sum is `n! C(x + y + n - 1, n)`, which is `(x + y) ^ (n rising)`. The condition `x ≠ 0` is used only in the term with `k = 0`, where `x (x + 1) ^ (-1 rising) = x / x = 1`.
-/

namespace TAOCP.S1_2_6.Ex34

open Finset

/-- A rising power as a factorial times a binomial coefficient. -/
theorem risingPow_eq_binom (a : ℝ) (m : ℕ) :
    risingPow a m = (m.factorial : ℝ) * binom (a + m - 1) (m : ℤ) := by
  rw [binom_eq_fallingPow_div, fallingPow_eq_risingPow]
  have e : a + m - 1 - m + 1 = a := by ring
  rw [e]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The solution of exercise 1.2.6-34. -/
theorem solved : statement := by
  intro x y z n hx
  have h26 := Ex24.solved x (y + n - 1 + (z - 1) * n) (z - 1) n
  have e26 : x + (y + n - 1 + (z - 1) * n) - (z - 1) * ((n : ℤ) : ℝ) = (x + y) + n - 1 := by
    push_cast; ring
  rw [e26] at h26
  have f1 : Ex24.rothe x (y + n - 1 + (z - 1) * n) (z - 1) n = ∑ k ∈ range (n + 1),
      Ex24.term x (z - 1) k * binom (y + k * z + ((n - k : ℕ) : ℝ) - 1) ((n - k : ℕ) : ℤ) := by
    unfold Ex24.rothe
    rw [finsum_int_eq_sum_range _ n]
    · refine sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have e : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
      have e2 : y + n - 1 + (z - 1) * n - (z - 1) * (((n : ℤ) : ℝ) - ((k : ℤ) : ℝ)) =
          y + k * z + ((n - k : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hk']; push_cast; ring
      rw [e, e2]
    · intro k hk
      rw [Ex24.term_of_neg x (z - 1) hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by omega), mul_zero]
  rw [risingPow_eq_binom (x + y) n, ← h26, f1, mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (Nat.choose n i : ℝ) * x *
      risingPowInt (x - i * z + 1) ((i : ℤ) - 1) * risingPow (y + i * z) j)]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [risingPow_eq_binom (y + k * z) (n - k)]
  rcases k with _ | i
  · have e1 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
    rw [e1, risingPowInt_neg]
    have e2 : fallingPow (x - ((0 : ℕ) : ℝ) * z + 1 - 1) 1 = x := by simp [fallingPow]
    have e3 : Ex24.term x (z - 1) ((0 : ℕ) : ℤ) = 1 := by simp [Ex24.term]
    rw [e2, e3]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    rw [mul_inv_cancel₀ hx, one_mul]
  · have e1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
    rw [Ex24.term, if_neg (by omega), e1, risingPowInt_natCast, risingPow_eq_binom]
    have e3 : x - (z - 1) * (((i + 1 : ℕ) : ℤ) : ℝ) - 1 = x - ((i + 1 : ℕ) : ℝ) * z + 1 + (i : ℝ) - 1 := by
      push_cast; ring
    rw [e3]
    have h := Nat.choose_mul_factorial_mul_factorial hk'
    rw [Nat.factorial_succ] at h
    have hfac : (n.choose (i + 1) : ℝ) * (((i : ℝ) + 1) * (i.factorial : ℝ)) *
        ((n - (i + 1)).factorial : ℝ) = n.factorial := by exact_mod_cast h
    have hu : ((i : ℝ) + 1) * ((i : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [← hfac]
    push_cast
    linear_combination
      ((n.choose (i + 1) : ℝ) * (i.factorial : ℝ) * ((n - (i + 1)).factorial : ℝ) * x *
        binom (x - ((i : ℝ) + 1) * z + 1 + (i : ℝ) - 1) (i : ℤ) *
        binom (y + ((i : ℝ) + 1) * z + ((n - (i + 1) : ℕ) : ℝ) - 1) ((n - (i + 1) : ℕ) : ℤ)) * hu

end TAOCP.S1_2_6.Ex34
