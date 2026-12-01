/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex31
import TAOCP.Solutions.S1_2_6.Basic

/-! # Exercise 1.2.6-31: a solution

Let `a = m - r + s` and `b = n + r - s`, so `a + b = m + n`. Expand `C(r + k, m + n)` by Vandermonde's convolution as `∑ C(k, j) C(r, m + n - j)`, and use `C(a, k) C(k, j) = C(a, j) C(a - j, k - j)`. Then the sum over `k` is a Vandermonde sum again, with value `C(m + n - j, n - j)`. If `m < 0`, this is zero for every `j` in range. If `m ≥ 0`, then `C(r, m + n - j) C(m + n - j, n - j) = C(r, m) C(r - m, n - j)`, and a last convolution gives `C(r, m) C(a + r - m, n) = C(r, m) C(s, n)`.
-/

namespace TAOCP.S1_2_6.Ex31

open Finset

/-- Vandermonde's convolution with a shifted lower index. -/
theorem vand_shift (x y : ℝ) (n j : ℕ) :
    ∑ k ∈ range (n + 1), binom x ((k : ℤ) - j) * binom y ((n : ℤ) - k) =
      binom (x + y) ((n : ℤ) - j) := by
  rcases lt_or_ge n j with h | h
  · rw [binom_of_neg _ (by omega)]
    refine sum_eq_zero (fun k hk => ?_)
    have hk' := mem_range.1 hk
    rw [binom_of_neg _ (by omega), zero_mul]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j + p + 1 = j + (p + 1) by ring, sum_range_add]
    rw [sum_eq_zero (fun k hk => by
      have hk' := mem_range.1 hk
      rw [binom_of_neg _ (by omega), zero_mul]), zero_add]
    have e := eq21 x y p
    have e1 : ((j + p : ℕ) : ℤ) - j = (p : ℤ) := by push_cast; ring
    rw [e1, ← e]
    refine sum_congr rfl (fun i _ => ?_)
    have e2 : ((j + i : ℕ) : ℤ) - j = (i : ℤ) := by push_cast; ring
    have e3 : ((j + p : ℕ) : ℤ) - ((j + i : ℕ) : ℤ) = (p : ℤ) - i := by push_cast; ring
    rw [e2, e3]

/-- Vandermonde's convolution where the terms past `n` vanish. -/
theorem vand_pad (x y : ℝ) (n q : ℕ) :
    ∑ j ∈ range (n + q + 1), binom x (j : ℤ) * binom y ((n : ℤ) - j) = binom (x + y) n := by
  rw [show n + q + 1 = n + 1 + q by ring, sum_range_add, eq21]
  rw [sum_eq_zero (fun i _ => by rw [binom_of_neg y (by push_cast; omega), mul_zero]), add_zero]

/-- The core of the proof, for natural `n` and `N = m + n`. -/
theorem core (r s : ℝ) (m : ℤ) (n N : ℕ) (hN : (N : ℤ) = m + n) :
    ∑ k ∈ range (n + 1), binom ((m : ℝ) - r + s) (k : ℤ) * binom ((n : ℝ) + r - s) ((n : ℤ) - k) *
        binom (r + k) (N : ℤ) =
      binom r m * binom s n := by
  set a : ℝ := (m : ℝ) - r + s with ha
  set b : ℝ := (n : ℝ) + r - s with hb
  have hab : a + b = (N : ℝ) := by
    rw [ha, hb]
    have : ((N : ℤ) : ℝ) = (m : ℝ) + n := by rw [hN]; push_cast; ring
    push_cast at this
    rw [this]; ring
  -- expand `C(r + k, N)` and swap the sums
  have step1 : ∀ k : ℕ, binom (r + k) (N : ℤ) =
      ∑ j ∈ range (N + 1), binom (k : ℝ) (j : ℤ) * binom r ((N : ℤ) - j) := by
    intro k
    rw [eq21, add_comm]
  have step2 : ∀ k j : ℕ, binom a (k : ℤ) * binom (k : ℝ) (j : ℤ) =
      binom a j * binom (a - j) ((k : ℤ) - j) := by
    intro k j
    have := eq20 a (k : ℤ) (j : ℤ)
    simp only [Int.cast_natCast] at this
    exact this
  calc ∑ k ∈ range (n + 1), binom a (k : ℤ) * binom b ((n : ℤ) - k) * binom (r + k) (N : ℤ)
      = ∑ j ∈ range (N + 1), binom r ((N : ℤ) - j) * binom a j *
          ∑ k ∈ range (n + 1), binom (a - j) ((k : ℤ) - j) * binom b ((n : ℤ) - k) := by
        simp_rw [step1, mul_sum]
        rw [sum_comm (s := range (n + 1))]
        refine sum_congr rfl (fun j _ => ?_)
        refine sum_congr rfl (fun k _ => ?_)
        have := step2 k j
        linear_combination (binom b ((n : ℤ) - k) * binom r ((N : ℤ) - j)) * this
    _ = ∑ j ∈ range (N + 1), binom r ((N : ℤ) - j) * binom a j *
          binom ((N - j : ℕ) : ℝ) ((n : ℤ) - j) := by
        refine sum_congr rfl (fun j hj => ?_)
        have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [vand_shift]
        congr 2
        rw [Nat.cast_sub hj', ← hab]
        ring
    _ = binom r m * binom s n := by
        rcases lt_or_ge m 0 with hm | hm
        · rw [binom_of_neg r hm, zero_mul]
          refine sum_eq_zero (fun j hj => ?_)
          have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
          have e : (n : ℤ) - j = ((n - j : ℕ) : ℤ) := by omega
          rw [e, binom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
          have hN' : N = n + m' := by omega
          have hterm : ∀ j ∈ range (N + 1), binom r ((N : ℤ) - j) * binom a j *
              binom ((N - j : ℕ) : ℝ) ((n : ℤ) - j) =
                binom r (m' : ℤ) * (binom a j * binom (r - m') ((n : ℤ) - j)) := by
            intro j hj
            have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
            rw [eq6 (N - j) ((n : ℤ) - j)]
            have e : (((N - j : ℕ) : ℤ)) - ((n : ℤ) - j) = (m' : ℤ) := by omega
            rw [e]
            have h20 := eq20 r ((N - j : ℕ) : ℤ) (m' : ℤ)
            have e2 : ((N - j : ℕ) : ℤ) - (m' : ℤ) = (n : ℤ) - j := by omega
            rw [e2] at h20
            have e3 : ((N : ℤ) - j) = ((N - j : ℕ) : ℤ) := by omega
            rw [e3]
            simp only [Int.cast_natCast] at h20
            linear_combination (binom a j) * h20
          rw [sum_congr rfl hterm, ← mul_sum, hN', vand_pad]
          congr 2
          rw [ha]
          push_cast
          ring

/-- The solution of exercise 1.2.6-31. -/
theorem solved : statement := by
  intro r s m n
  rw [answer]
  rcases lt_or_ge n 0 with hn | hn
  · rw [binom_of_neg s hn, mul_zero]
    refine finsum_eq_zero_of_forall_eq_zero (fun k => ?_)
    rcases lt_or_ge k 0 with hk | hk
    · rw [binom_of_neg _ hk, zero_mul, zero_mul]
    · rw [binom_of_neg _ (by omega : n - k < 0), mul_zero, zero_mul]
  obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [finsum_int_eq_sum_range _ n']
  rotate_left
  · intro k hk
    rw [binom_of_neg _ hk, zero_mul, zero_mul]
  · intro k hk
    rw [binom_of_neg _ (by omega : (n' : ℤ) - k < 0), mul_zero, zero_mul]
  rcases lt_or_ge (m + n') 0 with hN | hN
  · rw [binom_of_neg r (by omega : m < 0), zero_mul]
    refine sum_eq_zero (fun k _ => ?_)
    rw [binom_of_neg _ hN, mul_zero]
  · obtain ⟨N, hN'⟩ := Int.eq_ofNat_of_zero_le hN
    rw [hN']
    have := core r s m n' N hN'.symm
    push_cast at this ⊢
    exact this

end TAOCP.S1_2_6.Ex31
