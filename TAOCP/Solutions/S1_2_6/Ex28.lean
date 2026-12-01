/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex28
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Solutions.S1_2_6.Ex24

/-! # Exercise 1.2.6-28: a solution

Write `C(r + t k, k) = C(r + t k, k) r / (r + t k) + t C(r + t k - 1, k - 1)`. The first part gives a sum of the form of Eq. (26) with `-t` in place of `t`, whose value is `C(r + s, n)`. The second part is `t` times the left side for `(r + t - 1, s - t, n - 1)`. So the left side `f(r, s, n)` satisfies `f(r, s, n) = C(r + s, n) + t f(r + t - 1, s - t, n - 1)`, and the right side satisfies the same rule. Induction on `n` ends the proof.
-/

namespace TAOCP.S1_2_6.Ex28

open Finset

/-- The left side of the identity. -/
noncomputable def lhs (r s t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), binom (r + t * k) (k : ℤ) * binom (s - t * k) ((n : ℤ) - k)

/-- `C(r + t k, k)` split into the factor of Eq. (26) and `t C(r + t k - 1, k - 1)`. -/
theorem split (r t : ℝ) (k : ℕ) :
    binom (r + t * k) (k : ℤ) = Ex24.term r (-t) k + t * binom (r + t * k - 1) ((k : ℤ) - 1) := by
  rcases k with _ | i
  · simp only [Ex24.term]
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub, binom_of_neg _ (show (-1 : ℤ) < 0 by norm_num)]
    simp [binom_zero_right]
  · have h7 := eq7 (r + t * ((i + 1 : ℕ) : ℝ)) (k := ((i + 1 : ℕ) : ℤ)) (by omega)
    rw [h7, Ex24.term, if_neg (by omega)]
    have e : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
    rw [e]
    push_cast
    have e2 : r - -t * ((i : ℝ) + 1) - 1 = r + t * ((i : ℝ) + 1) - 1 := by ring
    rw [e2]
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- The recurrence of the left side. -/
theorem step (r s t : ℝ) (n : ℕ) :
    lhs r s t (n + 1) = binom (r + s) ((n + 1 : ℕ) : ℤ) + t * lhs (r + t - 1) (s - t) t n := by
  have h26 := Ex24.solved r (s - t * ((n + 1 : ℕ) : ℝ)) (-t) ((n + 1 : ℕ) : ℤ)
  have e26 : r + (s - t * ((n + 1 : ℕ) : ℝ)) - -t * (((n + 1 : ℕ) : ℤ) : ℝ) = r + s := by
    push_cast; ring
  rw [e26] at h26
  have f1 : Ex24.rothe r (s - t * ((n + 1 : ℕ) : ℝ)) (-t) ((n + 1 : ℕ) : ℤ) =
      ∑ k ∈ range (n + 1 + 1), Ex24.term r (-t) k * binom (s - t * k) (((n + 1 : ℕ) : ℤ) - k) := by
    unfold Ex24.rothe
    rw [finsum_int_eq_sum_range _ (n + 1)]
    · refine sum_congr rfl (fun k _ => ?_)
      congr 2
      push_cast
      ring
    · intro k hk
      rw [Ex24.term_of_neg r (-t) hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by omega), mul_zero]
  unfold lhs
  calc ∑ k ∈ range (n + 1 + 1), binom (r + t * k) (k : ℤ) * binom (s - t * k) (((n + 1 : ℕ) : ℤ) - k)
      = ∑ k ∈ range (n + 1 + 1), Ex24.term r (-t) k * binom (s - t * k) (((n + 1 : ℕ) : ℤ) - k) +
          t * ∑ k ∈ range (n + 1 + 1), binom (r + t * k - 1) ((k : ℤ) - 1) *
            binom (s - t * k) (((n + 1 : ℕ) : ℤ) - k) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun k _ => ?_)
        rw [split]
        ring
    _ = binom (r + s) ((n + 1 : ℕ) : ℤ) + t * ∑ k ∈ range (n + 1),
          binom (r + t - 1 + t * k) (k : ℤ) * binom (s - t - t * k) ((n : ℤ) - k) := by
        rw [← f1, h26, sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub,
          binom_of_neg _ (show (-1 : ℤ) < 0 by omega), zero_mul]
        congr 2
        refine sum_congr rfl (fun k _ => ?_)
        have e1 : r + t * ((k + 1 : ℕ) : ℝ) - 1 = r + t - 1 + t * k := by push_cast; ring
        have e2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        have e3 : s - t * ((k + 1 : ℕ) : ℝ) = s - t - t * k := by push_cast; ring
        have e4 : ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - k := by push_cast; ring
        rw [e1, e2, e3, e4]

/-- The solution of exercise 1.2.6-28. -/
theorem solved : statement := by
  intro r s t n
  induction n generalizing r s with
  | zero => simp [binom_zero_right]
  | succ n ih =>
    have := step r s t n
    unfold lhs at this
    rw [this, ih, sum_range_succ' _ (n + 1), mul_sum]
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
    rw [add_comm (binom (r + s) _)]
    congr 1
    refine sum_congr rfl (fun k _ => ?_)
    have e : ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - k := by push_cast; ring
    have e' : r + s - ((k + 1 : ℕ) : ℝ) = r + t - 1 + (s - t) - k := by push_cast; ring
    rw [e, e', pow_succ]
    ring

end TAOCP.S1_2_6.Ex28
