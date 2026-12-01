/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex27
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Solutions.S1_2_6.Ex24

/-! # Exercise 1.2.6-27: a solution

Part (b) is Eq. (26), proved in exercise 24. For part (a) we use `A_j(x, t) = C(x - t j, j) + t C(x - t j - 1, j - 1)`. With it, the sum of Example 4 splits into two sums of the form of Eq. (26), one for `(r, s, t, n)` and one for `(r, s - 1 - t, t, n - 1)`, and the two values add up to `A_n(r + s, t)` by the same rule.
-/

namespace TAOCP.S1_2_6.Ex27

/-- `A_j(x, t) = C(x - t j, j) + t C(x - t j - 1, j - 1)`. -/
theorem A_split (j : ℕ) (x t : ℝ) :
    A j x t = binom (x - t * j) (j : ℤ) + t * binom (x - t * j - 1) ((j : ℤ) - 1) := by
  rcases j with _ | i
  · simp only [A]
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_sub, binom_of_neg _ (show (-1 : ℤ) < 0 by norm_num)]
    simp [binom_zero_right]
  · have h7 := eq7 (x - t * ((i + 1 : ℕ) : ℝ)) (k := ((i + 1 : ℕ) : ℤ)) (by omega)
    rw [h7, A, if_neg (by omega)]
    have e : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
    rw [e]
    have e2 : x - ((i + 1 : ℕ) : ℝ) * t - 1 = x - t * ((i + 1 : ℕ) : ℝ) - 1 := by ring
    rw [e2]
    push_cast
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- `A k r t` is the factor `term r t k` of Eq. (26). -/
theorem A_eq_term (k : ℕ) (r t : ℝ) : A k r t = b.term r t k := by
  rcases k with _ | i
  · simp [A, b.term]
  · rw [A, b.term, if_neg (by omega), if_neg (by omega)]
    push_cast
    ring_nf

namespace a'

/-- The solution of part (a). -/
theorem solved : a.statement := by
  intro r s t n
  have h1 := Ex24.solved r s t n
  have h2 := Ex24.solved r (s - 1 - t) t ((n : ℤ) - 1)
  have f1 : Ex24.rothe r s t n = ∑ k ∈ Finset.range (n + 1),
      A k r t * binom (s - t * ((n - k : ℕ) : ℝ)) ((n - k : ℕ) : ℤ) := by
    unfold Ex24.rothe
    rw [finsum_int_eq_sum_range _ n]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
      rw [A_eq_term, e]
      push_cast [Nat.cast_sub hk']
      rfl
    · intro k hk
      rw [Ex24.term_of_neg r t hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by omega), mul_zero]
  have f2 : Ex24.rothe r (s - 1 - t) t ((n : ℤ) - 1) = ∑ k ∈ Finset.range (n + 1),
      A k r t * binom (s - t * ((n - k : ℕ) : ℝ) - 1) (((n - k : ℕ) : ℤ) - 1) := by
    unfold Ex24.rothe
    rw [finsum_int_eq_sum_range _ n]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e : (n : ℤ) - 1 - (k : ℤ) = ((n - k : ℕ) : ℤ) - 1 := by omega
      have e2 : s - 1 - t - t * ((((n : ℤ) - 1 : ℤ) : ℝ) - ((k : ℤ) : ℝ)) =
          s - t * ((n - k : ℕ) : ℝ) - 1 := by push_cast [Nat.cast_sub hk']; ring
      rw [A_eq_term, e, e2]
      rfl
    · intro k hk
      rw [Ex24.term_of_neg r t hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by omega), mul_zero]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A i r t * A j s t)]
  calc ∑ k ∈ Finset.range n.succ, A k r t * A (n - k) s t
      = Ex24.rothe r s t n + t * Ex24.rothe r (s - 1 - t) t ((n : ℤ) - 1) := by
        rw [f1, f2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [A_split (n - k) s t]
        ring
    _ = A n (r + s) t := by
        rw [h1, h2, A_split]
        have e : r + (s - 1 - t) - t * (((n : ℤ) - 1 : ℤ) : ℝ) = r + s - t * n - 1 := by
          push_cast; ring
        rw [e]
        push_cast
        ring_nf

end a'

namespace b'

/-- The solution of part (b), which is exercise 24. -/
theorem solved : b.statement := Ex24.solved

end b'

end TAOCP.S1_2_6.Ex27
