/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex22
import TAOCP.Solutions.S1_2_6.Basic

/-! # Exercise 1.2.6-22: a solution

For `n = N + 1 ≥ 1` the `k`-th term of the sum is `r / (N + 1)` times `(-1) ^ (N + 1 - k) C(N + 1, k)` times `C(r - 1 - t k, N)`, and the last factor is a polynomial of degree `N` in `k`. So the sum is zero by Eq. (34), in the form of an `N + 1`-st forward difference.
-/

namespace TAOCP.S1_2_6.Ex22

open Polynomial

/-- The factor `term r t k` is zero for `k < 0`. -/
theorem term_of_neg (r t : ℝ) {k : ℤ} (hk : k < 0) : term r t k = 0 := by
  rw [term, if_neg (by omega), binom_of_neg _ (by omega : k - 1 < 0), mul_zero]

/-- Eq. (34) with a polynomial of degree less than `n`: the alternating sum is zero. -/
theorem alt_sum_poly (P : ℝ[X]) (n : ℕ) (h : P.natDegree < n) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - k) * n.choose k) * P.eval (k : ℝ) = 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) P.eval n 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h, Pi.zero_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [zsmul_eq_mul]

/-- The `k`-th term of the sum for `n = N + 1`. -/
theorem key (r t : ℝ) (N k : ℕ) (hk : k ≤ N + 1) :
    term r t k * binom ((N : ℝ) - r + t * k) ((N + 1 - k : ℕ) : ℤ) =
      r / (N + 1) * ((-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℕ)) * binom (r - 1 - t * k) N := by
  rcases k with _ | j
  · have h17 := eq17 ((N : ℝ) - r) ((N + 1 : ℕ) : ℤ)
    have e : (((N + 1 : ℕ) : ℤ) : ℝ) - ((N : ℝ) - r) - 1 = r := by push_cast; ring
    rw [e] at h17
    have h7 := eq7 r (k := ((N + 1 : ℕ) : ℤ)) (by omega)
    have e2 : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
    rw [e2] at h7
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Nat.sub_zero, Nat.choose_zero_right]
    rw [term, if_pos rfl, h17, h7, zpow_natCast]
    push_cast
    ring
  · have hj : j ≤ N := by omega
    have ht : term r t ((j + 1 : ℕ) : ℤ) = r / ((j : ℝ) + 1) * binom (r - t * ((j : ℝ) + 1) - 1) (j : ℤ) := by
      rw [term, if_neg (by omega)]
      push_cast
      ring_nf
    have hN : N + 1 - (j + 1) = N - j := by omega
    rw [ht, hN]
    have h17 := eq17 ((N : ℝ) - r + t * ((j + 1 : ℕ) : ℝ)) ((N - j : ℕ) : ℤ)
    have e : (((N - j : ℕ) : ℤ) : ℝ) - ((N : ℝ) - r + t * ((j + 1 : ℕ) : ℝ)) - 1 =
        (r - t * ((j : ℝ) + 1) - 1) - (j : ℝ) := by push_cast [Nat.cast_sub hj]; ring
    rw [e] at h17
    rw [h17]
    have h20 := eq20 (r - t * ((j : ℝ) + 1) - 1) (N : ℤ) (j : ℤ)
    have e3 : (N : ℤ) - j = ((N - j : ℕ) : ℤ) := by omega
    simp only [Int.cast_natCast] at h20
    rw [e3] at h20
    have hc : ((N + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = ((N : ℝ) + 1) * (N.choose j : ℝ) := by
      have := Nat.add_one_mul_choose_eq N j
      exact_mod_cast this.symm
    have hb : binom ((N : ℝ)) (j : ℤ) = (N.choose j : ℝ) := binom_natCast N j
    rw [hb] at h20
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have e4 : r - 1 - t * ((j + 1 : ℕ) : ℝ) = r - t * ((j : ℝ) + 1) - 1 := by push_cast; ring
    have hu : ((j : ℝ) + 1) * ((j : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hj1
    have hv : ((N : ℝ) + 1) * ((N : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hN1
    rw [e4, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination
      (-(r * (-1 : ℝ) ^ (N - j) * ((j : ℝ) + 1)⁻¹)) * h20 +
      (-(r * (-1 : ℝ) ^ (N - j) * ((j : ℝ) + 1)⁻¹ * ((N : ℝ) + 1)⁻¹ *
        binom (r - t * ((j : ℝ) + 1) - 1) (N : ℤ))) * hc +
      (-(r * (-1 : ℝ) ^ (N - j) * ((j : ℝ) + 1)⁻¹ * binom (r - t * ((j : ℝ) + 1) - 1) (N : ℤ) *
        (N.choose j : ℝ))) * hv +
      (r * (-1 : ℝ) ^ (N - j) * ((N : ℝ) + 1)⁻¹ * ((N + 1).choose (j + 1) : ℝ) *
        binom (r - t * ((j : ℝ) + 1) - 1) (N : ℤ)) * hu

/-- The solution of exercise 1.2.6-22. -/
theorem solved : statement := by
  intro r t n
  have hR : r + ((n : ℝ) - 1 - r + n * t) - t * n = (n : ℝ) - 1 := by ring
  rw [hR]
  unfold rothe
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [binom_of_neg _ hn]
    refine finsum_eq_zero_of_forall_eq_zero (fun k => ?_)
    by_cases hk : k < 0
    · rw [term_of_neg r t hk, zero_mul]
    · rw [binom_of_neg _ (by omega : n - k < 0), mul_zero]
  · rw [finsum_eq_single _ 0 (fun k hk => ?_)]
    · simp [term, binom_zero_right]
    · rcases lt_or_gt_of_ne hk with h | h
      · rw [term_of_neg r t h, zero_mul]
      · rw [binom_of_neg _ (by omega : (0 : ℤ) - k < 0), mul_zero]
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = ((N + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hR0 : ((((N + 1 : ℕ) : ℤ) : ℝ) - 1) = ((N : ℕ) : ℝ) := by push_cast; ring
    rw [hR0, binom_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    have hdeg : ((descPochhammer ℝ N).comp (C (r - 1) - C t * X)).natDegree < N + 1 := by
      refine lt_of_le_of_lt natDegree_comp_le ?_
      rw [descPochhammer_natDegree]
      have : (C (r - 1) - C t * X : ℝ[X]).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_C, zero_le, max_le_iff, true_and]
        exact (natDegree_C_mul_le t X).trans natDegree_X_le
      calc N * (C (r - 1) - C t * X : ℝ[X]).natDegree ≤ N * 1 := Nat.mul_le_mul_left N this
        _ < N + 1 := by omega
    rw [finsum_int_eq_sum_range _ (N + 1)]
    · calc _ = ∑ k ∈ Finset.range (N + 1 + 1), r / ((N : ℝ) + 1) / (N.factorial : ℝ) *
            (((-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℕ)) *
              ((descPochhammer ℝ N).comp (C (r - 1) - C t * X)).eval (k : ℝ)) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk' : k ≤ N + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            have e : (N : ℝ) - r + (((N + 1 : ℕ) : ℤ) : ℝ) * t -
                t * ((((N + 1 : ℕ) : ℤ) : ℝ) - ((k : ℤ) : ℝ)) = (N : ℝ) - r + t * k := by
              push_cast; ring
            have e2 : ((N + 1 : ℕ) : ℤ) - (k : ℤ) = ((N + 1 - k : ℕ) : ℤ) := by omega
            rw [e, e2, key r t N k hk', binom_natCast_right]
            simp only [eval_comp, eval_sub, eval_C, eval_mul, eval_X]
            ring
        _ = 0 := by
            rw [← Finset.mul_sum]
            have := alt_sum_poly _ (N + 1) hdeg
            rw [this, mul_zero]
    · intro k hk
      rw [term_of_neg r t hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by push_cast at hk ⊢; omega), mul_zero]

end TAOCP.S1_2_6.Ex22
