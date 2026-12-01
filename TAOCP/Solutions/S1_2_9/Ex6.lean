/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex6

/-! # Exercise 1.2.9-6: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex6

/-- The solution of exercise 1.2.9-6. -/
theorem solved : statement := by
  have hL0 : coeff 0 lnInvOneSub = 0 := by rw [eq17]; simp
  have hLk : ∀ k : ℕ, k ≠ 0 → coeff k lnInvOneSub = 1 / (k : ℚ) := fun k hk => by
    rw [eq17]; simp [hk]
  have h1 : ∀ n : ℕ, ∑ k ∈ Finset.Ioo 0 n, 1 / ((k : ℚ) * ((n : ℚ) - k)) =
      coeff n (lnInvOneSub ^ 2) := by
    intro n
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc ∑ k ∈ Finset.Ioo 0 n, 1 / ((k : ℚ) * ((n : ℚ) - k))
        = ∑ k ∈ Finset.Ioo 0 n, coeff k lnInvOneSub * coeff (n - k) lnInvOneSub := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Ioo] at hk
          rw [hLk k (by omega), hLk (n - k) (by omega), Nat.cast_sub hk.2.le]
          field_simp
      _ = ∑ k ∈ Finset.range (n + 1), coeff k lnInvOneSub * coeff (n - k) lnInvOneSub := by
          refine Finset.sum_subset (fun k hk => ?_) (fun k hk hk' => ?_)
          · rw [Finset.mem_Ioo] at hk
            rw [Finset.mem_range]; omega
          · rw [Finset.mem_range] at hk
            rw [Finset.mem_Ioo] at hk'
            by_cases h0 : k = 0
            · subst h0; simp [hL0]
            · have : k = n := by omega
              subst this; simp [hL0]
  refine ⟨?_, ?_⟩
  · refine PowerSeries.ext fun n => ?_
    rw [coeff_ogf, h1, answer]
  · intro n
    rw [h1 (n + 1)]
    have hd : coeff n (d⁄dX (lnInvOneSub ^ 2)) = 2 * harmonic n := by
      have hder : d⁄dX (lnInvOneSub ^ 2) =
          C (2 : ℚ) * (lnInvOneSub * ogf (fun _ : ℕ => (1 : ℚ))) := by
        rw [sq, Derivation.leibniz, derivative_lnInvOneSub, smul_eq_mul]
        have h2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
        rw [h2]
        ring
      rw [hder, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_ogf, mul_one]
      rw [Finset.sum_range_succ', hL0, add_zero, harmonic]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hLk (k + 1) (by omega)]
      push_cast
      simp
    rw [coeff_derivative] at hd
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    linarith

end TAOCP.S1_2_9.Ex6
