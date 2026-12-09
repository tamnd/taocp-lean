/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex4

/-! # Exercise 4.7-4: a solution -/

namespace TAOCP.S4_7.Ex4

open Finset PowerSeries

/-- The coefficient of `zⁿ` in `W' V`, when `V₀ = 1`, split as `(n + 1) Wₙ₊₁` plus the terms
with `k = 1, …, n` in Knuth's sum. -/
theorem coeff_derivative_mul {K : Type*} [Field K] (W V : K⟦X⟧) (hV0 : coeff 0 V = 1)
    (n : ℕ) : coeff n (d⁄dX W * V) =
      (n + 1) * coeff (n + 1) W +
        ∑ p ∈ antidiagonal n, (p.1 : K) * coeff p.1 W * coeff (p.2 + 1) V := by
  rw [coeff_mul]
  simp only [coeff_derivative]
  have h1 := Finset.Nat.sum_antidiagonal_succ (n := n)
    (f := fun p => (p.1 : K) * coeff p.1 W * coeff p.2 V)
  have h2 := Finset.Nat.sum_antidiagonal_succ' (n := n)
    (f := fun p => (p.1 : K) * coeff p.1 W * coeff p.2 V)
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, hV0, mul_one]
    at h1 h2
  rw [← h2, h1]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The solution of exercise 4.7-4. -/
theorem solved : statement := by
  intro K _ _ V
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · dsimp only
    have hV' : MvPowerSeries.constantCoeff (V : K⟦X⟧) = 0 := hV
    have hs : HasSubst V := HasSubst.of_constantCoeff_zero' hV
    refine ⟨?_, fun n => ?_⟩
    · rw [coeff_zero_eq_constantCoeff_apply]
      exact (constantCoeff_subst_of_constantCoeff_zero hV' (exp K)).trans
        (by simp [constantCoeff_exp])
    · have d : d⁄dX ((exp K).subst V) = (exp K).subst V * d⁄dX V := by
        rw [derivative_subst hs, derivative_exp]
      have e := congrArg (coeff n) d
      rw [coeff_derivative, coeff_mul] at e
      simp only [coeff_derivative] at e
      exact (mul_comm _ _).trans (e.trans (Finset.sum_congr rfl fun p _ => by ring))
  · dsimp only
    have hs : HasSubst (V - 1) := HasSubst.of_constantCoeff_zero' (by simp [hV])
    refine ⟨by rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_logOf hV,
      fun n => ?_⟩
    have one : (1 : K⟦X⟧).subst (V - 1) = 1 := by
      rw [← coe_substAlgHom hs, map_one]
    have k := congrArg (subst (V - 1)) (derivative_log_mul_one_add_X (A := K))
    rw [subst_mul hs, subst_add hs, subst_X hs, one, add_sub_cancel] at k
    have hd : d⁄dX (logOf V) * V = d⁄dX V := by
      rw [logOf_eq, derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero]
      linear_combination (d⁄dX V) * k
    have e := congrArg (coeff n) hd
    rw [coeff_derivative_mul _ _ (by rwa [coeff_zero_eq_constantCoeff_apply]),
      coeff_derivative] at e
    linear_combination e

end TAOCP.S4_7.Ex4
