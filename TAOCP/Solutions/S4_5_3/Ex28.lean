/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_3.Ex28

/-! # Exercise 4.5.3-28: a solution -/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TAOCP.S4_5_3.Ex28

/-- The solution of exercise 4.5.3-28. -/
theorem solved : statement := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have h := DFunLike.congr_fun moebius_mul_coe_zeta n
    rw [coe_mul_zeta_apply] at h
    rw [h]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [hn1]
  · intro n _
    exact ⟨vonMangoldt_sum.symm, (Nat.sum_totient n).symm⟩
  · intro n hn
    have hL := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun n => Λ n)
      (g := fun n => Real.log n)).1 (fun n _ => vonMangoldt_sum) n hn
    have hP := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (Nat.totient n : ℤ))
      (g := fun n => (n : ℤ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
    simp only [Int.cast_id] at hP
    refine ⟨?_, ?_⟩
    · rw [← hL, Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * Real.log b)]
    · rw [← hP, Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℤ) * b)]

end TAOCP.S4_5_3.Ex28
