/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_7.Ex2

/-! # Exercise 4.7-2: a solution -/

namespace TAOCP.S4_7.Ex2

open Finset PowerSeries

/-- The solution of exercise 4.7-2. -/
theorem solved : statement := by
  intro U V hV v0 W W'
  have hc : ∀ (n : ℕ) (φ : ℤ⟦X⟧),
      coeff n (map (Int.castRingHom ℚ) φ) = ((coeff n φ : ℤ) : ℚ) := fun n φ => by
    simp [coeff_map]
  have hv0 : ((coeff 0 V : ℤ) : ℚ) = v0 := by
    simp only [v0, coeff_zero_eq_constantCoeff_apply]
  have hVq : constantCoeff (map (Int.castRingHom ℚ) V) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_eq_constantCoeff_apply]
    exact_mod_cast hV
  have hWV : W * map (Int.castRingHom ℚ) V = map (Int.castRingHom ℚ) U := by
    simp only [W]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hVq, mul_one]
  have p1 : W' 0 = ((coeff 0 U : ℤ) : ℚ) := by
    have e := congrArg (coeff 0) hWV
    simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hc] at e
    simp only [W']
    rw [← e, hv0]
    ring
  have p2 : ∀ n, W' (n + 1) = v0 ^ (n + 1) * ((coeff (n + 1) U : ℤ) : ℚ) -
      ∑ p ∈ antidiagonal n, v0 ^ p.2 * ((coeff (p.2 + 1) V : ℤ) : ℚ) * W' p.1 := by
    intro n
    have e := congrArg (coeff (n + 1)) hWV
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ'] at e
    simp only [hc, hv0] at e
    have e2 : coeff (n + 1) W * v0 = ((coeff (n + 1) U : ℤ) : ℚ) -
        ∑ p ∈ antidiagonal n, coeff p.1 W * ((coeff (p.2 + 1) V : ℤ) : ℚ) := by
      rw [← e]
      ring
    simp only [W']
    calc v0 ^ (n + 1 + 1) * coeff (n + 1) W = v0 ^ (n + 1) * (coeff (n + 1) W * v0) := by ring
      _ = _ := by
        rw [e2, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp]
        ring
  refine ⟨p1, p2, ?_⟩
  have hS : ∀ z : ℤ, (z : ℚ) ∈ (Int.castRingHom ℚ).range := fun z =>
    RingHom.mem_range.2 ⟨z, by simp⟩
  have main : ∀ n, ∀ k ≤ n, W' k ∈ (Int.castRingHom ℚ).range := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [p1]
      exact hS _
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact ih k (by omega)
      · rw [p2 n]
        refine sub_mem (mul_mem (pow_mem (hv0 ▸ hS _) _) (hS _))
          (sum_mem fun p hp => mul_mem (mul_mem (pow_mem (hv0 ▸ hS _) _) (hS _)) (ih _ ?_))
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        omega
  intro n
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 (main n n le_rfl)
  exact ⟨c, by rw [← hc]; simp⟩

end TAOCP.S4_7.Ex2
