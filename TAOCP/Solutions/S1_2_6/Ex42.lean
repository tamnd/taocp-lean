/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_6.Ex40
import TAOCP.Problems.S1_2_6.Ex42

/-! # Exercise 1.2.6-42: a solution -/

namespace TAOCP.S1_2_6.Ex42

/-- `Γ(r + 1) = r^(k falling) Γ(r - k + 1)` when `r - k + 1 > 0`. -/
theorem Gamma_succ_eq (r : ℝ) (k : ℕ) (h : (k : ℝ) - 1 < r) :
    Real.Gamma (r + 1) = fallingPow r k * Real.Gamma (r - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h
    rw [ih (by linarith), fallingPow_succ, Real.Gamma_add_one (by linarith : 0 < r - k).ne']
    push_cast
    rw [show r - ((k : ℝ) + 1) + 1 = r - k by ring]
    ring

/-- The generalized coefficient in terms of the Gamma function, where the beta integral is defined. -/
theorem binomGen_eq_Gamma {r k : ℝ} (hk : 0 < k + 1) (hr : 0 < r - k + 1) (hr1 : 0 < r + 1) :
    binomGen r k = Real.Gamma (r + 1) / (Real.Gamma (k + 1) * Real.Gamma (r - k + 1)) := by
  rw [binomGen, Ex40.beta_eq_Gamma hk hr, show k + 1 + (r - k + 1) = (r + 1) + 1 by ring,
    Real.Gamma_add_one hr1.ne']
  have h1 := (Real.Gamma_pos_of_pos hk).ne'
  have h2 := (Real.Gamma_pos_of_pos hr).ne'
  have h3 := (Real.Gamma_pos_of_pos hr1).ne'
  have h4 := hr1.ne'
  field_simp

/-- The solution of exercise 1.2.6-42. -/
theorem solved : statement := by
  intro r k h
  have hfr : fallingPow r k ≠ 0 := by
    intro h0
    have h1 := Gamma_succ_eq r k h
    rw [h0, zero_mul] at h1
    exact (Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)).ne' h1
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hr : (0 : ℝ) < r - k + 1 := by linarith
  have hr1 : (0 : ℝ) < r + 1 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  rw [binomGen, Ex40.beta_eq_Gamma hk hr, show (k : ℝ) + 1 + (r - k + 1) = (r + 1) + 1 by ring,
    Real.Gamma_add_one hr1.ne', Real.Gamma_nat_eq_factorial, Gamma_succ_eq r k h,
    binom_eq_fallingPow_div]
  have hG : Real.Gamma (r - k + 1) ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

end TAOCP.S1_2_6.Ex42
