/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_6.Ex40

/-! # Exercise 1.2.6-40: a solution -/

namespace TAOCP.S1_2_6.Ex40

/-- The real beta integral is the complex one at real arguments. -/
theorem beta_ofReal (x y : ℝ) : ((beta x y : ℝ) : ℂ) = Complex.betaIntegral x y := by
  unfold beta Complex.betaIntegral
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.2 ht.2)]
  push_cast
  rfl

/-- The beta function in terms of the Gamma function, for positive arguments. -/
theorem beta_eq_Gamma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    beta x y = Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) := by
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (x : ℂ)) (t := (y : ℂ))
    (by simpa using hx) (by simpa using hy)
  rw [← beta_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal] at h2
  have h3 : Real.Gamma x * Real.Gamma y = Real.Gamma (x + y) * beta x y := by exact_mod_cast h2
  have hG : Real.Gamma (x + y) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hG, h3]
  ring

/-- The solution of exercise 1.2.6-40. -/
theorem solved : statement := by
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
  · have hG : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    rw [beta_eq_Gamma hx one_pos, beta_eq_Gamma one_pos hx, add_comm 1 x, Real.Gamma_one,
      Real.Gamma_add_one hx.ne']
    constructor <;> (field_simp; try ring)
  · have hG : Real.Gamma (x + y) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hxy : x + y ≠ 0 := (by linarith : 0 < x + y).ne'
    have e1 : Real.Gamma (x + 1 + y) = (x + y) * Real.Gamma (x + y) := by
      rw [show x + 1 + y = (x + y) + 1 by ring, Real.Gamma_add_one hxy]
    have e2 : Real.Gamma (x + (y + 1)) = (x + y) * Real.Gamma (x + y) := by
      rw [show x + (y + 1) = (x + y) + 1 by ring, Real.Gamma_add_one hxy]
    rw [beta_eq_Gamma (x := x + 1) (by linarith) hy, beta_eq_Gamma (y := y + 1) hx (by linarith),
      beta_eq_Gamma hx hy, e1, e2,
      Real.Gamma_add_one hx.ne', Real.Gamma_add_one hy.ne']
    have hy' : y ≠ 0 := hy.ne'
    constructor <;> (field_simp; try ring)

end TAOCP.S1_2_6.Ex40
