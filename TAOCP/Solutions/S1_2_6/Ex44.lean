/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_6.Ex42
import TAOCP.Problems.S1_2_6.Ex44

/-! # Exercise 1.2.6-44: a solution -/

namespace TAOCP.S1_2_6.Ex44

/-- The solution of exercise 1.2.6-44, from the duplication formula of the Gamma function. -/
theorem solved : statement := by
  intro r hr
  have h1 : (0 : ℝ) < r + 1 := by linarith
  have hh : (0 : ℝ) < r + 1 / 2 := by linarith
  have h2 : (0 : ℝ) < 2 * r + 1 := by linarith
  rw [Ex42.binomGen_eq_Gamma (r := r) (k := 1 / 2) (by norm_num) (by linarith) h1,
    Ex42.binomGen_eq_Gamma (r := 2 * r) (k := r) h1 (by linarith) (by linarith),
    show r - 1 / 2 + 1 = r + 1 / 2 by ring, show 2 * r - r + 1 = r + 1 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.rpow_add_one two_ne_zero]
  have hd := Real.Gamma_mul_Gamma_add_half (r + 1 / 2)
  rw [show r + 1 / 2 + 1 / 2 = r + 1 by ring, show 2 * (r + 1 / 2) = 2 * r + 1 by ring,
    show (1 : ℝ) - (2 * r + 1) = -(2 * r) by ring, Real.rpow_neg zero_le_two] at hd
  have gA := Real.Gamma_pos_of_pos h1
  have gB := Real.Gamma_pos_of_pos hh
  have gC := Real.Gamma_pos_of_pos h2
  have hP : (0 : ℝ) < 2 ^ (2 * r) := Real.rpow_pos_of_pos two_pos _
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm
  generalize Real.Gamma (r + 1) = A at *
  generalize Real.Gamma (r + 1 / 2) = B at *
  generalize Real.Gamma (2 * r + 1) = C at *
  generalize (2 : ℝ) ^ (2 * r) = P at *
  generalize √Real.pi = s at *
  rw [hpi]
  have hC : C = B * A * P / s := by
    rw [eq_div_iff hs.ne', hd]
    field_simp
  rw [hC]
  field_simp
  ring

end TAOCP.S1_2_6.Ex44
