/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex8

/-! # Exercise 1.2.5-8: a solution -/

namespace TAOCP.S1_2_5.Ex8

theorem prod_shift (n m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) + j) = ∏ j ∈ Finset.range m, (((n : ℝ) + 1) + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
    push_cast
    ring_nf

/-- The solution of exercise 1.2.5-8, from the limit `Γ_m(n + 1) → Γ(n + 1)` of Mathlib. -/
theorem solved : statement := by
  intro n
  have hG := Real.GammaSeq_tendsto_Gamma ((n : ℝ) + 1)
  have hΓ : Real.Gamma ((n : ℝ) + 1) = n.factorial := Real.Gamma_nat_eq_factorial n
  rw [hΓ] at hG
  have hr : Filter.Tendsto (fun m : ℕ => 1 + ((n : ℝ) + 1) * (1 / (m : ℝ))) Filter.atTop
      (nhds (1 + ((n : ℝ) + 1) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  have hm := hG.mul hr
  simp only [mul_zero, add_zero, mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  unfold Real.GammaSeq
  have e1 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [Finset.prod_range_succ, ← prod_shift, e1, Real.rpow_natCast]
  have hP : ∏ j ∈ Finset.Icc 1 m, ((n : ℝ) + j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have : (0 : ℝ) < n + j := by
      have := (Finset.mem_Icc.mp hj).1
      positivity
    exact this.ne'
  have hq : ((n + 1 : ℕ) : ℝ) + m ≠ 0 := by positivity
  push_cast at hq ⊢
  field_simp
  ring

end TAOCP.S1_2_5.Ex8
