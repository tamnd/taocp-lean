/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex16

/-! # Exercise 1.2.5-16: a solution

If the series converged, its terms would tend to 0. The coefficients tend to `1/e`, so the falling powers would tend to 0. But when `x` is not a natural number no falling power is 0, and once `k > |x| + 1` each new factor `x - k` has absolute value at least 1, so the falling powers stay away from 0.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex16

/-- The coefficients tend to `1/e`. -/
theorem coeff_tendsto : Tendsto coeff atTop (𝓝 (Real.exp (-1))) := by
  have hs : HasSum (fun k : ℕ => (-1 : ℝ) ^ k / k.factorial) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  exact (tendsto_add_atTop_iff_nat 1).mpr hs.tendsto_sum_nat

/-- The solution of exercise 1.2.5-16. -/
theorem solved : statement := by
  rintro x hx ⟨L, hL⟩
  have hterm : Tendsto (fun k => coeff k * fallingPow x k) atTop (𝓝 0) := by
    have h := ((tendsto_add_atTop_iff_nat 1).mpr hL).sub hL
    rw [sub_self] at h
    refine h.congr fun N => ?_
    simp only [Finset.sum_range_succ]
    ring
  have hf : Tendsto (fun k => fallingPow x k) atTop (𝓝 0) := by
    have h := hterm.div coeff_tendsto (Real.exp_pos _).ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [coeff_tendsto.eventually_ne (Real.exp_pos (-1)).ne'] with k hk
    exact mul_div_cancel_left₀ _ hk
  have hne : ∀ k, fallingPow x k ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [fallingPow_succ]
      exact mul_ne_zero ih (sub_ne_zero.mpr fun h => hx ⟨k, h⟩)
  obtain ⟨K, hK⟩ := exists_nat_gt (|x| + 1)
  have hmono : ∀ j : ℕ, |fallingPow x K| ≤ |fallingPow x (K + j)| := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, fallingPow_succ, abs_mul]
      have hKj : (K : ℝ) ≤ ((K + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K j
      have h1 : 1 ≤ |x - ((K + j : ℕ) : ℝ)| := by
        rw [abs_sub_comm]
        have := le_abs_self x
        calc (1 : ℝ) ≤ ((K + j : ℕ) : ℝ) - x := by linarith
          _ ≤ |((K + j : ℕ) : ℝ) - x| := le_abs_self _
      calc |fallingPow x K| ≤ |fallingPow x (K + j)| := ih
        _ = |fallingPow x (K + j)| * 1 := (mul_one _).symm
        _ ≤ |fallingPow x (K + j)| * |x - ((K + j : ℕ) : ℝ)| :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hpos : |(0 : ℝ)| < |fallingPow x K| := by
    rw [abs_zero]
    exact abs_pos.mpr (hne K)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.abs.eventually (gt_mem_nhds hpos))
  have h1 := hM (K + M) (by omega)
  have h2 := hmono M
  linarith

end TAOCP.S1_2_5.Ex16
