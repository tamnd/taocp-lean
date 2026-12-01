/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex22

/-! # Exercise 1.2.5-22: a solution

For `x > 0` the ratio is `Γ(x)` over the sequence of Euler's limit formula, so it tends to 1. The ratio at `x` is the ratio at `x + 1` times `n / (n + x + 1)`, which brings every real `x` down to the case `x > 0`.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex22

/-- `Γ(x + n) = x (x + 1) ... (x + n - 1) Γ(x)` for `x > 0`. -/
theorem Gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = (∏ j ∈ Finset.range n, (x + j)) * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

/-- The ratio `(n + x)! / (n! n^x)` of the exercise. -/
noncomputable def ratio (x : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (n + x + 1) / Real.Gamma (n + 1) / (n : ℝ) ^ x

/-- The ratio tends to 1 when `x > 0`. -/
theorem ratio_tendsto_of_pos {x : ℝ} (hx : 0 < x) : Tendsto (ratio x) atTop (𝓝 1) := by
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have h := (tendsto_const_nhds (x := Real.Gamma x)).div (Real.GammaSeq_tendsto_Gamma x) hG
  rw [div_self hG] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < ∏ j ∈ Finset.range (n + 1), (x + j) :=
    Finset.prod_pos fun j _ => by positivity
  have hS : Real.Gamma ((n : ℝ) + x + 1) =
      (∏ j ∈ Finset.range (n + 1), (x + j)) * Real.Gamma x := by
    rw [← Gamma_add_nat hx]
    congr 1
    push_cast
    ring
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hr : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn' x
  simp only [ratio, Pi.div_apply, Real.GammaSeq]
  rw [hS, Real.Gamma_nat_eq_factorial]
  field_simp

/-- The ratio at `x` tends to 1 if the ratio at `x + 1` does. -/
theorem ratio_tendsto_of_succ {x : ℝ} (h : Tendsto (ratio (x + 1)) atTop (𝓝 1)) :
    Tendsto (ratio x) atTop (𝓝 1) := by
  have h2 := h.mul (tendsto_natCast_div_add_atTop (x + 1))
  rw [mul_one] at h2
  refine h2.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + 1)
  filter_upwards [eventually_gt_atTop N] with n hn
  have hnN : (N : ℝ) < n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith [abs_nonneg x]
  have hx1 : (n : ℝ) + x + 1 ≠ 0 := by
    have := neg_abs_le x
    linarith
  have hx1' : (n : ℝ) + (x + 1) ≠ 0 := by rw [← add_assoc]; exact hx1
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hr : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos hn' x
  simp only [ratio]
  rw [show (n : ℝ) + (x + 1) + 1 = (n + x + 1) + 1 by ring, Real.Gamma_add_one hx1,
    Real.rpow_add_one hn'.ne', Real.Gamma_nat_eq_factorial]
  field_simp
  ring

namespace a

/-- The solution of exercise 1.2.5-22 (a). -/
theorem solved : statement := by
  intro x
  show Tendsto (ratio x) atTop (𝓝 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (-x)
  induction k generalizing x with
  | zero => exact ratio_tendsto_of_pos (by simp at hk; linarith)
  | succ k ih => exact ratio_tendsto_of_succ (ih (x + 1) (by push_cast at hk; linarith))

end a

namespace b

/-- The solution of exercise 1.2.5-22 (b). -/
theorem solved : statement := by
  intro x
  refine (a.solved x).congr fun n => ?_
  rw [Real.rpow_natCast, show (n : ℝ) + (x : ℝ) + 1 = ((n + x : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

end b

namespace c

/-- The solution of exercise 1.2.5-22 (c). -/
theorem solved : statement := by
  intro F h0 hrec x hx hlim
  have hnat : ∀ n : ℕ, F n = n.factorial := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h := hrec n (fun m hm => by
        have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)
      push_cast
      rw [h, ih, Nat.factorial_succ]
      push_cast
      ring
  have hshift : ∀ n : ℕ, F ((n : ℝ) + x) = F x * ∏ j ∈ Finset.Icc 1 n, (x + j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hrec ((n : ℝ) + x) (fun m hm => hx (m + n) (by push_cast; linarith))
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ← ih]
      have e : ((n + 1 : ℕ) : ℝ) + x = ((n : ℝ) + x) + 1 := by push_cast; ring
      rw [e, h]
      push_cast
      ring
  have hP : ∀ m : ℕ, ∏ j ∈ Finset.Icc 1 m, (x + (j : ℝ)) ≠ 0 := by
    intro m
    rw [Finset.prod_ne_zero_iff]
    intro j hj hzero
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    apply hx (j - 1)
    rw [Nat.cast_sub hj1]
    push_cast
    linear_combination hzero
  have hFx : F x ≠ 0 := by
    intro hF
    have hz : (fun n : ℕ => F ((n : ℝ) + x) / F n / (n : ℝ) ^ x) = fun _ => 0 := by
      funext n
      rw [hshift, hF]
      simp
    rw [hz] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at this
  have hinv := (hlim.inv₀ one_ne_zero).const_mul (F x)
  rw [inv_one, mul_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (0 : ℝ) < (m : ℝ) ^ x := Real.rpow_pos_of_pos (by exact_mod_cast hm) x
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hPm := hP m
  rw [hshift, hnat]
  field_simp

end c

end TAOCP.S1_2_5.Ex22
