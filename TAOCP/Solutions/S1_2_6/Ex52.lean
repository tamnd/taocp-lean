/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex52

/-! # Exercise 1.2.6-52: a solution -/

namespace TAOCP.S1_2_6.Ex52

open Finset

theorem term_eq (k : ℕ) :
    binom (-1 : ℝ) k * (-1) * (-1 - (k : ℝ) * 1) ^ ((k : ℤ) - 1) * (1 + (k : ℝ) * 1) ^ ((-1 : ℤ) - k)
      = 1 / ((k : ℝ) + 1) ^ 2 := by
  have ha : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h1 : binom (-1 : ℝ) k = (-1) ^ k := by
    rw [eq17 (-1 : ℝ) k]
    have e : (((k : ℤ) : ℝ) - -1 - 1) = (k : ℝ) := by push_cast; ring
    rw [e]
    simp [binom_natCast, zpow_natCast]
  have e : ((k : ℝ) + 1) ^ ((k : ℤ) - 1) * ((k : ℝ) + 1) ^ ((-1 : ℤ) - k) = 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [← zpow_add₀ ha, show (k : ℤ) - 1 + (-1 - k) = -2 by ring]
    simp [zpow_neg]
  have e2 : ((-1 : ℝ)) ^ ((k : ℤ) - 1) = (-1) ^ k * (-1) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]; ring
  have e3 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [h1, show (-1 - (k : ℝ) * 1) = (-1) * ((k : ℝ) + 1) by ring, mul_zpow, e2,
    show (1 + (k : ℝ) * 1) = (k : ℝ) + 1 by ring, ← e]
  calc _ = ((-1 : ℝ) ^ k) ^ 2 * (((k : ℝ) + 1) ^ ((k : ℤ) - 1) * ((k : ℝ) + 1) ^ ((-1 : ℤ) - k)) := by ring
    _ = _ := by rw [e3, one_mul]

/-- The solution of exercise 1.2.6-52. -/
theorem solved : statement := by
  unfold statement
  intro f
  have hf : f = fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    funext k; exact term_eq k
  have h : HasSum f (Real.pi ^ 2 / 6) := by
    rw [hf]
    have h0 : HasSum (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) (Real.pi ^ 2 / 6) := hasSum_zeta_two
    have h2 := (hasSum_nat_add_iff' 1).2 h0
    simpa using h2
  refine ⟨h, fun h0 => ?_⟩
  have := h.unique h0
  norm_num at this

end TAOCP.S1_2_6.Ex52
