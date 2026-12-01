/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex24

/-! # Exercise 1.2.5-24: a solution -/

namespace TAOCP.S1_2_5.Ex24

/-- `(n + 1)^n ≤ e n^n` for `n ≥ 1`, from `1 + 1/n ≤ e^(1/n)`. -/
theorem lemA (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have h2 := pow_le_pow_left₀ (by positivity) h n
  rw [← Real.exp_nat_mul, mul_one_div_cancel hn0.ne'] at h2
  have h3 : ((n : ℝ) + 1) = n * (1 + 1 / n) := by field_simp
  rw [h3, mul_pow, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `e n^(n+1) ≤ (n + 1)^(n+1)` for `n ≥ 1`, from `1 - 1/(n+1) ≤ e^(-1/(n+1))`. -/
theorem lemB (n : ℕ) (hn : 1 ≤ n) : Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : (n : ℝ) / (n + 1) ≤ Real.exp (-(1 / ((n : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    have e : (n : ℝ) / (n + 1) = -(1 / ((n : ℝ) + 1)) + 1 := by field_simp; ring
    rw [e]; exact this
  have h2 := pow_le_pow_left₀ (by positivity) h (n + 1)
  rw [← Real.exp_nat_mul] at h2
  have e2 : ((n + 1 : ℕ) : ℝ) * -(1 / ((n : ℝ) + 1)) = -1 := by push_cast; field_simp
  rw [e2, div_pow] at h2
  have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have h4 : (n : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ (n + 1) * Real.exp 1 ≤ 1 := by
    calc _ ≤ Real.exp (-1) * Real.exp 1 := by gcongr
      _ = 1 := by rw [mul_comm, h3]
  have hq : (0 : ℝ) < ((n : ℝ) + 1) ^ (n + 1) := by positivity
  rw [div_mul_eq_mul_div, div_le_one hq] at h4
  linarith

/-- The solution of exercise 1.2.5-24. -/
theorem solved : statement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ m : ℕ, ((m : ℝ) + 1) ^ (m + 1) ≤ ((m + 1).factorial : ℝ) * Real.exp m ∧
      ((m + 1).factorial : ℝ) * Real.exp m ≤ ((m : ℝ) + 1) ^ (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hA := lemA (m + 1) (by omega)
      have hB := lemB (m + 1) (by omega)
      push_cast at hA hB ⊢
      have hf : ((m + 1 + 1).factorial : ℝ) = ((m : ℝ) + 1 + 1) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hx : Real.exp ((m : ℝ) + 1) = Real.exp 1 * Real.exp m := by
        rw [add_comm, Real.exp_add]
      rw [hf, hx]
      have hpos : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
      constructor
      · calc ((m : ℝ) + 1 + 1) ^ (m + 1 + 1) = ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 1) ^ (m + 1) := by ring
          _ ≤ ((m : ℝ) + 1 + 1) * (Real.exp 1 * ((m : ℝ) + 1) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hA hpos.le
          _ ≤ ((m : ℝ) + 1 + 1) * (Real.exp 1 * (((m + 1).factorial : ℝ) * Real.exp m)) := by
            gcongr
          _ = _ := by ring
      · calc ((m : ℝ) + 1 + 1) * ((m + 1).factorial : ℝ) * (Real.exp 1 * Real.exp m)
            = ((m : ℝ) + 1 + 1) * (Real.exp 1 * (((m + 1).factorial : ℝ) * Real.exp m)) := by ring
          _ ≤ ((m : ℝ) + 1 + 1) * (Real.exp 1 * ((m : ℝ) + 1) ^ (m + 2)) := by gcongr
          _ ≤ ((m : ℝ) + 1 + 1) * (((m : ℝ) + 1 + 1) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left hB hpos.le
          _ = _ := by ring
  obtain ⟨k1, k2⟩ := key m
  have hex : (0 : ℝ) < Real.exp ((m + 1 : ℕ) - 1 : ℝ) := Real.exp_pos _
  have e : (((m + 1 : ℕ) : ℝ) - 1) = m := by push_cast; ring
  rw [e]
  push_cast
  have hp := Real.exp_pos (m : ℝ)
  constructor
  · rw [div_le_iff₀ hp]; exact k1
  · rw [le_div_iff₀ hp]; exact k2

end TAOCP.S1_2_5.Ex24
