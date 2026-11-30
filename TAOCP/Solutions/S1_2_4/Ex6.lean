/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex6

/-! # Exercise 1.2.4-6: a solution -/

namespace TAOCP.S1_2_4.Ex6

/-- The solution of exercise 1.2.4-6. -/
theorem solved : statement := by
  unfold statement answer
  dsimp only
  simp only [iff_true, Bool.false_eq_true, iff_false]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply le_antisymm
    · apply Int.le_floor.2
      calc ((⌊√(⌊x⌋ : ℝ)⌋ : ℤ) : ℝ) ≤ √(⌊x⌋ : ℝ) := Int.floor_le _
        _ ≤ √x := Real.sqrt_le_sqrt (Int.floor_le x)
    · apply Int.le_floor.2
      have h0 : 0 ≤ ⌊√x⌋ := Int.floor_nonneg.2 (Real.sqrt_nonneg _)
      have h1 : ((⌊√x⌋ : ℤ) : ℝ) ≤ √x := Int.floor_le _
      have h2 : ((⌊√x⌋ : ℤ) : ℝ) ^ 2 ≤ x := by
        calc ((⌊√x⌋ : ℤ) : ℝ) ^ 2 ≤ (√x) ^ 2 :=
              pow_le_pow_left₀ (by exact_mod_cast h0) h1 2
          _ = x := Real.sq_sqrt hx.le
      have h3 : (⌊√x⌋ : ℤ) ^ 2 ≤ ⌊x⌋ := Int.le_floor.2 (by exact_mod_cast h2)
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast h3
  · intro h
    have := h (3 / 2) (by norm_num)
    have e1 : ⌊(3 / 2 : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    rw [e1] at this
    have e2 : ⌈√((1 : ℤ) : ℝ)⌉ = 1 := by simp
    have e3 : (2 : ℤ) = ⌈√(3 / 2 : ℝ)⌉ := by
      symm; rw [Int.ceil_eq_iff]
      constructor
      · have : (1 : ℝ) < √(3/2) := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        push_cast; linarith
      · apply Real.sqrt_le_iff.2; constructor <;> norm_num
    omega
  · intro h
    have := h 2 (by norm_num)
    have e1 : ⌊(2 : ℝ)⌋ = 2 := by simp
    rw [e1] at this
    have e3 : ⌊√(2 : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]; constructor
      · push_cast
        apply Real.le_sqrt_of_sq_le; norm_num
      · push_cast; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have e4 : ⌈√((2 : ℤ) : ℝ)⌉ = 2 := by
      rw [Int.ceil_eq_iff]; constructor
      · push_cast
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      · push_cast; apply Real.sqrt_le_iff.2; constructor <;> norm_num
    rw [e3, e4] at this
    omega

end TAOCP.S1_2_4.Ex6
