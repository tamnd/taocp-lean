/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex3

namespace TAOCP.S4_2_1.Ex3

theorem solved : statement := by
  intro p hp f
  have hpp : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpz : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hQ : (0 : ℝ) < 2 ^ (p - 1) := by positivity
  constructor
  · rintro ⟨⟨⟨⟨m, hm⟩, h1⟩, h2⟩, hf⟩
    rw [abs_of_pos hf] at h1 h2
    simp only [Nat.cast_ofNat] at hm h2
    have hlo : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ m := by
      push_cast
      rw [← hm, hpp]
      nlinarith
    have hhi : (m : ℝ) < ((2 ^ p : ℤ) : ℝ) := by
      push_cast
      rw [← hm]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) p]
    have hlo' : (2 : ℤ) ^ (p - 1) ≤ m := by exact_mod_cast hlo
    have hhi' : m < (2 : ℤ) ^ p := by exact_mod_cast hhi
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - 2 ^ (p - 1) by linarith)
    refine ⟨k, ?_, ?_⟩
    · have : (k : ℤ) < 2 ^ (p - 1) := by
        rw [← hk]
        linarith
      exact_mod_cast this
    · have hk' : (k : ℝ) = m - 2 ^ (p - 1) := by
        have := congrArg (Int.cast : ℤ → ℝ) hk
        push_cast at this
        linarith
      rw [hk', eq_div_iff (by positivity)]
      linarith
  · rintro ⟨k, hk, rfl⟩
    have hk' : (k : ℤ) < 2 ^ (p - 1) := by exact_mod_cast hk
    have hk0 : (0 : ℤ) ≤ k := by positivity
    refine ⟨normalized_of_mul (by norm_num) hp ((2 : ℤ) ^ (p - 1) + k) ?_ ?_ ?_, by positivity⟩
    · push_cast
      field_simp
    · rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith
    · rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith

end TAOCP.S4_2_1.Ex3
