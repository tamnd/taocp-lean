/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_2.Ex9

/-! # Exercise 1.2.2-9: a solution -/

namespace TAOCP.S1_2_2.Ex9

theorem pow_den (b : ℝ) (hb : 0 < b) (x : ℚ) : (b ^ (x : ℝ)) ^ x.den = b ^ x.num := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_intCast]
  congr 1
  have hd : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
  rw [Rat.cast_def]
  field_simp

theorem isRatPow_iff (b : ℝ) (hb : 0 < b) (x : ℚ) (r : ℝ) : IsRatPow b x r ↔ r = b ^ (x : ℝ) := by
  constructor
  · rintro ⟨hr, h⟩
    rw [← pow_den b hb x] at h
    exact (pow_left_inj₀ hr.le (Real.rpow_pos_of_pos hb _).le x.den_nz).mp h
  · rintro rfl
    exact ⟨Real.rpow_pos_of_pos hb _, pow_den b hb x⟩

/-- The solution of exercise 1.2.2-9. -/
theorem solved : statement := by
  intro b hb
  refine ⟨?_, ?_⟩
  · intro x y r s t hr hs ht
    rw [isRatPow_iff b hb] at hr hs ht
    rw [hr, hs, ht, Rat.cast_add, Real.rpow_add hb]
  · intro x y r u v hr hu hv
    have hr' := (isRatPow_iff b hb x r).mp hr
    have hrpos := hr.1
    rw [isRatPow_iff r hrpos] at hu
    rw [isRatPow_iff b hb] at hv
    rw [hu, hv, hr', Rat.cast_mul, Real.rpow_mul hb.le]

end TAOCP.S1_2_2.Ex9
