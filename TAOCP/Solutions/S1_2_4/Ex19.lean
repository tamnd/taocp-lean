/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex19

/-! # Exercise 1.2.4-19: a solution -/

namespace TAOCP.S1_2_4.Ex19

/-- The solution of exercise 1.2.4-19. -/
theorem solved : statement := by
  intro n m h
  refine ⟨Int.gcdA n m, ?_⟩
  have := Int.gcd_eq_gcd_ab n m
  rw [h] at this
  apply Int.modEq_iff_dvd.2
  exact ⟨Int.gcdB n m, by push_cast at this; linarith⟩

end TAOCP.S1_2_4.Ex19
