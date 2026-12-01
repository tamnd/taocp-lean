/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex19

/-! # Exercise 1.2.7-19: a solution -/

namespace TAOCP.S1_2_7.Ex19

/-- The solution of exercise 1.2.7-19, from `harmonic_not_int` of Mathlib. -/
theorem solved : statement := by
  ext n
  simp only [Set.mem_ofPred_eq, answer, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    by_contra h
    have h2 : 2 ≤ n := by omega
    apply harmonic_not_int h2
    rw [hz]
    simp [Rat.isInt]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

end TAOCP.S1_2_7.Ex19
