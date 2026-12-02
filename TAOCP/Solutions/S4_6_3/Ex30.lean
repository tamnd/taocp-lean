/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_3.Ex30

/-! # Exercise 4.6.3-30: a solution -/

namespace TAOCP.S4_6_3.Ex30

open TAOCP.S4_6_3

/-- The solution of exercise 4.6.3-30: `1, 2, 4, 8, 16, 32, 31` has six steps, while `l(31) = 7`. -/
theorem solved : statement := by
  refine ⟨31, by norm_num, [31, 32, 16, 8, 4, 2, 1], ?_, rfl, ?_⟩
  · simp only [IsAddSubChain]
    refine ⟨⟨32, by simp, 1, by simp, Or.inr (by norm_num)⟩, ⟨16, by simp, 16, by simp,
      Or.inl (by norm_num)⟩, ⟨8, by simp, 8, by simp, Or.inl (by norm_num)⟩,
      ⟨4, by simp, 4, by simp, Or.inl (by norm_num)⟩, ⟨2, by simp, 2, by simp,
      Or.inl (by norm_num)⟩, ⟨1, by simp, 1, by simp, Or.inl (by norm_num)⟩, ?_⟩
    trivial
  · rw [ell_31]; decide

end TAOCP.S4_6_3.Ex30
