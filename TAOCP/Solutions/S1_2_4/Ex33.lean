/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex33

/-! # Exercise 1.2.4-33: a solution -/

namespace TAOCP.S1_2_4.Ex33

/-- The solution of exercise 1.2.4-33. -/
theorem solved : statement := by
  intro m n
  have hf : ∀ z : ℤ, ⌊((z : ℤ) : ℚ) / 2⌋ = z / 2 := fun z => by
    have := Rat.floor_intCast_div_natCast z 2
    simpa using this
  have hc : ∀ z : ℤ, ⌈((z : ℤ) : ℚ) / 2⌉ = -((-z) / 2) := fun z => by
    have := Rat.ceil_intCast_div_natCast z 2
    simpa using this
  rw [hf, hf, hc, hc]
  simp only [answer]
  omega

end TAOCP.S1_2_4.Ex33
