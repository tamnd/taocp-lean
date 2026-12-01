/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex21

/-! # Exercise 1.2.6-21: a solution -/

namespace TAOCP.S1_2_6.Ex21

/-- The solution of exercise 1.2.6-21. -/
theorem solved : statement := by
  have b1 : ∀ x : ℝ, binom x 1 = x := fun x => (eq4 x).2.1
  refine ⟨0, 0, 0, ?_, ?_⟩
  · intro s hs
    have : s = 0 := by omega
    subst this
    simp [b1]
  · intro h
    have := h 1
    simp [b1] at this

end TAOCP.S1_2_6.Ex21
