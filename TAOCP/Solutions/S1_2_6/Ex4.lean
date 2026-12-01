/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex4

/-! # Exercise 1.2.6-4: a solution -/

namespace TAOCP.S1_2_6.Ex4

/-- The solution of exercise 1.2.6-4. -/
theorem solved : statement := by
  unfold statement answer
  have h : Nat.choose 52 13 = 635013559600 := by decide +kernel
  rw [h]
  simp

end TAOCP.S1_2_6.Ex4
