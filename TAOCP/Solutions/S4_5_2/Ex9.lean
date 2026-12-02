/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_2
import TAOCP.Problems.S4_5_2.Ex9

/-! # Exercise 4.5.2-9: a solution -/

namespace TAOCP.S4_5_2.Ex9

/-- The solution of exercise 4.5.2-9. -/
theorem solved : statement := by
  refine ⟨by decide +kernel, ?_⟩
  rw [extGcd_eq]
  have h1 : Nat.gcdA 31408 2718 = 2 := by decide +kernel
  have h2 : Nat.gcdB 31408 2718 = -23 := by decide +kernel
  rw [h1, h2]
  decide +kernel

end TAOCP.S4_5_2.Ex9
