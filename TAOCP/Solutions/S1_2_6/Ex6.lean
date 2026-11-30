/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex6

/-! # Exercise 1.2.6-6: a solution -/

namespace TAOCP.S1_2_6.Ex6

/-- The solution of exercise 1.2.6-6. -/
theorem solved : statement := by
  intro j _ k
  rw [eq17 (-((j : ℚ) + 1)) k, zpow_natCast]
  have e : (((k : ℤ) : ℚ) - -((j : ℚ) + 1) - 1) = ((k + j : ℕ) : ℚ) := by push_cast; ring
  rw [e, binom_natCast, Nat.choose_symm_add]
  simp [answer]

end TAOCP.S1_2_6.Ex6
