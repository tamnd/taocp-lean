/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex9

/-! # Exercise 1.2.6-9: a solution -/

namespace TAOCP.S1_2_6.Ex9

/-- The solution of exercise 1.2.6-9. -/
theorem solved : statement := by
  intro n
  by_cases h : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [answer, binom_natCast]
  · push Not at h
    simp [answer, binom_of_neg _ h, not_le.2 h]

end TAOCP.S1_2_6.Ex9
