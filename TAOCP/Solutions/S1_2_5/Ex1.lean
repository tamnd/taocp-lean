/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex1

/-! # Exercise 1.2.5-1: a solution -/

namespace TAOCP.S1_2_5.Ex1

/-- The solution of exercise 1.2.5-1. -/
theorem solved : statement := by
  simp [statement, answer, Fintype.card_perm]

end TAOCP.S1_2_5.Ex1
