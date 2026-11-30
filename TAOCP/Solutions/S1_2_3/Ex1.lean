/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex1

/-! # Exercise 1.2.3-1: a solution -/

namespace TAOCP.S1_2_3.Ex1

/-- The solution of exercise 1.2.3-1. -/
theorem solved : statement := by
  intro a F h1 h2
  have e1 : F 1 0 + F 1 1 = F 1 1 := h2 1 0 1
  have e2 : F 1 1 + F 2 0 = F 1 0 := h2 1 1 0
  have e3 := h1 1
  simp only [answer]
  linarith

end TAOCP.S1_2_3.Ex1
