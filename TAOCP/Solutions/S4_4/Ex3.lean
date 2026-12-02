/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_4
import TAOCP.Problems.S4_4.Ex3

/-! # Exercise 4.4-3: a solution -/

namespace TAOCP.S4_4.Ex3

/-- The solution of exercise 4.4-3. -/
theorem solved : statement := by
  intro B u ε hB hε hu0 hu1
  obtain ⟨h1, h2⟩ := TAOCP.S4_4.taranto_spec hB u ε hε hu0 hu1
  exact ⟨_, _, h1, h2, TAOCP.S4_4.taranto_lt hB hε hu0 hu1⟩

end TAOCP.S4_4.Ex3
