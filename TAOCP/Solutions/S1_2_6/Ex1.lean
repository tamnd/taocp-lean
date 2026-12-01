/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex1

/-! # Exercise 1.2.6-1: a solution -/

namespace TAOCP.S1_2_6.Ex1

/-- The solution of exercise 1.2.6-1. -/
theorem solved : statement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [answer, Finset.card_powersetCard, Nat.choose_succ_self_right]

end TAOCP.S1_2_6.Ex1
