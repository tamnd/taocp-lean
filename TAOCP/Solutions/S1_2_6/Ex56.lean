/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex56

/-! # Exercise 1.2.6-56: a solution -/

namespace TAOCP.S1_2_6.Ex56

open Finset

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The solution of exercise 1.2.6-56. -/
theorem solved : statement := by
  intro n hn
  have hb : ∀ n : ℕ, n < 21 → ∀ a : ℕ, a < 8 → ∀ b : ℕ, b < 8 → ∀ c : ℕ, c < 8 → c < b → b < a →
      n = a.choose 3 + b.choose 2 + c.choose 1 → (a, b, c) = answer n := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · interval_cases n <;> decide
  · interval_cases n <;> decide
  · interval_cases n <;> decide
  · rintro ⟨a, b, c⟩ h1 h2 h3
    simp only at h1 h2 h3
    have ha : a < 8 := by
      by_contra h
      push Not at h
      have := Nat.choose_le_choose 3 h
      have h8 : Nat.choose 8 3 = 56 := by decide
      have : b.choose 2 + c.choose 1 ≥ 0 := Nat.zero_le _
      omega
    exact hb n (by omega) a ha b (by omega) c (by omega) h1 h2 h3

end TAOCP.S1_2_6.Ex56
