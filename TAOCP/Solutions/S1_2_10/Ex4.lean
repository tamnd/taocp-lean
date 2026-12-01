/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_10.Ex4

/-! # Exercise 1.2.10-4: a solution -/

namespace TAOCP.S1_2_10.Ex4

/-- The solution of exercise 1.2.10-4. -/
theorem solved : statement := by
  intro p f h0 hs n
  induction n with
  | zero =>
    intro k
    rw [h0]
    rcases k with _ | k <;> simp [answer]
  | succ n ih =>
    intro k
    rw [hs]
    rcases k with _ | k
    · simp [ih, answer, pow_succ]
      ring
    · simp only [ih, answer, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ]
      push_cast
      rcases Nat.lt_or_ge n k with h | h
      · have h1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt h
        simp [h1, h2]
      · rcases Nat.lt_or_ge n (k + 1) with h' | h'
        · have h1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt h'
          have hk : k = n := by omega
          subst hk
          simp
        · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
          have e1 : k + 1 + d - k = d + 1 := by omega
          have e2 : k + 1 + d - (k + 1) = d := by omega
          have e3 : k + 1 + d + 1 - (k + 1) = d + 1 := by omega
          rw [e1, e2, e3]
          ring

end TAOCP.S1_2_10.Ex4
