/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex59

/-! # Exercise 1.2.6-59: a solution -/

namespace TAOCP.S1_2_6.Ex59

open Finset

/-- The solution of exercise 1.2.6-59. -/
theorem solved : statement := by
  intro A h0 hA hrec n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [h0, answer]
    · simp [hA, answer]
  | succ n ih =>
    intro k
    rcases k with _ | k
    · rw [h0]; simp [answer]
    · rw [hrec, ih, ih]
      simp only [answer]
      rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ n (k + 1)]
      push_cast
      ring

end TAOCP.S1_2_6.Ex59
