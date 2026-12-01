/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex60

/-! # Exercise 1.2.6-60: a solution -/

namespace TAOCP.S1_2_6.Ex60

open Finset

/-- The solution of exercise 1.2.6-60. -/
theorem solved : statement := by
  intro n k
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  unfold answer
  rcases n with _ | n
  · rcases k with _ | k
    · simp
    · rw [show (0 + (k + 1) - 1 : ℕ) = k by omega, Nat.choose_eq_zero_of_lt (by omega)]
      have : ((0 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [this, binom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
  · have : ((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1 = ((n + k : ℕ) : ℝ) := by push_cast; ring
    rw [this, binom_natCast]
    all_goals try (congr 2)
    omega

end TAOCP.S1_2_6.Ex60
