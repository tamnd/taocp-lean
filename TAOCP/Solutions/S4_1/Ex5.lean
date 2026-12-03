/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex5

/-! # Exercise 4.1-5: a solution -/

namespace TAOCP.S4_1.Ex5

open Finset

/-- The solution of exercise 4.1-5: the nines' complement subtracts from `10 ^ p - 1`, the ten's
complement from `10 ^ p`. -/
theorem solved : statement := by
  intro p a ha
  clear ha
  induction p with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ]
    linear_combination ih

end TAOCP.S4_1.Ex5
