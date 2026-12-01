/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex10

/-! # Exercise 1.2.7-10: a solution -/

namespace TAOCP.S1_2_7.Ex10

/-- The solution of exercise 1.2.7-10. -/
theorem solved : statement := by
  intro a b n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, ih]
    ring

end TAOCP.S1_2_7.Ex10
