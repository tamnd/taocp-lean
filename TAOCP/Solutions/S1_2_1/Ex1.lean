/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex1

/-! # Exercise 1.2.1-1: a solution -/

namespace TAOCP.S1_2_1.Ex1

/-- The solution of exercise 1.2.1-1. -/
theorem solved : statement := by
  intro P h0 hs n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ m => exact hs m fun k hk => ih k (by omega)

end TAOCP.S1_2_1.Ex1
