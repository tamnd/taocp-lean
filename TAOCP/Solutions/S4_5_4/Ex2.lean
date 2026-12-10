/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex2

/-! # Exercise 4.5.4-2: a solution

With `N = 4` the algorithm without step A2 divides out 2 twice and is left
with `n = 1`, which it then outputs as if it were a prime factor.
-/

namespace TAOCP.S4_5_4.Ex2

/-- The solution of exercise 4.5.4-2. -/
theorem solved : statement := by
  intro h
  have := h d6 d6_trialDivisors 4 (by norm_num)
  rw [trialNoA2_d6_4] at this
  revert this
  decide +kernel

end TAOCP.S4_5_4.Ex2
