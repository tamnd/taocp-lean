/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex1

/-! # Exercise 4.5.4-1: a solution

Every output of Algorithm A is prime (`trial_prime`): a divisor `d k` is
output only when it divides the current `n`, and by then every smaller prime
has been divided out, so `d k` has no smaller prime factor.
-/

namespace TAOCP.S4_5_4.Ex1

/-- The solution of exercise 4.5.4-1. -/
theorem solved : statement := by
  intro d hd N k hN hk hmem
  exact hk (trial_prime hd hN _ hmem)

end TAOCP.S4_5_4.Ex1
