/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_4

/-!
# Exercise 4.5.4-2 [15]

Suppose the input `N` of Algorithm A is known to be at least 3. Can step A2,
the test for `n = 1`, be dropped? The algorithm without step A2 is
`trialNoA2`. The answer is no, so the statement denies that the two versions
agree on every input `N ≥ 3` for every valid divisor sequence.

Kind: K2.
-/

namespace TAOCP.S4_5_4.Ex2

open TAOCP.S4_5_4

def statement : Prop :=
  ¬ ∀ d : ℕ → ℕ, TrialDivisors d → ∀ N : ℕ, 3 ≤ N → trialNoA2 d N = trial d N

end TAOCP.S4_5_4.Ex2
