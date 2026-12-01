/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-1 [10]

Find the probability `p_(n0)` that step M4 of Algorithm M never runs, from the recurrence (4) and the start (5) of Section 1.2.10, and say what it means. The value is `1 / n`. It is the chance that the first examined entry is already the maximum. The statement gives the value, for `n ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex1

/-- The value of `p_(n0)`. -/
def answer (n : ℕ) : ℚ := 1 / n

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → TAOCP.S1_2_10.prob n 0 = answer n

end TAOCP.S1_2_10.Ex1
