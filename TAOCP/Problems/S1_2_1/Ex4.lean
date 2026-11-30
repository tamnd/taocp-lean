/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-4 [20]

Show the lower bound `F_n ≥ φ^(n-2)` for the Fibonacci numbers, for every positive integer `n`. Here `φ` is the golden ratio. For `n = 1` the exponent is `-1`, so the exponent is an integer.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex4

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Real.goldenRatio ^ ((n : ℤ) - 2) ≤ (Nat.fib n : ℝ)

end TAOCP.S1_2_1.Ex4
