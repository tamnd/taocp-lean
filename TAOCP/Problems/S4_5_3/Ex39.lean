/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.3-39 [M25]

A batting average is the number of hits divided by the number of times at bat, rounded to three decimal places. What is the least number of times at bat that gives the average `.334`? The answer is `287`, with `96` hits. The statement says that a number `b > 0` of times at bat allows the average `.334` exactly when some number of hits `h` has `0.3335 ≤ h / b < 0.3345` (the value `0.3345` itself rounds up), written with natural numbers by clearing the denominators, and that `287` is the least such `b`.

Kind: K3.
-/

namespace TAOCP.S4_5_3.Ex39

def answer : ℕ := 287

def statement : Prop :=
  IsLeast {b : ℕ | 0 < b ∧ ∃ h : ℕ, 3335 * b ≤ 10000 * h ∧ 10000 * h < 3345 * b} answer

end TAOCP.S4_5_3.Ex39
