/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-11 [10]

Let `x` be close to the common logarithm of 2. Is there a number `d` such that the first `d` decimal places of `x` fix the first three decimal places of `10^x`? The statement models "the first `d` places are known" as "`x` is in the open interval of radius `10^(-d)` around the logarithm", and the first three decimal places of `y` as the integer `⌊1000 y⌋`. The discussion of the question is in the handbook.

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex11

def answer : Bool := false

def statement : Prop :=
  (∃ d : ℕ, ∀ x x' : ℝ, |x - Real.logb 10 2| < (1 / 10 : ℝ) ^ d → |x' - Real.logb 10 2| < (1 / 10 : ℝ) ^ d →
    ⌊1000 * (10 : ℝ) ^ x⌋ = ⌊1000 * (10 : ℝ) ^ x'⌋) ↔ answer = true

end TAOCP.S1_2_2.Ex11
