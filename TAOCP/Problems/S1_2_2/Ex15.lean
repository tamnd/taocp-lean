/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-15 [10]

Prove or disprove: for positive `x` and `y`, the logarithm of `x/y` is the logarithm of `x` less the logarithm of `y`. The base `b` is positive and not 1.

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex15

def answer : Bool := true

def statement : Prop :=
  (∀ b : ℝ, 0 < b → b ≠ 1 → ∀ x y : ℝ, 0 < x → 0 < y →
    Real.logb b (x / y) = Real.logb b x - Real.logb b y) ↔ answer = true

end TAOCP.S1_2_2.Ex15
