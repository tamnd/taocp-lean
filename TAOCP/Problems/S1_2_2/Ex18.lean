/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-18 [10]

Prove or disprove: the logarithm of `x` to the base 8 is half of `lg x`, for every positive `x`.

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex18

def answer : Bool := false

def statement : Prop :=
  (∀ x : ℝ, 0 < x → Real.logb 8 x = lg x / 2) ↔ answer = true

end TAOCP.S1_2_2.Ex18
