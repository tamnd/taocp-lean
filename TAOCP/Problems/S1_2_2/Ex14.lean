/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-14 [15]

Prove Eq. (12): the logarithm of `c^y` is `y` times the logarithm of `c`, for `c > 0`. The base `b` is positive and not 1. The logarithm is `Real.logb` and the power is the real power `Real.rpow`.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex14

def statement : Prop :=
  ∀ b : ℝ, 0 < b → b ≠ 1 → ∀ c : ℝ, 0 < c → ∀ y : ℝ, Real.logb b (c ^ y) = y * Real.logb b c

end TAOCP.S1_2_2.Ex14
