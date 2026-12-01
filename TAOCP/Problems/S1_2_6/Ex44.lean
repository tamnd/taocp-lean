/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_6.Ex42

/-!
# Exercise 1.2.6-44 [HM20]

Use the generalized binomial coefficient of exercise 42 to show that `C(r, 1/2) = 2 ^ (2r + 1) / (C(2r, r) π)`. The statement is for real `r > -1/2`, which is where both coefficients are defined.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex44

def statement : Prop :=
  ∀ r : ℝ, -1 / 2 < r →
    Ex42.binomGen r (1 / 2) = (2 : ℝ) ^ (2 * r + 1) / (Ex42.binomGen (2 * r) r * Real.pi)

end TAOCP.S1_2_6.Ex44
