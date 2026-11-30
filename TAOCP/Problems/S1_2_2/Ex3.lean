/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-3 [02]

Find the value of `(-3)^(-3)`.

The section defines `b^n` for an integer `n` only when `b` is positive. The statement uses the power with an integer exponent on the rationals, which extends that definition.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex3

def answer : ℚ := -1 / 27

def statement : Prop := (-3 : ℚ) ^ (-3 : ℤ) = answer

end TAOCP.S1_2_2.Ex3
