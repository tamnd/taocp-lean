/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-4 [05]

Find the value of `(0.125)^(-2/3)`.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex4

def answer : ℝ := 4

def statement : Prop := (0.125 : ℝ) ^ (-2 / 3 : ℝ) = answer

end TAOCP.S1_2_2.Ex4
