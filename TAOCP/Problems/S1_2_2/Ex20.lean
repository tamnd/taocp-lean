/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-20 [10]

Find a simple relation between the logarithm of 2 to the base 10 and the logarithm of 10 to the base 2. The answer is the value of their product.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex20

noncomputable def answer : ℝ := 1

def statement : Prop :=
  Real.logb 10 2 * Real.logb 2 10 = answer

end TAOCP.S1_2_2.Ex20
