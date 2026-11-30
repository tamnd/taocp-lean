/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-21 [15]

Write the logarithm to the base `b` of the logarithm to the base `b` of `x` with `ln ln x`, `ln ln b` and `ln b`. The statement takes `b > 1` and `x > 1`, so that the inner logarithms are positive.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex21

noncomputable def answer (b x : ℝ) : ℝ := (Real.log (Real.log x) - Real.log (Real.log b)) / Real.log b

def statement : Prop :=
  ∀ b : ℝ, 1 < b → ∀ x : ℝ, 1 < x → Real.logb b (Real.logb b x) = answer b x

end TAOCP.S1_2_2.Ex21
