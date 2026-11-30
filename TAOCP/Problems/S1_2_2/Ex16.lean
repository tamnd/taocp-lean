/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-16 [00]

Write the common logarithm of `x` with `ln x` and `ln 10`. The answer uses only the natural logarithm `Real.log`.

Kind: K3.
-/

namespace TAOCP.S1_2_2.Ex16

noncomputable def answer (x : ℝ) : ℝ := Real.log x / Real.log 10

def statement : Prop :=
  ∀ x : ℝ, Real.logb 10 x = answer x

end TAOCP.S1_2_2.Ex16
