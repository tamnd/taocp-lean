/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_6.Ex40

/-!
# Exercise 1.2.6-41 [HM22]

Prove that `B(x, y) = Γ(x) Γ(y) / Γ(x + y)` for positive real `x` and `y`, with `B` the beta function of exercise 40.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex41

def statement : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    Ex40.beta x y = Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)

end TAOCP.S1_2_6.Ex41
