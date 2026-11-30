/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-23 [HM20]

Prove Eq. (16), `(-z)! Γ(z) = π / sin (π z)`, which holds for every complex `z` that is not an integer. Here `(-z)! = Γ(1 - z)`. The exercise gives the sine product `π z ∏ (1 - z²/n²) = sin π z` as a tool, and the handbook uses it.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex23

def statement : Prop :=
  ∀ z : ℂ, (∀ n : ℤ, z ≠ n) →
    Complex.Gamma (1 - z) * Complex.Gamma z = Real.pi / Complex.sin (Real.pi * z)

end TAOCP.S1_2_5.Ex23
