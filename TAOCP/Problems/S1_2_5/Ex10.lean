/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-10 [HM20]

Does `Γ(x + 1) = x Γ(x)` hold for all real `x`? The book treats `Γ` as infinite at zero and at the negative integers, and Mathlib sets it to 0 there. At `x = 0` the identity fails in both conventions (`Γ(1) = 1`, while the right side is 0 or undefined). The statement is the claim for all real `x`, with the answer `false`. Contrast the termial function of exercise 7, for which the identity holds for all `x`.

Kind: K2.
-/

namespace TAOCP.S1_2_5.Ex10

def answer : Bool := false

def statement : Prop :=
  (∀ x : ℝ, Real.Gamma (x + 1) = x * Real.Gamma x) ↔ answer = true

end TAOCP.S1_2_5.Ex10
