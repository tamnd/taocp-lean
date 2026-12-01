/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-10 [HM20]

Does `Γ(x + 1) = x Γ(x)` hold for all real `x`? It holds at every real `x` where `Γ(x)` is finite, that is, when `x` is not 0 or a negative integer. At those points the book takes `Γ(x)` to be infinite, so the identity has no value there. Mathlib sets `Γ` to 0 at these points, which is a convention and not part of the exercise, so the statement says nothing about them. Contrast the termial function of exercise 7, for which the identity holds for all `x`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex10

def statement : Prop :=
  ∀ x : ℝ, (∀ n : ℕ, x ≠ -(n : ℝ)) → Real.Gamma (x + 1) = x * Real.Gamma x

end TAOCP.S1_2_5.Ex10
