/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-40 [HM17]

The beta function is `B(x, y) = ∫_0^1 t ^ (x - 1) (1 - t) ^ (y - 1) dt` for positive real `x` and `y`. Show that `B(x, 1) = B(1, x) = 1 / x`, that `B(x + 1, y) + B(x, y + 1) = B(x, y)`, and that `B(x, y) = ((x + y) / y) B(x, y + 1)`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex40

/-- The beta function as an integral over `[0, 1]`, for real arguments. It is meaningful for positive arguments. -/
noncomputable def beta (x y : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1)

def statement : Prop :=
  (∀ x : ℝ, 0 < x → beta x 1 = 1 / x ∧ beta 1 x = 1 / x) ∧
    ∀ x y : ℝ, 0 < x → 0 < y →
      beta (x + 1) y + beta x (y + 1) = beta x y ∧ beta x y = (x + y) / y * beta x (y + 1)

end TAOCP.S1_2_6.Ex40
