/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.1-1 [15]

Give a method for deciding whether `u / u'` is less than `v / v'` for fractions with positive denominators. The statement says that the fractions compare as the cross products `u * v'` and `v * u'` do, so no division is needed.

Kind: K1.
-/

namespace TAOCP.S4_5_1.Ex1

def statement : Prop :=
  ∀ u u' v v' : ℤ, 0 < u' → 0 < v' → (((u : ℚ) / u' < (v : ℚ) / v') ↔ u * v' < v * u')

end TAOCP.S4_5_1.Ex1
