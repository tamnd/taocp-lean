/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-16 [M10]

Let `y > 0`. If `(x - z) / y` is an integer and `0 ≤ z < y`, then `z = x mod y`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex16

def statement : Prop :=
  ∀ x y z : ℝ, 0 < y → (∃ k : ℤ, (x - z) / y = k) → 0 ≤ z → z < y → z = kmod x y

end TAOCP.S1_2_4.Ex16
