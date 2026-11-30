/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-15 [10]

Prove the distributive law `z (x mod y) = (z x) mod (z y)` for all real `x`, `y` and `z`. The `mod` is `kmod` of `TAOCP/Notation`, which is `x` when `y = 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex15

def statement : Prop :=
  ∀ x y z : ℝ, z * kmod x y = kmod (z * x) (z * y)

end TAOCP.S1_2_4.Ex15
