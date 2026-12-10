/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-11 [M20]

Find normalized, excess `50`, eight-digit floating decimal numbers `u` and `v` whose product by
Algorithm M has rounding overflow in the normalization. The raw pair passed to Algorithm N is
`(e_u + e_v - 50, f_u f_v)`. One answer is `(50, +.10000001) ⊗ (50, +.99999990)`.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex11

def statement : Prop :=
  ∃ u v : ℤ × ℚ, Normalized 10 8 u.2 ∧ Normalized 10 8 v.2 ∧
    RoundingOverflow 10 8 1 (u.1 + v.1 - 50, u.2 * v.2)

end TAOCP.S4_2_1.Ex11
