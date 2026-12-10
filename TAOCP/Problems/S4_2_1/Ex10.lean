/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-10 [12]

Find normalized eight-digit floating decimal numbers `u` and `v` whose addition by Algorithm A
has rounding overflow in the normalization, step N6. One answer is
`(50, +.99999000) ⊕ (55, +.99999000)`: the raw sum `.9999999999` rounds to `1`.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex10

def statement : Prop :=
  ∃ u v : ℤ × ℚ, Normalized 10 8 u.2 ∧ Normalized 10 8 v.2 ∧
    RoundingOverflow 10 8 (2 * 8 + 1) (addPre 10 8 u v)

end TAOCP.S4_2_1.Ex10
