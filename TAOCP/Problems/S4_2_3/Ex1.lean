/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_3

/-!
# Exercise 4.2.3-1 [16]

Carry out by hand the division method that follows Eq. (2), with `ε = 1/1000`, on
`u = 0.180000` and `v = 0.314159`, that is, with the words `(u_m, u_l) = (.180, .000)` and
`(v_m, v_l) = (.314, .159)`. The method gives `0.572958`, which is the exact quotient
`180000 / 314159` truncated to six decimal places.

Kind: K3.
-/

namespace TAOCP.S4_2_3.Ex1

def statement : Prop :=
  ddivText 10 3 (180 / 1000 : ℚ) (314159 / 10 ^ 6) = 572958 / 10 ^ 6 ∧
    truncMult 10 (-6) (180000 / 314159 : ℚ) = 572958 / 10 ^ 6

end TAOCP.S4_2_3.Ex1
