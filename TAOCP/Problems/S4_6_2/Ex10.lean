/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-10 [21]

Use Berlekamp's method to factor the polynomial (22),
`u = x ^ 8 + x ^ 6 - 3x ^ 4 - 3x ^ 3 + 8x ^ 2 + 2x - 5`, completely modulo `2`. The statement
gives the answer: modulo `2`, `u = (x ^ 2 + x + 1)(x ^ 6 + x ^ 5 + x ^ 4 + x + 1)`, and both
factors are irreducible.

Kind: K3.
-/

namespace TAOCP.S4_6_2.Ex10

open Polynomial

def statement : Prop :=
  let u : (ZMod 2)[X] :=
    X ^ 8 + X ^ 6 - 3 * X ^ 4 - 3 * X ^ 3 + 8 * X ^ 2 + 2 * X - 5
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  let g : (ZMod 2)[X] := X ^ 6 + X ^ 5 + X ^ 4 + X + 1
  u = f * g ∧ Irreducible f ∧ Irreducible g

end TAOCP.S4_6_2.Ex10
