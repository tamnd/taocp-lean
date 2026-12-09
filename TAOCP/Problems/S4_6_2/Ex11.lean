/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-11 [22]

Factor the polynomial (22), `u = x ^ 8 + x ^ 6 - 3x ^ 4 - 3x ^ 3 + 8x ^ 2 + 2x - 5`, completely
modulo `5`. The statement gives the answer: modulo `5`,
`u = x (x ^ 2 + 3x + 4)(x ^ 5 + 2x ^ 4 + x ^ 3 + 4x ^ 2 + x + 3)`, with all three factors
irreducible.

Kind: K3.
-/

namespace TAOCP.S4_6_2.Ex11

open Polynomial

def statement : Prop :=
  let u : (ZMod 5)[X] :=
    X ^ 8 + X ^ 6 - 3 * X ^ 4 - 3 * X ^ 3 + 8 * X ^ 2 + 2 * X - 5
  let f : (ZMod 5)[X] := X ^ 2 + 3 * X + 4
  let g : (ZMod 5)[X] := X ^ 5 + 2 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + X + 3
  u = X * f * g ∧ Irreducible (X : (ZMod 5)[X]) ∧ Irreducible f ∧ Irreducible g

end TAOCP.S4_6_2.Ex11
