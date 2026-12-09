/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-25 [M25]

Factor `x ^ 5 + x ^ 4 + x ^ 2 + x + 2` completely over the rational numbers. The statement gives
the answer: it is `(x ^ 2 + x + 1)(x ^ 3 - x + 2)`, and both factors are irreducible over `ℚ`.

Kind: K3.
-/

namespace TAOCP.S4_6_2.Ex25

open Polynomial

def statement : Prop :=
  (X ^ 5 + X ^ 4 + X ^ 2 + X + 2 : ℚ[X]) = (X ^ 2 + X + 1) * (X ^ 3 - X + 2) ∧
    Irreducible (X ^ 2 + X + 1 : ℚ[X]) ∧ Irreducible (X ^ 3 - X + 2 : ℚ[X])

end TAOCP.S4_6_2.Ex25
