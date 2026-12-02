/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-2 [15]

Find the greatest common divisor, modulo `7`, of `u = 3x^6 + x^5 + 4x^4 + 4x^3 + 3x^2 + 4x + 2` and its reverse `v = 2x^6 + 4x^5 + 3x^4 + 4x^3 + 4x^2 + x + 3` (the coefficients read backwards). The statement says that `x^3 + 3x^2 + 4x + 6` divides both polynomials in `(ZMod 7)[x]` and is divisible by every common divisor, so it is the monic greatest common divisor.

Kind: K3.
-/

namespace TAOCP.S4_6_1.Ex2

open Polynomial

def statement : Prop :=
  let u : (ZMod 7)[X] := 3 * X ^ 6 + X ^ 5 + 4 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 4 * X + 2
  let v : (ZMod 7)[X] := 2 * X ^ 6 + 4 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + X + 3
  let g : (ZMod 7)[X] := X ^ 3 + 3 * X ^ 2 + 4 * X + 6
  g ∣ u ∧ g ∣ v ∧ ∀ d : (ZMod 7)[X], d ∣ u → d ∣ v → d ∣ g

end TAOCP.S4_6_1.Ex2
