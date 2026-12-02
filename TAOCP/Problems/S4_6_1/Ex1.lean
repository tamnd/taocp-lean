/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.1-1 [10]

Pseudo-divide `u = x^6 + x^5 - x^4 + 2x^3 + 3x^2 - x + 2` by `v = 2x^3 + 2x^2 - x + 3` over the integers. The leading coefficient of `v` is `2` and `m - n + 1 = 4`, so the pseudo-quotient `q` and pseudo-remainder `r` are the polynomials with `2^4 u = q v + r` and `deg r < 3`. The statement says that the only such pair is `q = 8x^3 - 4x + 8`, `r = 28x^2 + 4x + 8`.

Kind: K3.
-/

namespace TAOCP.S4_6_1.Ex1

open Polynomial

def statement : Prop :=
  ∀ q r : ℤ[X],
    (2 : ℤ[X]) ^ 4 *
        (X ^ 6 + X ^ 5 - X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 - X + 2) =
      q * (2 * X ^ 3 + 2 * X ^ 2 - X + 3) + r →
    r.degree < 3 →
    q = 8 * X ^ 3 - 4 * X + 8 ∧ r = 28 * X ^ 2 + 4 * X + 8

end TAOCP.S4_6_1.Ex1
