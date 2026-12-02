/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_3

/-!
# Exercise 4.5.3-4 [M20]

Prove Eq. (8): `K_n(x_1, ..., x_n) K_n(x_2, ..., x_{n+1}) - K_{n+1}(x_1, ..., x_{n+1}) K_{n-1}(x_2, ..., x_n) = (-1)^n` for `n ≥ 1`. In the statement the variables `x_2, ..., x_{n+1}` are the nonempty list `ys` of length `n`, and `x_1` is `x`. The continuant `K` is `TAOCP.S4_5_3.cont`. The subtraction is in `ℤ`.

Kind: K1.
-/

namespace TAOCP.S4_5_3.Ex4

def statement : Prop :=
  ∀ (x : ℤ) (ys : List ℤ), ys ≠ [] →
    cont (x :: ys).dropLast * cont ys - cont (x :: ys) * cont ys.dropLast = (-1) ^ ys.length

end TAOCP.S4_5_3.Ex4
