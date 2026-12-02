/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_2

/-!
# Exercise 5.4.2-4 [M20]

Derive the generating functions (7) of the book for six tapes. Here `a_n` is the number of runs on the first tape and `t_n` the number of runs on all tapes in the perfect distribution of level `n`. The statement says, over the power series with integer coefficients, that `a (z)` times `1 - z - z^2 - z^3 - z^4 - z^5` is `1`, and that `t (z)` times the same polynomial is `5 z + 4 z^2 + 3 z^3 + 2 z^4 + z^5`, where `t (z)` has the terms `t_n z^n` for `n ≥ 1`. This is the book's two fractions with the denominator cleared.

Kind: K1.
-/

namespace TAOCP.S5_4_2.Ex4

open PowerSeries in
def statement : Prop :=
  TAOCP.S5_4_2.aSeries * TAOCP.S5_4_2.denom5 = 1 ∧
    TAOCP.S5_4_2.tSeries * TAOCP.S5_4_2.denom5 =
      C 5 * X + C 4 * X ^ 2 + C 3 * X ^ 3 + C 2 * X ^ 4 + C 1 * X ^ 5

end TAOCP.S5_4_2.Ex4
