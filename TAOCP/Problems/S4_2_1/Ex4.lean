/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-4 [16]

With `b = 10` and `p = 8`, compute by Algorithm A the sums `(50, +.98765432) ⊕ (49, +.33333333)`,
`(53, -.99987654) ⊕ (54, +.10000000)` and `(45, -.50000001) ⊕ (54, +.10000000)`. The results are
`(51, +.10209877)`, `(50, +.12346000)` and `(53, +.99999999)`. Fractions are written as integers
over `10 ^ 8`.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex4

def statement : Prop :=
  addA 10 8 ((50 : ℤ), (98765432 / 10 ^ 8 : ℚ)) (49, 33333333 / 10 ^ 8) =
      (51, 10209877 / 10 ^ 8) ∧
    addA 10 8 ((53 : ℤ), (-99987654 / 10 ^ 8 : ℚ)) (54, 10000000 / 10 ^ 8) =
      (50, 12346000 / 10 ^ 8) ∧
    addA 10 8 ((45 : ℤ), (-50000001 / 10 ^ 8 : ℚ)) (54, 10000000 / 10 ^ 8) =
      (53, 99999999 / 10 ^ 8)

end TAOCP.S4_2_1.Ex4
