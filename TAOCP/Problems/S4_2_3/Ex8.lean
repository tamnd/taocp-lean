/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_3

/-!
# Exercise 4.2.3-8 [M28]

Redo exercise 7 for the improved routines of exercises 4 and 5: Program A with a nine-digit
accumulator and Program M with the vertical line of Fig. 4 moved one place to the right. The
relative errors drop to less than `b ^ (-7)` for the sum and less than `(b + 2) b ^ (-8)` for the
product, for eight-digit fractions in base `b` and a nonzero exact result.

Kind: K7.
-/

namespace TAOCP.S4_2_3.Ex8

open TAOCP.S4_2_2

def statement : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    (∀ u v : ℚ, IsFP b 8 u → IsFP b 8 v → u + v ≠ 0 →
      |dadd b 8 1 u v - (u + v)| < (b : ℚ) ^ (-7 : ℤ) * |u + v|) ∧
    (∀ u v : ℚ, IsFP b 8 u → IsFP b 8 v → u ≠ 0 → v ≠ 0 →
      |dmul b 5 8 1 u v - u * v| < ((b : ℚ) + 2) * (b : ℚ) ^ (-8 : ℤ) * |u * v|)

end TAOCP.S4_2_3.Ex8
