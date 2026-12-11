/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_3

/-!
# Exercise 4.2.3-7 [M30]

Bound the relative errors of the double-precision subroutines of the section, with eight-digit
fractions in base `b`: find `δ₁` and `δ₂` with `|(u ⊕ v) - (u + v)| ≤ δ₁ |u + v|` for Program A
and `|(u ⊗ v) - u v| ≤ δ₂ |u v|` for Program M. The answers are `δ₁ = b - 1` and
`δ₂ = 3 b ^ (-7)`, the second one strict for nonzero operands.

The exercise also asks for a bound `δ₃` for the division subroutine; Program D is not modelled
in `TAOCP/V2/S4_2_3.lean`, so that part is left out.

Kind: K7.
-/

namespace TAOCP.S4_2_3.Ex7

open TAOCP.S4_2_2

def statement : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    (∀ u v : ℚ, IsFP b 8 u → IsFP b 8 v →
      |dadd b 8 0 u v - (u + v)| ≤ ((b : ℚ) - 1) * |u + v|) ∧
    (∀ u v : ℚ, IsFP b 8 u → IsFP b 8 v → u ≠ 0 → v ≠ 0 →
      |dmul b 5 8 0 u v - u * v| < 3 * (b : ℚ) ^ (-7 : ℤ) * |u * v|)

end TAOCP.S4_2_3.Ex7
