/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-9 [M24]

(W. M. Kahan.) Suppose that exponent underflow silently replaces a result by zero. With excess
`0`, eight-digit floating decimal numbers and exponents `-50 ≤ e < 50`, find positive `a`, `b`,
`c`, `d`, `y` for which Eq. (11) holds: `(a ⊗ y ⊕ b) ⊘ (c ⊗ y ⊕ d)` is about `2/3` while
`(a ⊕ b ⊘ y) ⊘ (c ⊕ d ⊘ y) = 1`. Every operation is `roundFlush 10 8 (-50)`, rounding to eight
digits with results below the smallest normalized magnitude `10 ^ (-51)` replaced by `0`. The
statement asks for the first quotient to be `.66666667`, which is `2/3` rounded to eight digits.
One answer is `a = c = 10 ^ (-51)`, `b = 2 × 10 ^ (-42)`, `d = 8 × 10 ^ (-42)`, `y = 10 ^ 10`.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex9

/-- A positive number `f × 10 ^ e` with `-50 ≤ e < 50` and `f` a normalized eight-digit decimal
fraction. -/
def Rep (x : ℚ) : Prop :=
  0 < x ∧ ∃ (e : ℤ) (f : ℚ), -50 ≤ e ∧ e < 50 ∧ Normalized 10 8 f ∧ x = f * 10 ^ e

/-- An operation's exact result, rounded with underflow replaced by zero. -/
def fl (x : ℚ) : ℚ := roundFlush 10 8 (-50) x

def statement : Prop :=
  ∃ a b c d y : ℚ, Rep a ∧ Rep b ∧ Rep c ∧ Rep d ∧ Rep y ∧
    fl (fl (fl (a * y) + b) / fl (fl (c * y) + d)) = 66666667 / 10 ^ 8 ∧
    fl (fl (a + fl (b / y)) / fl (c + fl (d / y))) = 1

end TAOCP.S4_2_1.Ex9
