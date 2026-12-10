/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-8 [20]

Find normalized eight-digit floating decimal numbers `u` and `v`, with exponents in the range
`0 ≤ e < 100`, whose sum by Algorithm A has (a) exponent underflow, (b) exponent overflow. Since
exponents are unbounded in the model, underflow means a nonzero result with exponent below `0`,
and overflow means a result with exponent at least `100`. One answer is
`(06, +.12345679) ⊕ (06, -.12345678)` and `(99, +.87654321) ⊕ (99, +.87654321)`.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex8

/-- A normalized eight-digit decimal number with exponent in `[0, 100)`. -/
def Admissible (u : ℤ × ℚ) : Prop := 0 ≤ u.1 ∧ u.1 < 100 ∧ Normalized 10 8 u.2

def statement : Prop :=
  (∃ u v : ℤ × ℚ, Admissible u ∧ Admissible v ∧
      (addA 10 8 u v).2 ≠ 0 ∧ (addA 10 8 u v).1 < 0) ∧
    ∃ u v : ℤ × ℚ, Admissible u ∧ Admissible v ∧ 100 ≤ (addA 10 8 u v).1

end TAOCP.S4_2_1.Ex8
