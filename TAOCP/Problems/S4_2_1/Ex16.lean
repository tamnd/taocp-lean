/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-16 [HM21]

(Robert L. Smith.) Give an algorithm for the real and imaginary parts of `(a + b i) / (c + d i)`
from real `a`, `b`, `c`, `d` with `c + d i ≠ 0`, without forming `c ^ 2 + d ^ 2`, which can
overflow even when `|c|` or `|d|` is near the square root of the largest floating point value.
The answer is `smith` of the section file: if `|d| ≤ |c|`, with `r = d / c` and `s = c + r d`,
take `x = (a + b r) / s` and `y = (b - a r) / s`; otherwise exchange the roles of `c` and `d`. The
statement checks the formulas with exact operations: they give the quotient. The floating point
version replaces each operation by its rounded counterpart.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex16

def statement : Prop :=
  ∀ a b c d : ℝ, (c ≠ 0 ∨ d ≠ 0) →
    ((smith a b c d).1 : ℂ) + ((smith a b c d).2 : ℂ) * Complex.I =
      (a + b * Complex.I) / (c + d * Complex.I)

end TAOCP.S4_2_1.Ex16
