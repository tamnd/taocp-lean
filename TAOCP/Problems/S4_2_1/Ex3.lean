/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-3 [11]

(K. Zuse, 1936.) In normalized binary floating point arithmetic, a `p`-bit fraction can be kept in
`p - 1` bit positions, if the exponent range is cut down slightly. The reason: every positive
normalized binary `p`-bit fraction has leading bit `1`, so it is `(2 ^ (p - 1) + k) / 2 ^ p` for a
unique `(p - 1)`-bit number `k`, and the stored bits are those of `k`. The statement is this
description of the positive normalized fractions; the sign is stored apart, and the exponent range
loses its smallest value, which is then used for the number zero (this last part is not
formalized).

Kind: K1.
-/

namespace TAOCP.S4_2_1.Ex3

def statement : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ f : ℝ,
    -- `p - 1` is a true difference since `1 ≤ p`
    (Normalized 2 p f ∧ 0 < f) ↔ ∃ k : ℕ, k < 2 ^ (p - 1) ∧ f = (2 ^ (p - 1) + k) / 2 ^ p

end TAOCP.S4_2_1.Ex3
