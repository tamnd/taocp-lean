/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-12 [M25]

Prove that the normalization phase of floating point division never has rounding overflow. In
Algorithm M for division the raw pair passed to Algorithm N, with at most one left shift, is
`(e_u - e_v + q + 1, (f_u / b) / f_v)`.

Kind: K1.
-/

namespace TAOCP.S4_2_1.Ex12

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → ∀ (q : ℤ) (u v : ℤ × ℝ), Normalized b p u.2 → Normalized b p v.2 →
    ¬ RoundingOverflow b p 1 (u.1 - v.1 + q + 1, u.2 / b / v.2)

end TAOCP.S4_2_1.Ex12
