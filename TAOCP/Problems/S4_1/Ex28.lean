/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_1

/-!
# Exercise 4.1-28 [M24]

Show that every nonzero Gaussian integer `a + b i` has exactly one "revolving binary
representation" `(1 + i) ^ e₀ + i (1 + i) ^ e₁ - (1 + i) ^ e₂ - i (1 + i) ^ e₃ + ... +
i ^ r (1 + i) ^ e_r` with `e₀ < e₁ < ... < e_r`.

The value of the exponent list `[e₀, ..., e_r]` is `revolving`. Gaussian integers are
`GaussianInt`. The empty list has value `0`, so for a nonzero number the list in the statement has
at least one entry.

Kind: K3.
-/

namespace TAOCP.S4_1.Ex28

def statement : Prop :=
  ∀ z : GaussianInt, z ≠ 0 → ∃! es : List ℕ, es.Pairwise (· < ·) ∧ revolving es = z

end TAOCP.S4_1.Ex28
