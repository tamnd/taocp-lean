/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_1

/-!
# Exercise 4.1-27 [M21]

Show that every nonzero integer has exactly one "reversing binary representation"
`2 ^ e₀ - 2 ^ e₁ + 2 ^ e₂ - ... + (-1) ^ r 2 ^ e_r` with `e₀ < e₁ < ... < e_r`.

The value of the exponent list `[e₀, ..., e_r]` is `reversing`. The empty list has value `0`, so
for a nonzero integer the list in the statement has at least one entry.

Kind: K3.
-/

namespace TAOCP.S4_1.Ex27

def statement : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∃! es : List ℕ, es.Pairwise (· < ·) ∧ reversing es = n

end TAOCP.S4_1.Ex27
