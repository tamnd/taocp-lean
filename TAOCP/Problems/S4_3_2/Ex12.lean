/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-12 [M10]

For `0 ≤ u, v < m`, the true sum `u + v` overflows the range `[0, m)` of the modular representation
exactly when the modular sum `(u + v) mod m` is less than `u`. So detecting overflow is as hard as
comparing two numbers.

Kind: K1.
-/

namespace TAOCP.S4_3_2.Ex12

def statement : Prop :=
  ∀ m u v : ℕ, u < m → v < m → (m ≤ u + v ↔ (u + v) % m < u)

end TAOCP.S4_3_2.Ex12
