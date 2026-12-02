/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-17 [M20]

Let `u v ≡ 1 (mod 2 ^ e)`. Explain how to compute an integer `u'` with `u' v ≡ 1 (mod 2 ^ (2 e))`. The statement gives the Newton step as the answer: `u' = u (2 - u v)`.

Kind: K3.
-/

namespace TAOCP.S4_5_2.Ex17

/-- The Newton step for the inverse. -/
def answer (u v : ℤ) : ℤ := u * (2 - u * v)

def statement : Prop :=
  ∀ (e : ℕ) (u v : ℤ), u * v ≡ 1 [ZMOD 2 ^ e] → answer u v * v ≡ 1 [ZMOD 2 ^ (2 * e)]

end TAOCP.S4_5_2.Ex17
