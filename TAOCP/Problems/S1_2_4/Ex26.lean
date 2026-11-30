/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-26 [M15]

Let `p` be an odd prime, `a` any integer, and `b = a^((p-1)/2)`. Then `b mod p` is 0, 1 or `p - 1`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex26

def statement : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ a : ℤ, let b := a ^ ((p - 1) / 2)
    b % p = 0 ∨ b % p = 1 ∨ b % p = p - 1

end TAOCP.S1_2_4.Ex26
