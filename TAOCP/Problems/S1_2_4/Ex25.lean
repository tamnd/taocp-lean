/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-25 [M02]

For a prime `p` and any integer `a`, Theorem F gives `a^(p-1) mod p = [a is not a multiple of p]`. The bracket is `iverson` of `TAOCP/Notation`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex25

def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a : ℤ, a ^ (p - 1) % p = iverson (¬ (p : ℤ) ∣ a)

end TAOCP.S1_2_4.Ex25
