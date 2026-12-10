/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-3 [M20]

Show that some number `P` decides primality in the range from 1000 to
1000000 by one gcd: for every `n` in that range, `n` is prime exactly when
`gcd(n, P) = 1`.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex3

def statement : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, 1000 ≤ n → n ≤ 1000000 → (n.Prime ↔ Nat.gcd n P = 1)

end TAOCP.S4_5_4.Ex3
