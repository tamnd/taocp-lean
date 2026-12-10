/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-35 [M25]

Williams's variant of Rabin's scheme. Let `N = p q` with primes `p` and `q`,
`p mod 8 = 3` and `q mod 8 = 7`. Prove that the Jacobi symbols satisfy
`(-1/N) = -(2/N)`. The second half of the exercise, the design of an
encoding scheme without ambiguity, is not a statement and is left out.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex35

def statement : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p % 8 = 3 → q % 8 = 7 →
    jacobiSym (-1) (p * q) = -jacobiSym 2 (p * q)

end TAOCP.S4_5_4.Ex35
