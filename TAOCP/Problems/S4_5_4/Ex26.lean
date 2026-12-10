/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-26 [M25]

Pocklington's test (1914). Let `N = f r + 1` with `0 < r ≤ f + 1`. Suppose
that for every prime `p` dividing `f` there is an integer `x_p` with
`x_p^(N-1) mod N = 1` and `gcd(x_p^((N-1)/p) - 1, N) = 1`. Prove that `N` is
prime. The exponents are natural numbers: `N - 1 = f r` does not truncate,
and `(N - 1)/p` is exact since `p` divides `f`. The base and the gcd live in
the integers.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex26

def statement : Prop :=
  ∀ N f r : ℕ, N = f * r + 1 → 0 < r → r ≤ f + 1 →
    (∀ p, p.Prime → p ∣ f → ∃ x : ℤ,
      x ^ (N - 1) % (N : ℤ) = 1 ∧ Int.gcd (x ^ ((N - 1) / p) - 1) N = 1) → N.Prime

end TAOCP.S4_5_4.Ex26
