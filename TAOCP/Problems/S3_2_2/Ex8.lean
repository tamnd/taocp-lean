/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-8 [M39]

Prove that the quadratic congruential sequence `X_{n+1} = (d X_n^2 + a X_n + c) mod m` has
period length `m` exactly when the following hold (`QuadConditions`):
`c` is prime to `m`; `d` is a multiple of every odd prime `p` dividing `m` and `a ≡ 1` modulo
such `p`; `d` is even and `d ≡ a - 1` modulo 4 when 4 divides `m`, and `d ≡ a - 1` modulo 2
when 2 divides `m`; and `d ≢ 3c` modulo 9 when 9 divides `m`.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex8

def statement : Prop :=
  ∀ m d a c x₀ : ℕ, x₀ < m → (period (qcg m d a c x₀) = m ↔ QuadConditions m d a c)

end TAOCP.S3_2_2.Ex8
