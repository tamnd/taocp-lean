/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-7 [M20]

When `a = 1 + b` satisfies the conditions of Theorem 3.2.1.2A, it is prime to `m`, so it has an inverse modulo `m`. Express the inverse simply in terms of `b`. The statement says that, for `m > 0` and `b` divisible by every prime factor of `m`, with `s` the potency of `1 + b`, the integer `1 - b + b ^ 2 - ⋯ + (-b) ^ (s - 1)` is an inverse of `1 + b` modulo `m`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_3.Ex7

def statement : Prop :=
  ∀ m b : ℕ, 0 < m → (∀ p, p.Prime → p ∣ m → p ∣ b) →
    ((b : ℤ) + 1) * ∑ j ∈ Finset.range (potency m (b + 1)), (-(b : ℤ)) ^ j ≡ 1 [ZMOD m]

end TAOCP.S3_2_1_3.Ex7
