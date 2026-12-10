/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-4 [M23]

Let `u₁₁, u₁₂, u₂₁, u₂₂` be integers with `u₁₁ + a u₁₂ ≡ u₂₁ + a u₂₂ ≡ 0 (mod m)` and
`u₁₁ u₂₂ - u₂₁ u₁₂ = m`, where `m > 0`.

(a) Every integer solution of `y₁ + a y₂ ≡ 0 (mod m)` is
`(y₁, y₂) = (x₁ u₁₁ + x₂ u₂₁, x₁ u₁₂ + x₂ u₂₂)` for some integers `x₁, x₂`.

(b) If moreover `2|u₁₁ u₂₁ + u₁₂ u₂₂| ≤ u₁₁² + u₁₂² ≤ u₂₁² + u₂₂²`, then `(u₁₁, u₁₂)` has the
least value of `y₁² + y₂²` over all nonzero solutions.

Kind: K1.
-/

namespace TAOCP.S3_3_4.Ex4

def statement : Prop :=
  ∀ m a u₁₁ u₁₂ u₂₁ u₂₂ : ℤ, 0 < m → m ∣ u₁₁ + a * u₁₂ → m ∣ u₂₁ + a * u₂₂ →
    u₁₁ * u₂₂ - u₂₁ * u₁₂ = m →
    (∀ y₁ y₂ : ℤ, m ∣ y₁ + a * y₂ →
      ∃ x₁ x₂ : ℤ, y₁ = x₁ * u₁₁ + x₂ * u₂₁ ∧ y₂ = x₁ * u₁₂ + x₂ * u₂₂) ∧
    (2 * |u₁₁ * u₂₁ + u₁₂ * u₂₂| ≤ u₁₁ ^ 2 + u₁₂ ^ 2 → u₁₁ ^ 2 + u₁₂ ^ 2 ≤ u₂₁ ^ 2 + u₂₂ ^ 2 →
      ∀ y₁ y₂ : ℤ, m ∣ y₁ + a * y₂ → (y₁ ≠ 0 ∨ y₂ ≠ 0) → u₁₁ ^ 2 + u₁₂ ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2)

end TAOCP.S3_3_4.Ex4
