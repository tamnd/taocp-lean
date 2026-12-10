/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-10 [M28]

Let `y₁, y₂` be relatively prime integers with `y₁ + a y₂ ≡ 0 (mod m)` and
`y₁² + y₂² < (4/3)^{1/2} m`, where `m > 0`. Then some integers `u₁, u₂` satisfy
`u₁ + a u₂ ≡ 0 (mod m)`, `u₁ y₂ - u₂ y₁ = m`,
`2|u₁ y₁ + u₂ y₂| ≤ min(u₁² + u₂², y₁² + y₂²)` and `(u₁² + u₂²)(y₁² + y₂²) ≥ m²`; and by
Exercise 4, `ν_2² = min(u₁² + u₂², y₁² + y₂²)`.

Kind: K1.
-/

namespace TAOCP.S3_3_4.Ex10

open TAOCP.S3_3_4

def statement : Prop :=
  ∀ m a y₁ y₂ : ℤ, 0 < m → Int.gcd y₁ y₂ = 1 → m ∣ y₁ + a * y₂ →
    ((y₁ : ℝ) ^ 2 + (y₂ : ℝ) ^ 2 < Real.sqrt (4 / 3) * m) →
    ∃ u₁ u₂ : ℤ, m ∣ u₁ + a * u₂ ∧ u₁ * y₂ - u₂ * y₁ = m ∧
      2 * |u₁ * y₁ + u₂ * y₂| ≤ min (u₁ ^ 2 + u₂ ^ 2) (y₁ ^ 2 + y₂ ^ 2) ∧
      m ^ 2 ≤ (u₁ ^ 2 + u₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) ∧
      (nuSq m a 2 : ℤ) = min (u₁ ^ 2 + u₂ ^ 2) (y₁ ^ 2 + y₂ ^ 2)

end TAOCP.S3_3_4.Ex10
