/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.3-3 [M20]

Show that no addition in Program M can overflow. With the byte size `b` and the word size
`w = b ^ 5`, let `m₁, l₁, m₂, l₂ < w` be the magnitudes of the words `u_m, u_l, v_m, v_l` and
`e₁, e₂ < b ^ 2` the two-byte exponent fields. The program forms these sums, and each is less
than `w`:

* the sum `e₁ + e₂` of the exponents;
* the sum `⌊a / b⌋ + ⌊t / b⌋`, where `a = ⌊m₂ l₁ / w⌋` and `t = ⌊m₁ l₂ / w⌋` are the high
  words of the two cross products;
* the sum `S = ⌊L / b⌋ + (⌊a / b⌋ + ⌊t / b⌋)`, where `m₁ m₂ = H w + L` with `0 ≤ L < w`;
* the final sum `H + ⌊S / b ^ 4⌋`.

All divisions are floor divisions of natural numbers, which is what the shift instructions of
MIX compute, so the truncation in `/` and `%` is intended. MIX bytes hold at least 64 values.

Kind: K1.
-/

namespace TAOCP.S4_2_3.Ex3

def statement : Prop :=
  ∀ b : ℕ, 64 ≤ b → ∀ m₁ l₁ m₂ l₂ e₁ e₂ : ℕ,
    m₁ < b ^ 5 → l₁ < b ^ 5 → m₂ < b ^ 5 → l₂ < b ^ 5 → e₁ < b ^ 2 → e₂ < b ^ 2 →
      e₁ + e₂ < b ^ 5 ∧
      m₂ * l₁ / b ^ 5 / b + m₁ * l₂ / b ^ 5 / b < b ^ 5 ∧
      m₁ * m₂ % b ^ 5 / b + (m₂ * l₁ / b ^ 5 / b + m₁ * l₂ / b ^ 5 / b) < b ^ 5 ∧
      m₁ * m₂ / b ^ 5 +
        (m₁ * m₂ % b ^ 5 / b + (m₂ * l₁ / b ^ 5 / b + m₁ * l₂ / b ^ 5 / b)) / b ^ 4 < b ^ 5

end TAOCP.S4_2_3.Ex3
