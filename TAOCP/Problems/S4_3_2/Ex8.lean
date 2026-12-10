/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2

/-!
# Exercise 4.3.2-8 [M21]

Prove that the number `u` given by the digits (24) of Garner's conversion and the mixed-radix
value (25) satisfies the congruences (26): `u ≡ u_j (modulo m_j)` for every `j`. Indices start at
`0`, there are `r` moduli, each positive, and the constants satisfy `c_{ij} m_i ≡ 1 (modulo m_j)`
for `i < j < r`.

Kind: K1.
-/

namespace TAOCP.S4_3_2.Ex8

open TAOCP.S4_3_2 in
def statement : Prop :=
  ∀ (r : ℕ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℤ) (u : ℕ → ℤ), (∀ j < r, 0 < m j) →
    (∀ i j, i < j → j < r → c i j * m i ≡ 1 [ZMOD m j]) →
    ∀ j < r, mixedRadix m (garner m c u) r ≡ u j [ZMOD m j]

end TAOCP.S4_3_2.Ex8
