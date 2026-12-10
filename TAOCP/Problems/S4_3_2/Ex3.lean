/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-3 [M26]

The Chinese remainder theorem for moduli that need not be coprime. Let `m₁, ..., m_r` be positive
and let `m` be their least common multiple. If `u_i ≡ u_j (modulo gcd(m_i, m_j))` for all `i` and
`j`, then for every integer `a` exactly one integer `u` with `a ≤ u < a + m` satisfies
`u ≡ u_j (modulo m_j)` for all `j`. If the condition fails, no integer at all satisfies these
congruences, so in particular none lies in `[a, a + m)`.

The condition is stated for all pairs `i, j`; the pairs with `i = j` hold trivially and the
condition is symmetric, so this is the same as asking it for `i < j`.

Kind: K1.
-/

namespace TAOCP.S4_3_2.Ex3

def statement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℕ) (a : ℤ) (u : Fin r → ℤ), (∀ j, 0 < m j) →
    ((∀ i j, u i ≡ u j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) →
      ∃! x : ℤ, a ≤ x ∧ x < a + (Finset.univ.lcm m : ℕ) ∧ ∀ j, x ≡ u j [ZMOD (m j : ℤ)]) ∧
    (¬ (∀ i j, u i ≡ u j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) →
      ¬ ∃ x : ℤ, ∀ j, x ≡ u j [ZMOD (m j : ℤ)])

end TAOCP.S4_3_2.Ex3
