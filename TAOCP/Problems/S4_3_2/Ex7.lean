/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2

/-!
# Exercise 4.3.2-7 [M21]

Show that the digits of Garner's conversion (24) can also be computed as
`v_j = (u_j - (v₀ + m₀ (v₁ + m₁ (⋯ + m_{j-2} v_{j-1})))) C_j mod m_j`, with the single constant
`C_j = c_{0j} c_{1j} ⋯ c_{(j-1)j}` in place of the `j` constants `c_{ij}`; then compare the two
versions for a computer. Indices start at `0`. The nested sum is the value (25) of the first `j`
digits, `TAOCP.S4_3_2.mixedRadix m v j`. The statement covers the identity, for a positive modulus
`m_j` and constants with `c_{ij} m_i ≡ 1 (modulo m_j)` for `i < j`; the comparison is a discussion
and is not stated.

Kind: K7.
-/

namespace TAOCP.S4_3_2.Ex7

open TAOCP.S4_3_2 in
def statement : Prop :=
  ∀ (m : ℕ → ℕ) (c : ℕ → ℕ → ℤ) (u : ℕ → ℤ) (j : ℕ), 0 < m j →
    (∀ i < j, c i j * m i ≡ 1 [ZMOD m j]) →
    garner m c u j = ((u j - mixedRadix m (garner m c u) j) * ∏ i ∈ Finset.range j, c i j) % m j

end TAOCP.S4_3_2.Ex7
