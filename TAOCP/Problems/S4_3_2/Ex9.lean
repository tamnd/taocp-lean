/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2

/-!
# Exercise 4.3.2-9 [M20]

Show how to get the residues `u_j` back from the mixed-radix digits `v₀, ..., v_{r-1}` of (25),
with arithmetic modulo `m_j` only for `u_j`. The method is Horner's rule modulo `m_j`:
`u_j = (v₀ + m₀ (v₁ + m₁ (⋯ + m_{j-1} v_j))) mod m_j`, reducing modulo `m_j` after each step; the
digits after `v_j` drop out since their weights are multiples of `m_j`. This is
`TAOCP.S4_3_2.toResidue`, and the statement says that it gives the residue modulo `m_j` of the
value (25), for every positive `m_j` with `j < r`.

Kind: K5.
-/

namespace TAOCP.S4_3_2.Ex9

open TAOCP.S4_3_2 in
def statement : Prop :=
  ∀ (m : ℕ → ℕ) (v : ℕ → ℤ) (r j : ℕ), j < r → 0 < m j →
    toResidue m v j = mixedRadix m v r % m j

end TAOCP.S4_3_2.Ex9
