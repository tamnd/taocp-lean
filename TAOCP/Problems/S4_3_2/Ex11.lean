/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-11 [M23]

Let the moduli `m₁, ..., m_r` be odd and let `u` be even. Find a fast way to get the residues of
`u / 2` from the residues `u_j = u mod m_j` with modular arithmetic. The method: halve `u_j` when it
is even, and halve `u_j + m_j` otherwise. The statement says that this gives `(u / 2) mod m_j` for
every `j`. The divisions by `2` are exact: `u` is even, and so is `u_j` or `u_j + m_j` in the branch
where it is halved.

Kind: K5.
-/

namespace TAOCP.S4_3_2.Ex11

def statement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℕ) (u : ℕ), (∀ j, m j % 2 = 1) → u % 2 = 0 →
    ∀ j, (u / 2) % m j =
      if u % m j % 2 = 0 then u % m j / 2 else (u % m j + m j) / 2

end TAOCP.S4_3_2.Ex11
