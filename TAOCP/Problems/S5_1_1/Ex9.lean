/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-9 [M21]

Show that a permutation is an involution, that is, equal to its inverse, if and only if `b_j = C_j` for every `j`, where `b` is the inversion table and `C_j = c_(a_j)` is the table of exercise 7. The values and the places are numbered from `0`.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex9

open TAOCP.S5_1_1

def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    σ.symm = σ ↔ ∀ j, invTable σ j = invTableFstPos σ j

end TAOCP.S5_1_1.Ex9
