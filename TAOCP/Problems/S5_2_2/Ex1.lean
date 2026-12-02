/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.2.2-1 [M20]

Exchanging the entries of an inverted pair of places never increases the number of inversions of a permutation.

Kind: K3.
-/

namespace TAOCP.S5_2_2.Ex1

open TAOCP.S5_1_1

/-- If `i < j` and `σ j < σ i`, then exchanging the entries at the places `i` and `j` gives a permutation `σ * swap i j` with at most as many inversions. -/
def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n),
    i < j → σ j < σ i → inv (σ * Equiv.swap i j) ≤ inv σ

end TAOCP.S5_2_2.Ex1
