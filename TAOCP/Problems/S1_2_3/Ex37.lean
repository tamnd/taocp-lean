/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-37 [M24]

The determinant of Vandermonde's matrix of the section, with the entry `x_j^i` in row `i` and column `j`, is the product of the `x_j` times the product of `x_j - x_i` over `i < j`. The rows and the columns are `Fin n`, so the row `i` has the power `i + 1`.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex37

def statement : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin n → R),
    (Matrix.of fun i j : Fin n => x j ^ (i.val + 1)).det =
      (∏ j, x j) * ∏ j, ∏ i ∈ Finset.univ.filter (· < j), (x j - x i)

end TAOCP.S1_2_3.Ex37
