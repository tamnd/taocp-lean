/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-38 [M25]

The determinant of Cauchy's matrix, with the entry `1/(x_i + y_j)`, is the product of `(x_j - x_i)(y_j - y_i)` over `i < j`, divided by the product of `x_i + y_j` over all `i` and `j`. The statement takes `x_i + y_j ≠ 0` for all `i` and `j`.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex38

def statement : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (x y : Fin n → K), (∀ i j, x i + y j ≠ 0) →
    (Matrix.of fun i j : Fin n => 1 / (x i + y j)).det =
      (∏ j, ∏ i ∈ Finset.univ.filter (· < j), (x j - x i) * (y j - y i)) / ∏ i, ∏ j, (x i + y j)

end TAOCP.S1_2_3.Ex38
