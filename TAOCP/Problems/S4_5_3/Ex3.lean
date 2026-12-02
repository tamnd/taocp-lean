/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_3

/-!
# Exercise 4.5.3-3 [M21]

Find the determinant of the `n` by `n` matrix with `x_1, ..., x_n` on the diagonal, `1` just above the diagonal and `-1` just below it. The statement says that the determinant is the continuant `K_n(x_1, ..., x_n)`, which is `TAOCP.S4_5_3.cont` of the list of the diagonal entries.

Kind: K1.
-/

namespace TAOCP.S4_5_3.Ex3

def statement : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℤ),
    (Matrix.of fun i j : Fin n =>
      if i = j then x i else if (j : ℕ) = (i : ℕ) + 1 then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0).det
      = cont (List.ofFn x)

end TAOCP.S4_5_3.Ex3
