/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_3

/-!
# Exercise 4.5.3-2 [M21]

Find the product of the matrices `[[x_j, 1], [1, 0]]` for `j = 1, ..., n`. The statement says that, for a nonempty list `x_1, ..., x_n`, the product has the entries `K_n(x_1, ..., x_n)`, `K_{n-1}(x_1, ..., x_{n-1})`, `K_{n-1}(x_2, ..., x_n)` and `K_{n-2}(x_2, ..., x_{n-1})`, with the convention `K_{-1} = 0` for the last one when `n = 1`. The continuant `K` is `TAOCP.S4_5_3.cont`.

Kind: K1.
-/

namespace TAOCP.S4_5_3.Ex2

def statement : Prop :=
  ∀ (x : ℤ) (xs : List ℤ),
    ((x :: xs).map fun y : ℤ => (!![y, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)).prod =
      !![cont (x :: xs), cont (x :: xs).dropLast;
        cont xs, if xs = [] then 0 else cont xs.dropLast]

end TAOCP.S4_5_3.Ex2
