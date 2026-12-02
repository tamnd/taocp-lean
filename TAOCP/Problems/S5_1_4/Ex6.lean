/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_4

/-!
# Exercise 5.1.4-6 [M26]

Let `w` be an involution of `1, ..., n`, written as a word. The number of fixed points of `w` is the number of columns of odd length in the insertion tableau of `w`. The columns of a tableau given as a list of rows are the rows of its transpose.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex6

def statement : Prop :=
  ∀ (n : ℕ) (w : List ℕ), w.Perm (List.range' 1 n) →
    (∀ i j : ℕ, w[i]? = some (j + 1) → w[j]? = some (i + 1)) →
    ((List.range n).filter fun i => w[i]? = some (i + 1)).length =
      (((rs w).1.transpose).filter fun c => c.length % 2 = 1).length

end TAOCP.S5_1_4.Ex6
