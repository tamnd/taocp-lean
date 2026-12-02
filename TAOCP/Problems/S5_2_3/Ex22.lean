/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_3

/-!
# Exercise 5.2.3-22 [20]

Which permutations of `{1, 2, 3, 4, 5}` does the heap creation phase of Algorithm H turn into `5 3 4 1 2`? There are fifteen, and the statement lists them. A permutation, written as a list, is put in the places `1` to `5`, and `heapify` is the heap creation phase.

Kind: K1.
-/

namespace TAOCP.S5_2_3.Ex22

def statement : Prop :=
  ∀ l ∈ ([1, 2, 3, 4, 5] : List ℕ).permutations',
    TAOCP.S5_2_3.toList (TAOCP.S5_2_3.heapify (TAOCP.S5_2_3.ofList 0 l) 5).1 5 = [5, 3, 4, 1, 2] ↔
      l ∈ ([[5, 3, 4, 1, 2], [5, 1, 4, 3, 2], [5, 2, 4, 1, 3],
            [3, 5, 4, 1, 2], [3, 1, 4, 5, 2], [3, 2, 4, 1, 5],
            [4, 3, 5, 1, 2], [4, 1, 5, 3, 2], [4, 2, 5, 1, 3],
            [1, 5, 4, 3, 2], [1, 3, 4, 5, 2], [1, 2, 4, 3, 5],
            [2, 5, 4, 1, 3], [2, 1, 4, 5, 3], [2, 3, 4, 1, 5]] : List (List ℕ))

end TAOCP.S5_2_3.Ex22
