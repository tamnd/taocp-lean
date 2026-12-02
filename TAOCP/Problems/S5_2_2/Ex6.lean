/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_2

/-!
# Exercise 5.2.2-6 [M22]

The number of passes of the bubble sort of a permutation is one more than the largest amount by which a value lies to the right of its home place, that is, one more than the maximum of `pos i - i` over the values `i` (and at least `0`).

Kind: K3.
-/

namespace TAOCP.S5_2_2.Ex6

open Finset

/-- For a list `l` that is a rearrangement of `0, ..., n - 1`, the number of passes, counting the last pass without exchange, is `1 + max (idxOf i - i)`, where the truncated difference stands for the maximum with `0`. -/
def statement : Prop :=
  ∀ (n : ℕ) (l : List ℕ), l.Perm (List.range n) →
    passes id l = 1 + (range n).sup (fun i => l.idxOf i - i)

end TAOCP.S5_2_2.Ex6
