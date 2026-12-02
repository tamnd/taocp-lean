/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_3

/-!
# Exercise 6.2.3-5 [M25]

Insert the keys `2, 3, ..., N + 1` in increasing order by Algorithm A into the tree that holds only the key `1`. The claim is that the tree obtained is always optimum, that is, no binary tree with the same number of nodes has a smaller internal path length. The book answer is that the claim holds. Here `n` insertions are made, so the tree has `n + 1` nodes.

Kind: K2.
-/

namespace TAOCP.S6_2_3.Ex5

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

def statement : Prop :=
  ∀ n : ℕ, ∀ t : BTree ℕ,
    size t = size ((List.range n).foldl (fun s i => ins (i + 2) s) (node nil 1 nil)) →
    ipl ((List.range n).foldl (fun s i => ins (i + 2) s) (node nil 1 nil)) ≤ ipl t

end TAOCP.S6_2_3.Ex5
