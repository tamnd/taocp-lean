/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Exercise 5.3.1-21 [M21]

The height of an extended binary tree is the largest level of an external node. For an internal node `x`, let `t x` be the number of external nodes below `x`, and let `l x` be its left child, with `t x = 1` for an external node. If `|t x - 2 t (l x)| ≤ 2^⌈lg t x⌉ - t x` at every internal node `x`, then the tree has the least height among the trees with the same number of external nodes. The condition is the predicate `BTree.Cond21`, written in the integers.

Kind: K1.
-/

namespace TAOCP.S5_3_1.Ex21

open TAOCP.S5_3_1

def statement : Prop :=
  ∀ t : BTree, t.Cond21 → ∀ s : BTree, s.leaves = t.leaves → t.height ≤ s.height

end TAOCP.S5_3_1.Ex21
