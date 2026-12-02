/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Exercise 5.3.1-25 [11]

Suppose a sorting procedure for seven elements reached the least possible external path length of a binary tree with `7! = 5040` external nodes. Then exactly `1888` external nodes are on level 13, and the other `3152` are on level 12.

Kind: K3.
-/

namespace TAOCP.S5_3_1.Ex25

open TAOCP.S5_3_1

def statement : Prop :=
  ∀ t : BTree, t.leaves = 5040 → (∀ s : BTree, s.leaves = t.leaves → t.epl ≤ s.epl) →
    t.depths.count 13 = 1888 ∧ t.depths.count 12 = 3152

end TAOCP.S5_3_1.Ex25
