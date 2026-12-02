/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Exercise 5.3.1-20 [M26]

An extended binary tree has minimum external path length among the trees with the same number of external nodes if and only if there is a level `l` such that all external nodes are on level `l` or level `l + 1`. A tree whose external nodes are all on one level is the case of no node on level `l + 1`.

Kind: K1.
-/

namespace TAOCP.S5_3_1.Ex20

open TAOCP.S5_3_1

def statement : Prop :=
  ∀ t : BTree, (∀ s : BTree, s.leaves = t.leaves → t.epl ≤ s.epl) ↔
    ∃ l : ℕ, ∀ d ∈ t.depths, d = l ∨ d = l + 1

end TAOCP.S5_3_1.Ex20
