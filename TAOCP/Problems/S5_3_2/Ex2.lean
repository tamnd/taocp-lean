/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_2

/-!
# Exercise 5.3.2-2 [22]

When one record is merged with `n` records, the merging method is an extended binary tree with `n + 1` external nodes. Prove that every extended binary tree with `n + 1` external nodes arises in this way. The statement says that for every such tree `b` there is a comparison tree for merging one record with `n` records that merges correctly and has the shape `b`.

Kind: K1.
-/

namespace TAOCP.S5_3_2.Ex2

def statement : Prop :=
  ∀ (n : ℕ) (b : TAOCP.S5_3_1.BTree), b.leaves = n + 1 →
    ∃ t : TAOCP.S5_3_2.MTree 1 n (List Bool), t.Merges ∧ t.shape = b

end TAOCP.S5_3_2.Ex2
