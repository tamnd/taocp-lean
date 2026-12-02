/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_2.Ex14

/-!
# Exercise 6.2.2-14: a solution

The inequality is `ipl_delete'_le`. For the strict case, insert `1, 3, 2, 4` and delete `1`. Without step D1.5 the key `2` moves to the root and the path length is `3`. With the step the tree with root `3` remains, and its path length is `2`.
-/

namespace TAOCP.S6_2_2.Ex14

open TAOCP.S6_2_2

theorem solved : statement :=
  ⟨fun t a => BTree.ipl_delete'_le t a, BTree.ofList [1, 3, 2, 4], 1,
    BTree.isBST_ofList _, by decide⟩

end TAOCP.S6_2_2.Ex14
