/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-3 [15]

A binary tree is drawn in which each comparison has a leaf on its left and the next comparison on its right, ending in a comparison with two leaves. Which searching method does it describe, and what are the average numbers of comparisons of a successful and of an unsuccessful search? The tree is sequential search on three keys. The statement says that the tree `TAOCP.S6_2_1.chain3` has three internal nodes, that the mean number of comparisons of a successful search is `2`, and that the mean number for an unsuccessful search, the mean depth of the external nodes, is `9 / 4`. The name of the method is not part of the statement.

Kind: K1.
-/

namespace TAOCP.S6_2_1.Ex3

def statement : Prop :=
  chain3.size = 3 ∧ mean (succDepths chain3) = 2 ∧ mean (BT.extDepths chain3) = 9 / 4

end TAOCP.S6_2_1.Ex3
