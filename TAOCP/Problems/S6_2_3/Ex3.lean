/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_3

/-!
# Exercise 6.2.3-3 [M25]

At most `(φ - 1) N` of the `N` internal nodes of a balanced tree have a nonzero balance factor, where `φ` is the golden ratio. A node has a nonzero balance factor when its two subtrees have different heights, and the count is compared with `(φ - 1) N` in `ℝ`.

Kind: K1.
-/

namespace TAOCP.S6_2_3.Ex3

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

def statement : Prop :=
  ∀ t : BTree ℕ, IsBalanced t →
    (unbalancedCount t : ℝ) ≤ (Real.goldenRatio - 1) * (size t : ℝ)

end TAOCP.S6_2_3.Ex3
