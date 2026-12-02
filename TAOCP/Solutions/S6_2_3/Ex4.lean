/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_3.Ex4

/-!
The witness has 20 nodes, a perfect right subtree of height 4 and a left subtree of 4 nodes. Its internal path length is 57, against 56 for the Fibonacci tree of height 6. Both facts are checked by `decide`.
-/

namespace TAOCP.S6_2_3.Ex4

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

/-- A balanced tree with 20 nodes and internal path length 57. -/
def witness : BTree Unit :=
  node (node (node nil () nil) () (node nil () (node nil () nil))) () (perfect 4)

theorem solved : statement := by
  intro h
  have := h 6 witness (by decide) (by decide)
  exact absurd this (by decide)

end TAOCP.S6_2_3.Ex4
