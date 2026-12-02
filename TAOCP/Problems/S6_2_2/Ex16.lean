/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_2

/-!
# Exercise 6.2.2-16 [22]

Is deletion by Algorithm D commutative? The answer is yes. The statement is that for every binary search tree and every two different keys that are both in the tree, deleting the first and then the second gives the same tree as deleting the second and then the first.

Kind: K3.
-/

namespace TAOCP.S6_2_2.Ex16

open TAOCP.S6_2_2 BTree

def statement : Prop :=
  ∀ (t : BTree ℕ) (x y : ℕ), t.IsBST → x ≠ y → x ∈ t.keys → y ∈ t.keys →
    (t.delete x).delete y = (t.delete y).delete x

end TAOCP.S6_2_2.Ex16
