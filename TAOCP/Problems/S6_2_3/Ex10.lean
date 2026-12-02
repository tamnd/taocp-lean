/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_3

/-!
# Exercise 6.2.3-10 [27]

The shape of a balanced tree is determined by the list of its balance factors in symmetric order. The statement is the uniqueness: two balanced trees with the same list of balance factors have the same shape. The trees carry the label `()`, so equality of trees is equality of shapes. The balance factor of a node is the height of its right subtree minus the height of its left subtree.

Kind: K1.
-/

namespace TAOCP.S6_2_3.Ex10

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

def statement : Prop :=
  ∀ t₁ t₂ : BTree Unit, IsBalanced t₁ → IsBalanced t₂ → bfList t₁ = bfList t₂ → t₁ = t₂

end TAOCP.S6_2_3.Ex10
