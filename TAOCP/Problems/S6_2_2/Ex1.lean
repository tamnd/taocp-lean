/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_2

/-!
# Exercise 6.2.2-1 [15]

Algorithm T is written for a tree with at least one node. The exercise asks for the change that makes it work for the empty tree too. The formal core is that the pure search and insertion of the section already do the right thing on the empty tree: a search in it fails, and insertion into it gives a tree with one node and two empty subtrees.

Kind: K3.
-/

namespace TAOCP.S6_2_2.Ex1

open TAOCP.S6_2_2

def statement : Prop :=
  ∀ x : ℕ, (BTree.nil : BTree ℕ).search x = false ∧
    (BTree.nil : BTree ℕ).insert x = BTree.node BTree.nil x BTree.nil

end TAOCP.S6_2_2.Ex1
