/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_2

/-!
# Exercise 6.2.2-14 [22]

Algorithm D can be given the extra step D1.5, which puts the right subtree in the place of the deleted node when its left subtree is empty. The exercise asks to prove that the internal path length of the result is never larger with the step than without it, and to find a case where the step makes it strictly smaller. The statement has both parts: the inequality for every tree and every key, and a search tree and a key where the inequality is strict.

Kind: K3.
-/

namespace TAOCP.S6_2_2.Ex14

open TAOCP.S6_2_2

def statement : Prop :=
  (∀ (t : BTree ℕ) (a : ℕ), (t.delete' a).ipl ≤ (t.delete a).ipl) ∧
    ∃ (t : BTree ℕ) (a : ℕ), t.IsBST ∧ (t.delete' a).ipl < (t.delete a).ipl

end TAOCP.S6_2_2.Ex14
