/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_3

/-!
# Exercise 6.2.3-24 [M22]

Strengthen the weight-balance condition so that at every internal node the ratio of left weight to right weight lies strictly between `1/2` and `2`, the weight of a subtree being its number of external nodes. Then the only trees that satisfy it are the perfect trees with `2 ^ n - 1` internal nodes. The statement says that every tree satisfying the condition is the perfect tree of some height `n`. The printed condition has strict inequalities on both sides (checked on the page image). The perfect tree has weight `2 ^ n`, so its size is `2 ^ n - 1`.

Kind: K1.
-/

namespace TAOCP.S6_2_3.Ex24

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

def statement : Prop :=
  ∀ t : BTree Unit, WeightBalanced2 t → ∃ n : ℕ, t = perfect n ∧ weight t = 2 ^ n

end TAOCP.S6_2_3.Ex24
