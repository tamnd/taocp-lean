/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_4

/-!
# Exercise 5.1.4-5 [M22]

For a word of distinct numbers, the insertion tableau of the reversed word is the transpose of the insertion tableau of the word. The transpose of a tableau given as a list of rows is `List.transpose`, which lists its columns.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex5

def statement : Prop :=
  ∀ w : List ℕ, w.Nodup → (rs w.reverse).1 = (rs w).1.transpose

end TAOCP.S5_1_4.Ex5
