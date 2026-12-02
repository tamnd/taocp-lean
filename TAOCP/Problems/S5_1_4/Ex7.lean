/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_4

/-!
# Exercise 5.1.4-7 [M20]

The number of columns of the insertion tableau of a word of distinct numbers, which is the length of its first row, is the length of the longest strictly increasing subsequence of the word. This is `Schensted`.

Kind: K1.
-/

namespace TAOCP.S5_1_4.Ex7

def statement : Prop :=
  ∀ w : List ℕ, w.Nodup → ((rs w).1.headD []).length = lis w

end TAOCP.S5_1_4.Ex7
