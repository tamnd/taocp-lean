/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_4

/-!
# Exercise 5.1.4-1 [16]

Find the insertion tableau and the recording tableau of the word `6 4 9 5 7 1 2 8 3` under the Robinson-Schensted correspondence `rs`. The statement gives the two tableaux, and the solution checks them by running the insertion.

Kind: K3.
-/

namespace TAOCP.S5_1_4.Ex1

def statement : Prop :=
  rs [6, 4, 9, 5, 7, 1, 2, 8, 3] =
    ([[1, 2, 3, 8], [4, 5, 7], [6, 9]], [[1, 3, 5, 8], [2, 4, 9], [6, 7]])

end TAOCP.S5_1_4.Ex1
