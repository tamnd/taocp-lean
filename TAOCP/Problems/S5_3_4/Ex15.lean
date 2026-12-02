/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_4

/-!
# Exercise 5.3.4-15 [20]

Find a nonstandard network of five comparators that sorts four keys. A nonstandard network has at least one comparator `(i, j)` with `i > j`, which puts the smaller key on the higher line `i`. The lines are `0, 1, 2, 3` and the output must be in nondecreasing order along them.

Kind: K5.
-/

namespace TAOCP.S5_3_4.Ex15

open TAOCP.S5_3_4

def statement : Prop :=
  ∃ net : Network, net.length = 5 ∧ ¬ IsStandard net ∧ Sorts 4 net

end TAOCP.S5_3_4.Ex15
