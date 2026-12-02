/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_2

/-!
# Exercise 5.3.2-8 [24]

Show that two records can be merged with eight records by an algorithm that uses at most six comparisons. The statement says that `M(2, 8) ≤ 6`, where `M(m, n)` is the least height of a comparison tree that merges `m` records with `n` records.

Kind: K1.
-/

namespace TAOCP.S5_3_2.Ex8

def statement : Prop := TAOCP.S5_3_2.M 2 8 ≤ 6

end TAOCP.S5_3_2.Ex8
