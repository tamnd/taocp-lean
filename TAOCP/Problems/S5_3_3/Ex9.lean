/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-9 [20]

Give a comparison tree that finds the median of five records in at most six steps, using replacement selection. The statement is that such a tree exists: a tree on five records that selects the third largest on every input and has height at most `6`. The solution takes it from the algorithm of replacement selection.

Kind: K5.
-/

namespace TAOCP.S5_3_3.Ex9

open TAOCP.S5_3_3 TAOCP.S5_3_1

def statement : Prop :=
  ∃ t : CTree 5 (Fin 5), Selects 3 t ∧ t.height ≤ 6

end TAOCP.S5_3_3.Ex9
