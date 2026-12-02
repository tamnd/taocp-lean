/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-10 [35]

The median of seven records can be found in at most ten comparisons, that is, `V_4(7) ≤ 10`.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex10

open TAOCP.S5_3_3

def statement : Prop :=
  V 7 4 ≤ 10

end TAOCP.S5_3_3.Ex10
