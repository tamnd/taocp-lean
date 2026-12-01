/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_6.Ex40

/-!
# Exercise 1.2.6-43 [HM20]

Show that `B(1/2, 1/2) = π`, with `B` the beta function of exercise 40.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex43

def statement : Prop := Ex40.beta (1 / 2) (1 / 2) = Real.pi

end TAOCP.S1_2_6.Ex43
