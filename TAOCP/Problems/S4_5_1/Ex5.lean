/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.1-5 [10]

Divide `17 / 120` by `-27 / 70`. The statement says that the quotient is `-119 / 324`.

Kind: K1.
-/

namespace TAOCP.S4_5_1.Ex5

def statement : Prop :=
  ((17 : ℚ) / 120) / (-27 / 70) = -119 / 324

end TAOCP.S4_5_1.Ex5
