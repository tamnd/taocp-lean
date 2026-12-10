/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-1 [20]

Find every integer `u` with `0 ≤ u < 1000` whose remainders on division by `7`, `11` and `13` are
`1`, `6` and `5`. The statement says that `512` is the only one.

Kind: K3.
-/

namespace TAOCP.S4_3_2.Ex1

def statement : Prop :=
  {u : ℤ | 0 ≤ u ∧ u < 1000 ∧ u % 7 = 1 ∧ u % 11 = 6 ∧ u % 13 = 5} = {512}

end TAOCP.S4_3_2.Ex1
