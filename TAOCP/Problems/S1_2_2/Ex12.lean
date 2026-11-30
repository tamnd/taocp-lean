/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-12 [02]

Show that Eq. (10), the first eight digits of the common logarithm of 2, follows from the two values of Eqs. (8). The statement takes the two facts of Eqs. (8) as hypotheses, in the form that `10^0.30102999` is less than 2 and `10^0.30103` is more than 2. The conclusion is that the first eight decimal places of the logarithm are `30102999`.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex12

def statement : Prop :=
  (10 : ℝ) ^ (0.30102999 : ℝ) < 2 → 2 < (10 : ℝ) ^ (0.30103 : ℝ) →
    ⌊(10 : ℝ) ^ 8 * Real.logb 10 2⌋ = 30102999

end TAOCP.S1_2_2.Ex12
