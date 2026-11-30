/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-5 [15]

Give `H_10000` to 15 decimal places. The statement says that `H_10000`, rounded to the nearest multiple of `10^(-15)`, has the stated integer numerator over `10^15`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex5

def answer : ℤ := 9787606036044382

def statement : Prop :=
  round (harmonic 10000 * 10 ^ 15) = answer

end TAOCP.S1_2_7.Ex5
