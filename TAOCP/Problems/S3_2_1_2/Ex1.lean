/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Exercise 3.2.1.2-1 [10]

Find the length of the period of the linear congruential sequence with start `5772156648`, multiplier `3141592621`, increment `2718281829` and modulus `10000000000`. The statement says that the period is the whole modulus.

Kind: K1.
-/

namespace TAOCP.S3_2_1_2.Ex1

def statement : Prop :=
  TAOCP.S3_2_1_2.lcgPeriod 10000000000 3141592621 2718281829 5772156648 = 10000000000

end TAOCP.S3_2_1_2.Ex1
