/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-3 [11]

For `m = 2 ^ 35`, find the potency of the multiplier `3141592621`, and of the multiplier `2 ^ 23 + 2 ^ 13 + 2 ^ 2 + 1`. The statement says that both potencies are `18`.
Kind: K3.
-/

namespace TAOCP.S3_2_1_3.Ex3

def statement : Prop :=
  potency (2 ^ 35) 3141592621 = 18 ∧ potency (2 ^ 35) (2 ^ 23 + 2 ^ 13 + 2 ^ 2 + 1) = 18

end TAOCP.S3_2_1_3.Ex3
