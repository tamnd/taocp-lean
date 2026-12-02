/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_3

/-!
# Exercise 5.3.3-5 [10]

Finding the three largest of `n` records in order takes at most one comparison more than finding the third largest alone: `W_3(n) ≤ V_3(n) + 1`, for `n ≥ 3`.

Kind: K1.
-/

namespace TAOCP.S5_3_3.Ex5

open TAOCP.S5_3_3

def statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → W n 3 ≤ V n 3 + 1

end TAOCP.S5_3_3.Ex5
