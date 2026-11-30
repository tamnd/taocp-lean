/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-9 [20]

Show by induction that `(1 - a)^n ≥ 1 - na` when `0 < a < 1`. The statement allows every natural number `n`, also `n = 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex9

def statement : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℕ, 1 - n * a ≤ (1 - a) ^ n

end TAOCP.S1_2_1.Ex9
