/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-16 [M15]

For positive integers `n` and `k`, prove `(-1) ^ n C(-n, k - 1) = (-1) ^ k C(-k, n - 1)`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex16

def statement : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    (-1 : ℚ) ^ n * TAOCP.binom (-(n : ℚ)) ((k : ℤ) - 1) =
      (-1 : ℚ) ^ k * TAOCP.binom (-(k : ℚ)) ((n : ℤ) - 1)

end TAOCP.S1_2_6.Ex16
