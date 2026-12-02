/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Exercise 3.2.1.2-2 [16]

Do the two conditions that `c` is odd and that `a mod 4 = 1` guarantee the maximum period when the modulus is a power of `2`? The statement says that they do: for every `e`, every start below `2 ^ e`, every odd `c` and every `a` with `a mod 4 = 1`, the period is `2 ^ e`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_2.Ex2

def statement : Prop :=
  ∀ e a c x₀ : ℕ, x₀ < 2 ^ e → c % 2 = 1 → a % 4 = 1 →
    TAOCP.S3_2_1_2.lcgPeriod (2 ^ e) a c x₀ = 2 ^ e

end TAOCP.S3_2_1_2.Ex2
