/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-1 [M10]

Show that, whatever the byte size `B` of MIX is, the code `LDA X; SLA 2; ADD X; INCA 1` gives a generator of maximum period. The MIX word has five bytes, so the modulus is `B ^ 5`. The code computes `X ↦ (B ^ 2 * X + X + 1) mod B ^ 5`, so the multiplier is `B ^ 2 + 1` and the increment is `1`. The statement says that for every `B > 0` and every start `x₀ < B ^ 5` the period is `B ^ 5`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_3.Ex1

def statement : Prop :=
  ∀ B x₀ : ℕ, 0 < B → x₀ < B ^ 5 →
    TAOCP.S3_2_1_2.lcgPeriod (B ^ 5) (B ^ 2 + 1) 1 x₀ = B ^ 5

end TAOCP.S3_2_1_3.Ex1
