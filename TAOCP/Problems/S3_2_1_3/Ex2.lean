/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-2 [10]

What is the potency of the generator given by the MIX code `LDA X; SLA 2; ADD X; INCA 1`? The word has five bytes of size `B`, so the modulus is `B ^ 5` and the multiplier is `B ^ 2 + 1`. The statement says that the potency is `3` for every byte size `B ≥ 2`.

Kind: K3.
-/

namespace TAOCP.S3_2_1_3.Ex2

def statement : Prop :=
  ∀ B : ℕ, 2 ≤ B → potency (B ^ 5) (B ^ 2 + 1) = 3

end TAOCP.S3_2_1_3.Ex2
