/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-9 [M14]

In the middle-square method on `2n`-digit numbers in base `b`, a value whose `n` leading digits
are zero, that is a value `X < b ^ n`, is followed by strictly smaller values until zero comes,
and then zero repeats. The statement says this from such a value `X`: each nonzero value is
larger than the next one, and the value is zero from index `X` on.

Kind: K1.
-/

namespace TAOCP.S3_1.Ex9

open Function

def statement : Prop :=
  ∀ b n x : ℕ, x < b ^ n →
    (∀ k, (msq b n)^[k] x ≠ 0 → (msq b n)^[k + 1] x < (msq b n)^[k] x) ∧
      ∀ k, x ≤ k → (msq b n)^[k] x = 0

end TAOCP.S3_1.Ex9
