/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-5 [M30]

Show that steps S1 to S3 of Algorithm S perform the spectral test in two dimensions: for a
multiplier `a` prime to `m` with `0 < a < m`, the value of `s` at the end of step S3 is `ν_2²`.
Steps S1 to S3 are `algS2`.

Kind: K1.
-/

namespace TAOCP.S3_3_4.Ex5

open TAOCP.S3_3_4

def statement : Prop :=
  ∀ m a : ℤ, 0 < a → a < m → Int.gcd a m = 1 → algS2 m a = nuSq m a 2

end TAOCP.S3_3_4.Ex5
