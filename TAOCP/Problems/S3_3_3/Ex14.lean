/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-14 [M20]

The generator with `m = 2^35`, `a = 2^18 + 1` and `c = 1` shows a serial correlation between `0.2` and `0.3` on batches of `1000` consecutive values. What is its serial correlation coefficient (14) over the whole period of `2^35` values? The answer is `(2^38 - 3 · 2^20 + 5)/(2^70 - 1)`, about `2^-32`.

Kind: K3.
-/

namespace TAOCP.S3_3_3.Ex14

open TAOCP.S3_3_3

def answer : ℚ := (2 ^ 38 - 3 * 2 ^ 20 + 5) / (2 ^ 70 - 1)

def statement : Prop :=
  serialC (2 ^ 35) (2 ^ 18 + 1) 1 = answer

end TAOCP.S3_3_3.Ex14
