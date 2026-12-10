/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-10 [M20]

For `0 < h < k`, write `σ(k - h, k, c)` and `σ(h, k, -c)` through `σ(h, k, c)`. The answer is `σ(k - h, k, c) = -σ(h, k, c)` and `σ(h, k, -c) = σ(h, k, c)`. The subtraction `k - h` is in `ℤ`.

Kind: K1.
-/

namespace TAOCP.S3_3_3.Ex10

open TAOCP.S3_3_3

def statement : Prop :=
  ∀ (h : ℤ) (k : ℕ) (c : ℤ), 0 < h → h < k →
    sigma (k - h) k c = -sigma h k c ∧ sigma h k (-c) = sigma h k c

end TAOCP.S3_3_3.Ex10
