/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-12 [M24]

If `h` is prime to `k > 0` and `c` is an integer, then `|σ(h, k, c)| ≤ (k - 1)(k - 2)/k`. The bound is computed in `ℚ`.

Kind: K1.
-/

namespace TAOCP.S3_3_3.Ex12

open TAOCP.S3_3_3

def statement : Prop :=
  ∀ (h : ℤ) (k : ℕ) (c : ℤ), 0 < k → Int.gcd h k = 1 →
    |sigma h k c| ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) / k

end TAOCP.S3_3_3.Ex12
