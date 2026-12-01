/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-50 [M20]

Prove Abel's formula, Eq. (16), in the special case `x + y = 0`: for natural `n`, nonzero `x` and any `z`, `0 ^ n = ∑_k C(n, k) x (x - k z) ^ (k - 1) (-x + k z) ^ (n - k)`. In `(x - k z) ^ (k - 1)` the exponent is an integer, so for `k = 0` it is `x ^ (-1)`. In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex50

/-- In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum. -/
def statement : Prop :=
  ∀ (n : ℕ) (x z : ℝ), x ≠ 0 →
    (0 : ℝ) ^ n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x * (x - k * z) ^ ((k : ℤ) - 1) * (-x + k * z) ^ (n - k)

end TAOCP.S1_2_6.Ex50
