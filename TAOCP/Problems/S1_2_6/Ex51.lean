/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-51 [M21]

Prove Abel's formula, Eq. (16), for natural `n`, nonzero `x` and arbitrary `y` and `z`: `(x + y) ^ n = ∑_k C(n, k) x (x - k z) ^ (k - 1) (y + k z) ^ (n - k)`. In `(x - k z) ^ (k - 1)` the exponent is an integer, so for `k = 0` it is `x ^ (-1)`. In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex51

/-- In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum. -/
def statement : Prop :=
  ∀ (n : ℕ) (x y z : ℝ), x ≠ 0 →
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x * (x - k * z) ^ ((k : ℤ) - 1) * (y + k * z) ^ (n - k)

end TAOCP.S1_2_6.Ex51
