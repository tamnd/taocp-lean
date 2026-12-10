/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-24 [M20]

Let `0 < l < k`. Suppose every bit sequence with `Y_n = (Y_{n-l} + Y_{n-k}) mod 2`, not
starting with `k` zeros, has period length `2^k - 1`. Prove that the same holds for every bit
sequence with `X_n = (X_{n-k+l} + X_{n-k}) mod 2`. The recurrences are written forward, as
`Y (n + k) = Y (n + (k - l)) + Y n` and `X (n + k) = X (n + l) + X n`; `l < k` and `2^k ≥ 1`,
so neither subtraction truncates.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex24

def statement : Prop :=
  ∀ k l : ℕ, 0 < l → l < k →
    (∀ Y : ℕ → ZMod 2, (∀ n, Y (n + k) = Y (n + (k - l)) + Y n) → (∃ i < k, Y i ≠ 0) →
      period Y = 2 ^ k - 1) →
    ∀ X : ℕ → ZMod 2, (∀ n, X (n + k) = X (n + l) + X n) → (∃ i < k, X i ≠ 0) →
      period X = 2 ^ k - 1

end TAOCP.S3_2_2.Ex24
