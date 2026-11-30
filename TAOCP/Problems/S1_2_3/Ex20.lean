/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-20 [25]

The equations `9 × 1 + 2 = 11`, `9 × 12 + 3 = 111`, `9 × 123 + 4 = 1111` and so on have a general form. (a) Write it with a sum. (b) Write it for a base `b` in place of 10. (c) Prove it. The statement is the formula of (b): `(b - 1)` times the number with the digits `1, 2, ..., n` in base `b`, plus `n + 1`, is the number with `n + 1` digits 1. The number with the digits `1, 2, ..., n` is the sum of `(n - k) b^k` for `k` from 0 to `n - 1`. The formula holds for every integer `b`, and for `n < b` the sums are numbers written in base `b`.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex20

def statement : Prop :=
  ∀ (b : ℤ) (n : ℕ),
    (b - 1) * ∑ k ∈ Finset.range n, ((n : ℤ) - k) * b ^ k + n + 1 = ∑ k ∈ Finset.range (n + 1), b ^ k

end TAOCP.S1_2_3.Ex20
