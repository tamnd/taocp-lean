/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-34 [M25]

For `1 ≤ m ≤ n` and any `x`, the sum over `k` from 1 to `n` of the product of `x + k - r` over `r ≠ m`, divided by the product of `k - r` over `r ≠ k`, is 1. Here `r` runs over `1..n`.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex34

def statement : Prop :=
  ∀ (n m : ℕ) (x : ℝ), 1 ≤ m → m ≤ n →
    ∑ k ∈ Finset.Icc 1 n,
      (∏ r ∈ (Finset.Icc 1 n).erase m, (x + k - r)) / (∏ r ∈ (Finset.Icc 1 n).erase k, ((k : ℝ) - r)) = 1

end TAOCP.S1_2_3.Ex34
