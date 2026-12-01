/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-32 [M20]

Show that `∑ [n, k] x ^ k = x ^ (n rising)`, where `[n, k]` is the Stirling number of the first kind and `x ^ (n rising)` is the rising factorial power of Eq. 1.2.5-(19). The sum is over `0 ≤ k ≤ n`. The Stirling number is what makes the identity true: with binomial coefficients the sum would be `(1 + x) ^ n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex32

def statement : Prop :=
  ∀ (x : ℝ) (n : ℕ),
    ∑ k ∈ Finset.range (n + 1), (stirling1 n k : ℝ) * x ^ k = risingPow x n

end TAOCP.S1_2_6.Ex32
