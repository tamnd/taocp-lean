/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-28 [M25]

Prove `∑ C(r + t k, k) C(s - t k, n - k) = ∑ C(r + s - k, n - k) t ^ k` for a natural `n`, with the sums over `0 ≤ k ≤ n`. The terms with `k > n` on either side are zero, since the lower index `n - k` is negative.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex28

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℕ),
    ∑ k ∈ Finset.range (n + 1), TAOCP.binom (r + t * k) (k : ℤ) * TAOCP.binom (s - t * k) ((n : ℤ) - k) =
      ∑ k ∈ Finset.range (n + 1), TAOCP.binom (r + s - k) ((n : ℤ) - k) * t ^ k

end TAOCP.S1_2_6.Ex28
