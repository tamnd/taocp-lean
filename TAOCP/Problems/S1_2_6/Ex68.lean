/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-68 [M25]

(A. de Moivre.) For natural `n` and real `p`, the mean absolute deviation of the binomial distribution is `∑_k C(n, k) p ^ k (1 - p) ^ (n - k) |k - n p| = 2 m C(n, m) p ^ m (1 - p) ^ (n + 1 - m)`. The book prints `m = ⌊n p⌋`, but that value is wrong whenever `n p` is not an integer, for example `n = 1`, `p = 1/2`, where the left side is `1/2` and the right side with the floor is `0`. The statement uses `m = ⌈n p⌉`, which agrees with the floor when `n p` is an integer and is correct for every real `p`. The exponents are integers.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex68

/-- In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum. -/
def statement : Prop :=
  ∀ (n : ℕ) (p : ℝ),
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * |(k : ℝ) - n * p| =
      2 * (⌈(n : ℝ) * p⌉ : ℝ) * binom (n : ℝ) ⌈(n : ℝ) * p⌉ * p ^ ⌈(n : ℝ) * p⌉ *
        (1 - p) ^ ((n : ℤ) + 1 - ⌈(n : ℝ) * p⌉)

end TAOCP.S1_2_6.Ex68
