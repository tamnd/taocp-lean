/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-58 [M23]

(The `q`-nomial theorem.) With the `q`-binomial coefficient of Eq. (40) for natural upper index, prove `(1 + x) (1 + q x) ... (1 + q ^ (n - 1) x) = ∑_k C(n, k)_q q ^ (k (k - 1) / 2) x ^ k`. The coefficient of Eq. (40) is defined when `1 - q ^ j ≠ 0` for `1 ≤ j ≤ n`, which is the hypothesis. The statement is for complex `q` and `x`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex58

/-- The `q`-binomial coefficient of Eq. (40) for a natural upper index `n`. In `n - j` the subtraction on `ℕ` truncates only for `j > n`, and then the factor for `j = n` is already `1 - q ^ 0 = 0`, which is the value for `k > n`. -/
noncomputable def qbinom (q : ℂ) (n k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (1 - q ^ (n - j)) / (1 - q ^ (j + 1))

/-- The exponent `k (k - 1) / 2` is `k.choose 2`. -/
def statement : Prop :=
  ∀ (q x : ℂ) (n : ℕ), (∀ j : ℕ, 1 ≤ j → j ≤ n → q ^ j ≠ 1) →
    ∏ i ∈ Finset.range n, (1 + q ^ i * x) =
      ∑ k ∈ Finset.range (n + 1), qbinom q n k * q ^ k.choose 2 * x ^ k

end TAOCP.S1_2_6.Ex58
