/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-15 [M28]

Find a closed form for `G_n(z) = ∑_(0 ≤ k ≤ n) C(n - k, k) z^k`, which is also `∑_(0 ≤ k ≤ n) C(2k - n - 1, k) (-z)^k`, by studying `∑ G_n(z) w^n`. The statement is for every complex `z`. If `w` is a nonzero square root of `1 + 4 z`, then `G_n(z) = ((1 + w)^(n+1) - (1 - w)^(n+1)) / (2^(n+1) w)`. If `1 + 4 z = 0`, that is `z = -1/4`, then `G_n(z) = (n + 1) / 2^n`. The statement also says that `G_n(z)` is given by the second sum, whose binomial coefficients have an integer upper index that can be negative.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex15

/-- The sum `∑ C(n - k, k) z^k`. The index `k` is at most `n`, so `n - k` does not truncate. -/
def G (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range (n + 1), ((n - k).choose k : ℂ) * z ^ k

/-- The closed form, in terms of a square root `w` of `1 + 4 z`. -/
noncomputable def answer (n : ℕ) (w : ℂ) : ℂ :=
  ((1 + w) ^ (n + 1) - (1 - w) ^ (n + 1)) / (2 ^ (n + 1) * w)

/-- The value at `z = -1/4`, where `1 + 4 z` has no nonzero square root. -/
noncomputable def answerZero (n : ℕ) : ℂ := ((n : ℂ) + 1) / 2 ^ n

def statement : Prop :=
  ∀ (n : ℕ) (z : ℂ),
    (∀ w : ℂ, w ^ 2 = 1 + 4 * z → w ≠ 0 → G n z = answer n w) ∧
      (1 + 4 * z = 0 → G n z = answerZero n) ∧
      G n z = ∑ k ∈ Finset.range (n + 1), (Ring.choose (2 * (k : ℤ) - n - 1) k : ℂ) * (-z) ^ k

end TAOCP.S1_2_9.Ex15
