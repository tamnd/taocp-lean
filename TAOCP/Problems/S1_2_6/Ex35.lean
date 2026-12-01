/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-35 [M23]

Prove the addition formulas (46) for the Stirling numbers directly from their definitions, Eqs. (44) and (45). Here `c n k` and `d n k` are any integers that satisfy Eq. (44) and Eq. (45) for all `x`, and that are zero for `k > n` (the sums of the book run over all `k`). The statement is that they obey the two recurrences, where the lower index `m = 0` case reads `[n+1, 0] = n [n, 0]` and `{n+1, 0} = 0 {n, 0} = 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex35

/-- The coefficients `c` of Eq. (44) and `d` of Eq. (45) satisfy the addition formulas (46). In `n - k` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum. -/
def statement : Prop :=
  ∀ (c d : ℕ → ℕ → ℤ),
    (∀ n k : ℕ, n < k → c n k = 0) → (∀ n k : ℕ, n < k → d n k = 0) →
    (∀ (n : ℕ) (x : ℝ),
      fallingPow x n = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - k) * (c n k : ℝ) * x ^ k) →
    (∀ (n : ℕ) (x : ℝ),
      x ^ n = ∑ k ∈ Finset.range (n + 1), (d n k : ℝ) * fallingPow x k) →
    ∀ n m : ℕ,
      (c (n + 1) (m + 1) = n * c n (m + 1) + c n m ∧ c (n + 1) 0 = n * c n 0) ∧
      (d (n + 1) (m + 1) = (m + 1) * d n (m + 1) + d n m ∧ d (n + 1) 0 = 0)

end TAOCP.S1_2_6.Ex35
