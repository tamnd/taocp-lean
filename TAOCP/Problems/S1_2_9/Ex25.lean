/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-25 [M23]

Evaluate `∑_k C(n, k) C(2n - 2k, n - k) (-2)^k`. The hint writes the term as `[w^k] (1 - 2 w)^n` times `[z^(n-k)] (1 + z)^(2n-2k)` and asks to simplify that form. The value is `C(n, n / 2)` for even `n` and `0` for odd `n`. The terms with `k > n` are zero, so the sum runs over `0 ≤ k ≤ n`. The statement gives both forms of the sum.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex25

def answer (n : ℕ) : ℤ := if Even n then (n.choose (n / 2) : ℤ) else 0

/-- The index `k` is at most `n` in both sums, so `n - k` and `2 * n - 2 * k` do not truncate. -/
def statement : Prop :=
  ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((2 * n - 2 * k).choose (n - k) : ℤ) * (-2) ^ k =
        answer n ∧
      ∑ k ∈ Finset.range (n + 1),
          ((1 - 2 * Polynomial.X : Polynomial ℤ) ^ n).coeff k *
            ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * n - 2 * k)).coeff (n - k) = answer n

end TAOCP.S1_2_9.Ex25
