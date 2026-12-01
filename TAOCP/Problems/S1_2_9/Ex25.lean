/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-25 [M23]

Evaluate `∑_k C(n, k) C(2n - 2k, n - k) (-2)^k` by writing it as `∑_k [w^k] (1 - 2 w)^n [z^(n-k)] (1 + z)^(2n-2k)`. The statement uses the second form, with `k` from `0` to `n`, so `n - k` and `2n - 2k` do not truncate. The value is `C(n, n / 2)` for even `n` and `0` for odd `n`. The text of the exercise shows the first form with the factor `2^(n-2k)` in place of the second binomial. As printed, that sum is `1` for every `n`, which is not what the second form gives, so the second form is used.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex25

def answer (n : ℕ) : ℤ := if Even n then (n.choose (n / 2) : ℤ) else 0

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      ((1 - 2 * Polynomial.X : Polynomial ℤ) ^ n).coeff k *
        ((1 + Polynomial.X : Polynomial ℤ) ^ (2 * n - 2 * k)).coeff (n - k) = answer n

end TAOCP.S1_2_9.Ex25
