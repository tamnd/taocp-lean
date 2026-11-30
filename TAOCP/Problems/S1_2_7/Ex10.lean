/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-10 [M20]

Summation by parts: for `n ≥ 1`, the sum over `1 ≤ k < n` of `(a_(k+1) - a_k) b_k` is `a_n b_n - a_1 b_1` minus the sum over `1 ≤ k < n` of `a_(k+1) (b_(k+1) - b_k)`. The sequences are real. The case `n = 0` is excluded, since the formula is false there.

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex10

def statement : Prop :=
  ∀ (a b : ℕ → ℝ) (n : ℕ), 1 ≤ n →
    ∑ k ∈ Finset.Ico 1 n, (a (k + 1) - a k) * b k =
      a n * b n - a 1 * b 1 - ∑ k ∈ Finset.Ico 1 n, a (k + 1) * (b (k + 1) - b k)

end TAOCP.S1_2_7.Ex10
