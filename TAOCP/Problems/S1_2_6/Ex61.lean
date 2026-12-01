/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-61 [M25]

Evaluate the sum `∑_k [n + 1, k + 1] {k, m} (-1) ^ (k - m)`, which is a companion to Eq. (55). The answer is `n! / m!` for `m ≤ n` and `0` for `m > n`. The sum is over all natural `k`, and the terms with `k > n` or `k < m` are zero. The sign is written `(-1) ^ (k + m)`, which is the same.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex61

/-- The value of the sum. -/
def answer (n m : ℕ) : ℚ := if m ≤ n then (n.factorial : ℚ) / m.factorial else 0

def statement : Prop :=
  ∀ n m : ℕ,
    ∑ k ∈ Finset.range (n + 1), (stirling1 (n + 1) (k + 1) : ℚ) * stirling2 k m * (-1) ^ (k + m) =
      answer n m

end TAOCP.S1_2_6.Ex61
