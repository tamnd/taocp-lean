/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-39 [M10]

What is the sum of the numbers in each row of Stirling's first triangle, `∑ [n, k]`, and what is the sum with alternating signs? The answer is `n!`. For the signs `(-1) ^ k` it is `(-1) ^ n` for `n ≤ 1` and `0` otherwise, and for the signs `(-1) ^ (n - k)` it is `1` for `n ≤ 1` and `0` otherwise. Both sign conventions are stated.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex39

/-- The plain sum, the sum with signs `(-1) ^ k`, and the sum with signs `(-1) ^ (n - k)`. -/
def answer (n : ℕ) : ℤ × ℤ × ℤ :=
  (n.factorial, if n ≤ 1 then (-1) ^ n else 0, if n ≤ 1 then 1 else 0)

/-- In `(-1) ^ (n - k)` the subtraction on `ℕ` does not truncate, because `k ≤ n` in the sum. -/
def statement : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (stirling1 n k : ℤ),
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (stirling1 n k : ℤ),
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (stirling1 n k : ℤ)) = answer n

end TAOCP.S1_2_6.Ex39
