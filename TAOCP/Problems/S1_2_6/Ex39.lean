/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-39 [M10]

What is the sum of the numbers in each row of Stirling's first triangle, `∑ [n, k]`, and what is the sum `∑ [n, k] (-1) ^ k` with alternating signs? The answer is `n!`, and `[n = 0] - [n = 1]`, that is `(-1) ^ n` for `n ≤ 1` and `0` otherwise. The terms with `k > n` are zero.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex39

/-- The plain sum and the sum with signs `(-1) ^ k`. -/
def answer (n : ℕ) : ℤ × ℤ := (n.factorial, if n ≤ 1 then (-1) ^ n else 0)

def statement : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (stirling1 n k : ℤ),
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (stirling1 n k : ℤ)) = answer n

end TAOCP.S1_2_6.Ex39
