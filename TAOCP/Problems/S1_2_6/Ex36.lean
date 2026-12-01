/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-36 [M10]

What is the sum `∑ C(n, k)` of the numbers in row `n` of Pascal's triangle, and what is the sum with alternating signs `∑ C(n, k) (-1) ^ k`? The answer is `2 ^ n` and `[n = 0]`. The sums run over all integers `k`, and the terms outside `0 ≤ k ≤ n` are zero.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex36

/-- The two sums: `2 ^ n`, and `1` for `n = 0` and `0` otherwise. -/
noncomputable def answer (n : ℕ) : ℝ × ℝ := (2 ^ n, if n = 0 then 1 else 0)

def statement : Prop :=
  ∀ n : ℕ, (∑ᶠ k : ℤ, binom (n : ℝ) k, ∑ᶠ k : ℤ, binom (n : ℝ) k * (-1 : ℝ) ^ k) = answer n

end TAOCP.S1_2_6.Ex36
