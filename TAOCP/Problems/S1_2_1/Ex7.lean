/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-7 [23]

Find and prove a rule for the alternating sums of squares `1²`, `2² - 1²`, `3² - 2² + 1²`, and so on. The `n`th sum is `n² - (n-1)² + ... ± 1²`, where the term `k²` has the sign `(-1)^(n-k)`. The statement writes this sign as `(-1)^(n+k)`, which is equal and needs no subtraction.

Kind: K3.
-/

namespace TAOCP.S1_2_1.Ex7

def answer (n : ℕ) : ℚ := n * (n + 1) / 2

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + k) * (k : ℚ) ^ 2 = answer n

end TAOCP.S1_2_1.Ex7
