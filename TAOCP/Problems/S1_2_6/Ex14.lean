/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-14 [M21]

Evaluate `∑ k ^ 4` for `0 ≤ k ≤ n`. The answer is a polynomial in `n`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex14

def answer (n : ℕ) : ℚ := n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ 4 = answer n

end TAOCP.S1_2_6.Ex14
