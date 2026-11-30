/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-16 [M22]

For `x ≠ 1`, the sum of `j x^j` for `j` from 0 to `n` is `(n x^(n+2) - (n+1) x^(n+1) + x) / (x - 1)^2`. The exercise asks for a proof without induction. The statement is the identity, and the method is for the handbook.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex16

def statement : Prop :=
  ∀ (x : ℝ) (n : ℕ), x ≠ 1 →
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * x ^ j = (n * x ^ (n + 2) - (n + 1) * x ^ (n + 1) + x) / (x - 1) ^ 2

end TAOCP.S1_2_3.Ex16
