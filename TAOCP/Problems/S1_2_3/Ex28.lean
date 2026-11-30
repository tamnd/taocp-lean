/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-28 [M22]

Find a simple formula for the product of `1 - 1/j^2` for `j` from 2 to `n`. The statement takes `n ≥ 1`, and for `n = 1` the product is empty.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex28

def answer (n : ℕ) : ℚ := (n + 1) / (2 * n)

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∏ j ∈ Finset.Icc 2 n, (1 - 1 / (j : ℚ) ^ 2) = answer n

end TAOCP.S1_2_3.Ex28
