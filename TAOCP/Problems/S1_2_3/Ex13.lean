/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-13 [10]

Use Eq. (15) to find the sum of the integers `j` from `m` to `n`, where `m ≤ n`. The bounds are integers.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex13

def answer (m n : ℤ) : ℚ := (n * (n + 1) - m * (m - 1)) / 2

def statement : Prop :=
  ∀ m n : ℤ, m ≤ n → ∑ j ∈ Finset.Icc m n, (j : ℚ) = answer m n

end TAOCP.S1_2_3.Ex13
