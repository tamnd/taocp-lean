/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-6 [10]

Pascal's triangle extends upward by the addition formula, Eq. (9). Find the three rows for `r = -1`, `-2` and `-3`. The row for `r = -(j + 1)` is given by `answer j k`, the entry in column `k ≥ 0`, for `j = 0, 1, 2`. The entries with `k < 0` are zero.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex6

/-- The entry in column `k` of the row `r = -(j + 1)`. -/
def answer (j k : ℕ) : ℤ := (-1) ^ k * (Nat.choose (k + j) j : ℤ)

def statement : Prop :=
  ∀ j : ℕ, j < 3 → ∀ k : ℕ, TAOCP.binom (-((j : ℚ) + 1)) (k : ℤ) = (answer j k : ℚ)

end TAOCP.S1_2_6.Ex6
