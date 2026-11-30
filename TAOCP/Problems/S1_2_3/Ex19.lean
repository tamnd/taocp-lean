/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-19 [20]

Find the sum of `a_j - a_(j-1)` for `j` from `m` to `n`. The bounds are integers, and the statement does not take `m ≤ n`. The answer uses the Iverson bracket of Eq. (16).

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex19

def answer (a : ℤ → ℚ) (m n : ℤ) : ℚ := (a n - a (m - 1)) * iverson (m ≤ n)

def statement : Prop :=
  ∀ (a : ℤ → ℚ) (m n : ℤ), ∑ j ∈ Finset.Icc m n, (a j - a (j - 1)) = answer a m n

end TAOCP.S1_2_3.Ex19
