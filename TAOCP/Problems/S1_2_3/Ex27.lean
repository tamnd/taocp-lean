/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-27 [M20]

If `0 < a_j < 1` for `j` from 1 to `n`, then the product of the `1 - a_j` is at least `1` less the sum of the `a_j`. This is the general form of exercise 1.2.1-9.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex27

def statement : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 n, 0 < a j ∧ a j < 1) →
    1 - ∑ j ∈ Finset.Icc 1 n, a j ≤ ∏ j ∈ Finset.Icc 1 n, (1 - a j)

end TAOCP.S1_2_3.Ex27
