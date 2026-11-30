/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-4 [10]

Write out the two sides of Eq. (10), the exchange of a triangular double sum, for `n = 3`, with no sum sign. The statement says that each side is the sum of the terms that the exercise asks for, grouped as in the double sum.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex4

def statement : Prop :=
  ∀ a : ℕ → ℕ → ℚ,
    ∑ i ∈ Finset.Icc 1 3, ∑ j ∈ Finset.Icc 1 i, a i j = a 1 1 + (a 2 1 + a 2 2) + (a 3 1 + a 3 2 + a 3 3) ∧
    ∑ j ∈ Finset.Icc 1 3, ∑ i ∈ Finset.Icc j 3, a i j = (a 1 1 + a 2 1 + a 3 1) + (a 2 2 + a 3 2) + a 3 3

end TAOCP.S1_2_3.Ex4
