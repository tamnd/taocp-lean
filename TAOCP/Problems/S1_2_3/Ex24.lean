/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-24 [20]

For a finite set of indices and positive `a_j`, the logarithm of the product of the `a_j` is the sum of their logarithms. The exercise asks for a proof by induction on the number of indices. The base `b` is positive and not 1.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex24

def statement : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ → ℝ) (b : ℝ), 0 < b → b ≠ 1 → (∀ j ∈ S, 0 < a j) →
    Real.logb b (∏ j ∈ S, a j) = ∑ j ∈ S, Real.logb b (a j)

end TAOCP.S1_2_3.Ex24
