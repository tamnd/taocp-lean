/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_1

/-!
# Exercise 6.1-1 [M20]

All keys of a table of `N` records are equally likely to be the argument of a successful sequential search. What is the standard deviation of the number of comparisons? The answer is `√((N² - 1) / 12)`. The number of comparisons is `k` for the record at place `k`, so it is uniform on `1, ..., N`. The statement says that the square root of the mean of the squares minus the square of the mean is `√((N² - 1) / 12)`, for `N ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S6_1.Ex1

def statement : Prop :=
  ∀ N : ℕ, 0 < N →
    Real.sqrt ((∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ 2) / N -
        ((∑ i ∈ Finset.range N, ((i : ℝ) + 1)) / N) ^ 2) =
      Real.sqrt (((N : ℝ) ^ 2 - 1) / 12)

end TAOCP.S6_1.Ex1
