/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-18 [M24]

Give a method for a random integer `N` with `Pr(N = n) = n p² (1 - p)^(n - 1)` for `n ≥ 0`. The
answer is `N = N₁ + N₂ - 1` with `N₁` and `N₂` independent geometric deviates. Writing
`N₁ = i + 1` and `N₂ = j + 1`, the value `N = n + 1` comes from the pairs with `i + j = n`, and
the statement says that their total probability is `(n + 1) p² (1 - p)^n`. The value `N = 0` has
no pair, matching the factor `n = 0`.

Kind: K5.
-/

namespace TAOCP.S3_4_1.Ex18

open Finset

def statement : Prop :=
  ∀ (p : ℝ) (n : ℕ),
    ∑ x ∈ antidiagonal n, ((1 - p) ^ x.1 * p) * ((1 - p) ^ x.2 * p) =
      (n + 1) * p ^ 2 * (1 - p) ^ n

end TAOCP.S3_4_1.Ex18
