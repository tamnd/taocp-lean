/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_4

/-!
# Exercise 4.6.4-3 [20]

Give a Horner-like method for a polynomial in two variables x and y with terms of total degree at most n, and count its operations. The method evaluates the coefficient of each power of x by Horner's rule in y, and combines the results by Horner's rule in x. The statement says that it computes the double sum, and that both the multiplications and the additions number n (n + 3) / 2 (written as twice the count to avoid division).

Kind: K5.
-/

namespace TAOCP.S4_6_4.Ex3

open TAOCP.S4_6_4

-- In `n + 1 - k` the index `k` is below `n + 1`, so the subtraction does not truncate.
def statement : Prop :=
  ∀ (R : Type) [CommSemiring R] (n : ℕ) (u : ℕ → ℕ → R) (x y : R),
    (hornerTwo n u).eval (env12 x y) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k), u k j * x ^ k * y ^ j ∧
    2 * (hornerTwo n u).muls = n * (n + 3) ∧ 2 * (hornerTwo n u).adds = n * (n + 3)

end TAOCP.S4_6_4.Ex3
