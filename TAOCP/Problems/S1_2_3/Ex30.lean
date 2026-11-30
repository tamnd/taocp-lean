/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-30 [M23]

Binet's identity: the product of the sum of `a_j x_j` and the sum of `b_j y_j` is the product of the sum of `a_j y_j` and the sum of `b_j x_j`, plus the sum of `(a_j b_k - a_k b_j)(x_j y_k - x_k y_j)` over `1 ≤ j < k ≤ n`. The exercise asks for a proof without induction, and it shows a special case for complex numbers. The statement is the identity in a commutative ring.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex30

def statement : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (a b x y : ℕ → R),
    (∑ j ∈ Finset.Icc 1 n, a j * x j) * (∑ j ∈ Finset.Icc 1 n, b j * y j) =
      (∑ j ∈ Finset.Icc 1 n, a j * y j) * (∑ j ∈ Finset.Icc 1 n, b j * x j) +
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ioc j n, (a j * b k - a k * b j) * (x j * y k - x k * y j)

end TAOCP.S1_2_3.Ex30
