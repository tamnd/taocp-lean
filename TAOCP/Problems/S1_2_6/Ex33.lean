/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-33 [M20]

Show that the binomial formula holds for factorial powers: `(x + y) ^ (n falling) = ∑ C(n, k) x ^ (k falling) y ^ ((n - k) falling)` and `(x + y) ^ (n rising) = ∑ C(n, k) x ^ (k rising) y ^ ((n - k) rising)`. The sums run over the pairs `(k, n - k)` of the antidiagonal.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex33

def statement : Prop :=
  ∀ (x y : ℝ) (n : ℕ),
    fallingPow (x + y) n =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n p.1 : ℝ) * fallingPow x p.1 * fallingPow y p.2 ∧
      risingPow (x + y) n =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (Nat.choose n p.1 : ℝ) * risingPow x p.1 * risingPow y p.2

end TAOCP.S1_2_6.Ex33
