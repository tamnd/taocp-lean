/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-15 [M15]

Prove the binomial formula, Eq. (13): `(x + y) ^ r = ∑ C(r, k) x ^ k y ^ (r - k)` for a natural `r`. The sum runs over the pairs `(k, r - k)` of the antidiagonal, so no subtraction is needed.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex15

def statement : Prop :=
  ∀ (x y : ℝ) (r : ℕ),
    (x + y) ^ r = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, TAOCP.binom (r : ℝ) (p.1 : ℤ) * x ^ p.1 * y ^ p.2

end TAOCP.S1_2_6.Ex15
