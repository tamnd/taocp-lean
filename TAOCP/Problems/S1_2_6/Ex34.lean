/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-34 [M23]

Show that Abel's generalization, Eq. (16), of the binomial formula holds for rising powers: `(x + y) ^ (n rising) = ∑ C(n, k) x (x - k z + 1) ^ ((k - 1) rising) (y + k z) ^ ((n - k) rising)`. The rising power with exponent `-1` is `1 / (x - 1)`, as in `risingPowInt`. As in Eq. (16), `x ≠ 0`. The sum runs over the pairs `(k, n - k)` of the antidiagonal.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex34

def statement : Prop :=
  ∀ (x y z : ℝ) (n : ℕ), x ≠ 0 →
    risingPow (x + y) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Nat.choose n p.1 : ℝ) * x * risingPowInt (x - p.1 * z + 1) ((p.1 : ℤ) - 1) *
          risingPow (y + p.1 * z) p.2

end TAOCP.S1_2_6.Ex34
