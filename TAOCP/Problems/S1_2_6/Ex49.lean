/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-49 [M20]

Show that the identity `(1 + x) ^ r = (1 - x ^ 2) ^ r (1 - x) ^ (-r)` implies a relation on binomial coefficients. The relation comes from the coefficients of `x ^ m` on both sides: `C(r, m) = ∑_k C(r, k) C(-r, m - 2k) (-1) ^ (m + k)`, for real `r` and integer `m`. The sum is over all integers `k`, and only the terms with `0 ≤ 2k ≤ m` can be nonzero.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex49

def statement : Prop :=
  ∀ (r : ℝ) (m : ℤ),
    binom r m = ∑ᶠ k : ℤ, binom r k * binom (-r) (m - 2 * k) * (-1 : ℝ) ^ (m + k)

end TAOCP.S1_2_6.Ex49
