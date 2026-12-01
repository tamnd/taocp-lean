/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-19 [M18]

Prove Eq. (23): `∑ C(r, k) C(s + k, n) (-1) ^ (r - k) = C(s, n - r)` for a natural `r`, a real `s` and an integer `n`. The sum is over all integers `k`, and only the terms with `0 ≤ k ≤ r` are nonzero.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex19

def statement : Prop :=
  ∀ (r : ℕ) (s : ℝ) (n : ℤ),
    ∑ᶠ k : ℤ, TAOCP.binom (r : ℝ) k * TAOCP.binom (s + k) n * (-1 : ℝ) ^ ((r : ℤ) - k) =
      TAOCP.binom s (n - r)

end TAOCP.S1_2_6.Ex19
