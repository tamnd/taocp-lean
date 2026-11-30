/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-18 [M15]

Prove Eq. (22): `∑ C(r, m + k) C(s, n + k) = C(r + s, r - m + n)` for integers `m` and `n`, a natural `r` and a real `s`. The sum is over all integers `k` and only finitely many terms are nonzero.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex18

def statement : Prop :=
  ∀ (r : ℕ) (s : ℝ) (m n : ℤ),
    ∑ᶠ k : ℤ, TAOCP.binom (r : ℝ) (m + k) * TAOCP.binom s (n + k) =
      TAOCP.binom ((r : ℝ) + s) ((r : ℤ) - m + n)

end TAOCP.S1_2_6.Ex18
