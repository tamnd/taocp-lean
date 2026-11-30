/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-31 [M20]

Evaluate `∑ C(m - r + s, k) C(n + r - s, n - k) C(r + k, m + n)` in terms of `r`, `s`, `m` and `n`, for integers `m` and `n` and real `r` and `s`. The sum is over all integers `k`, and only the terms with `0 ≤ k ≤ n` are nonzero. The value is `C(r, m) C(s, n)`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex31

noncomputable def answer (r s : ℝ) (m n : ℤ) : ℝ := TAOCP.binom r m * TAOCP.binom s n

def statement : Prop :=
  ∀ (r s : ℝ) (m n : ℤ),
    ∑ᶠ k : ℤ, TAOCP.binom ((m : ℝ) - r + s) k * TAOCP.binom ((n : ℝ) + r - s) (n - k) *
        TAOCP.binom (r + k) (m + n) = answer r s m n

end TAOCP.S1_2_6.Ex31
