/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-38 [HM30]

(C. Ramus, 1834.) For natural `n`, positive natural `m` and integer `k`, the sum `C(n, k) + C(n, m + k) + C(n, 2m + k) + ...` equals `(1 / m) ∑_{0 ≤ j < m} (2 cos (j π / m)) ^ n cos (j (n - 2k) π / m)`. The statement sums over all integers `t` the terms `C(n, k + t m)`. For `0 ≤ k < m` the terms with `t < 0` are zero, which is the sum of the book, and the right side has period `m` in `k`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex38

def statement : Prop :=
  ∀ (n m : ℕ) (k : ℤ), 0 < m →
    ∑ᶠ t : ℤ, binom (n : ℝ) (k + t * m) =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        (2 * Real.cos (j * Real.pi / m)) ^ n * Real.cos (j * ((n : ℝ) - 2 * k) * Real.pi / m)

end TAOCP.S1_2_6.Ex38
