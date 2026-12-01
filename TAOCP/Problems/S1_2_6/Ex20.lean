/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-20 [M20]

Prove Eq. (24) and Eq. (25).

(a) `∑ C(r - k, m) C(s, k - t) (-1) ^ (k - t) = C(r - t - s, r - t - m)`, the sum over `0 ≤ k ≤ r`, for naturals `t`, `r`, `m` and real `s`.
(b) `∑ C(r - k, m) C(s + k, n) = C(r + s + 1, m + n + 1)`, the sum over `0 ≤ k ≤ r`, for naturals `r`, `m`, and integers `n ≥ s ≥ 0`.

Kind: both K1.
-/

namespace TAOCP.S1_2_6.Ex20

namespace a

def statement : Prop :=
  ∀ (t r m : ℕ) (s : ℝ),
    ∑ k ∈ Finset.range (r + 1),
        TAOCP.binom ((r : ℝ) - k) (m : ℤ) * TAOCP.binom s ((k : ℤ) - t) * (-1 : ℝ) ^ ((k : ℤ) - t) =
      TAOCP.binom ((r : ℝ) - t - s) ((r : ℤ) - t - m)

end a

namespace b

def statement : Prop :=
  ∀ (r m n s : ℕ), s ≤ n →
    ∑ k ∈ Finset.range (r + 1), TAOCP.binom ((r : ℝ) - k) (m : ℤ) * TAOCP.binom ((s : ℝ) + k) (n : ℤ) =
      TAOCP.binom ((r : ℝ) + s + 1) ((m : ℤ) + n + 1)

end b

end TAOCP.S1_2_6.Ex20
