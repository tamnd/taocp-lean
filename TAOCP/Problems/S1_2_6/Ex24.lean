/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-24 [M15]

Exercises 22 and 23 together prove Eq. (26). The formal core is Eq. (26) itself: `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k) = C(r + s - t n, n)` for real `r`, `s`, `t`, an integer `n`, and `r ≠ t k` for `0 ≤ k ≤ n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex24

/-- The left side of Eq. (26): `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k)`, the sum over all integers `k`. The factor `r / (r - t k)` needs `r ≠ t k` for `0 ≤ k ≤ n`, which the statement assumes. Only the terms with `0 ≤ k ≤ n` are nonzero. -/
noncomputable def rothe (r s t : ℝ) (n : ℤ) : ℝ :=
  ∑ᶠ k : ℤ, TAOCP.binom (r - t * k) k * TAOCP.binom (s - t * (n - k)) (n - k) * (r / (r - t * k))

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℤ), (∀ k : ℤ, 0 ≤ k → k ≤ n → r - t * k ≠ 0) →
    rothe r s t n = TAOCP.binom (r + s - t * n) n

end TAOCP.S1_2_6.Ex24
