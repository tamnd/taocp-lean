/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-23 [M13]

Assume Eq. (26) holds for `(r, s, t, n)` and for `(r, s - t, t, n - 1)`. Prove that it holds for `(r, s + 1, t, n)`. Eq. (26) is as in exercise 22, with `r ≠ t k` for `0 ≤ k ≤ n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex23

/-- The left side of Eq. (26): `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k)`, the sum over all integers `k`. The factor `r / (r - t k)` needs `r ≠ t k` for `0 ≤ k ≤ n`, which the statement assumes. Only the terms with `0 ≤ k ≤ n` are nonzero. -/
noncomputable def rothe (r s t : ℝ) (n : ℤ) : ℝ :=
  ∑ᶠ k : ℤ, TAOCP.binom (r - t * k) k * TAOCP.binom (s - t * (n - k)) (n - k) * (r / (r - t * k))

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℤ), (∀ k : ℤ, 0 ≤ k → k ≤ n → r - t * k ≠ 0) →
    rothe r s t n = TAOCP.binom (r + s - t * n) n →
    rothe r (s - t) t (n - 1) = TAOCP.binom (r + (s - t) - t * ((n - 1 : ℤ) : ℝ)) (n - 1) →
    rothe r (s + 1) t n = TAOCP.binom (r + (s + 1) - t * n) n

end TAOCP.S1_2_6.Ex23
