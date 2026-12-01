/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-24 [M15]

Explain why exercises 22 and 23 together prove Eq. (26). By induction on `n`, they give Eq. (26) for the infinitely many values `s = n - 1 - r + n t + m` with natural `m`, and both sides are polynomials in `s`. The formal core is Eq. (26) itself, in full. Eq. (26) reads `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k) = C(r + s - t n, n)`, for real `r`, `s`, `t` and an integer `n`. It is a polynomial identity in `r`, `s` and `t`: the factor `C(r - t k, k) r / (r - t k)` is a polynomial in `r` and `t`, see `term`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex24

/-- The factor `C(r - t k, k) r / (r - t k)` of Eq. (26). When `r = t k` the book cancels the zero denominator against a factor of the numerator, so the factor is the polynomial `(r / k) C(r - t k - 1, k - 1)` for `k ≠ 0` and `1` for `k = 0`. This is the form used here, for all `r` and `t`. It is zero for `k < 0`. -/
noncomputable def term (r t : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else r / k * TAOCP.binom (r - t * k - 1) (k - 1)

/-- The left side of Eq. (26): `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k)`, the sum over all integers `k`. Only the terms with `0 ≤ k ≤ n` are nonzero. -/
noncomputable def rothe (r s t : ℝ) (n : ℤ) : ℝ :=
  ∑ᶠ k : ℤ, term r t k * TAOCP.binom (s - t * (n - k)) (n - k)

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℤ), rothe r s t n = TAOCP.binom (r + s - t * n) n

end TAOCP.S1_2_6.Ex24
