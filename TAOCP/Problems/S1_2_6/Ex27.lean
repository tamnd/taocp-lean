/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-27 [HM21]

Solve Example 4 by the result of exercise 25, and prove Eq. (26) from exercises 25 and 26.

(a) Example 4: `∑ A_k(r, t) A_(n-k)(s, t) = A_n(r + s, t)` for a natural `n`, where `A` is the polynomial of exercise 25.
(b) Eq. (26): `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k) = C(r + s - t n, n)` for real `r`, `s`, `t` and an integer `n`, with the factor `C(r - t k, k) r / (r - t k)` read as the polynomial `term` when `r = t k`.

The sum in (a) runs over the antidiagonal.

Kind: both K1.
-/

namespace TAOCP.S1_2_6.Ex27

/-- The polynomial `A_n(x, t)` of Example 4. For `n = 0` it is `1`. For `n ≥ 1` it is `(x / n) C(x - n t - 1, n - 1)`, which is the polynomial `C(x - n t, n) x / (x - n t)` after the factor `x - n t` is cancelled. -/
noncomputable def A (n : ℕ) (x t : ℝ) : ℝ :=
  if n = 0 then 1 else x / n * TAOCP.binom (x - n * t - 1) ((n : ℤ) - 1)

namespace a

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℕ),
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, A p.1 r t * A p.2 s t = A n (r + s) t

end a

namespace b

/-- The factor `C(r - t k, k) r / (r - t k)` of Eq. (26). When `r = t k` the book cancels the zero denominator against a factor of the numerator, so the factor is the polynomial `(r / k) C(r - t k - 1, k - 1)` for `k ≠ 0` and `1` for `k = 0`. This is the form used here, for all `r` and `t`. It is zero for `k < 0`. -/
noncomputable def term (r t : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else r / k * TAOCP.binom (r - t * k - 1) (k - 1)

/-- The left side of Eq. (26): `∑ C(r - t k, k) C(s - t (n - k), n - k) r / (r - t k)`, the sum over all integers `k`. Only the terms with `0 ≤ k ≤ n` are nonzero. -/
noncomputable def rothe (r s t : ℝ) (n : ℤ) : ℝ :=
  ∑ᶠ k : ℤ, term r t k * TAOCP.binom (s - t * (n - k)) (n - k)

def statement : Prop :=
  ∀ (r s t : ℝ) (n : ℤ), rothe r s t n = TAOCP.binom (r + s - t * n) n

end b

end TAOCP.S1_2_6.Ex27
