/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-7 [M21]

(Brent.) Let `ℓ(n)` be the largest power of 2 that is at most `n` (`TAOCP.S3_1.ell`), and take
the sequence of exercise 6.

(a) Show that some `n > 0` has `X_n = X_{ℓ(n)-1}`, and express the least such `n` through `μ` and
`λ`. The statement gives the least element: `2 ^ ⌈lg max(μ + 1, λ)⌉ - 1 + λ`.

(b) Use this to design an algorithm that finds the period `λ` with little memory. The algorithm is
`TAOCP.S3_1.brentLam`: it keeps `X_n`, `X_{ℓ(n)-1}`, `n` and `ℓ(n)`, runs at most `N` rounds, and
returns `n + 1 - ℓ(n)` at the first `n` with `X_n = X_{ℓ(n)-1}`. The statement says that the
result is `λ` whenever `N ≥ 3 (μ + λ)`.

Kind: K1 for (a), K5 for (b).
-/

namespace TAOCP.S3_1.Ex7

open Function

-- `ell n` is a power of 2, so `ell n - 1` does not truncate; nor does `2 ^ e - 1`.
def statement : Prop :=
  ∀ (m : ℕ) (g : ℕ → ℕ) (x : ℕ), (∀ y, y < m → g y < m) → x < m →
    IsLeast {n | 0 < n ∧ g^[n] x = g^[ell n - 1] x}
        (2 ^ Nat.clog 2 (max (mu g x + 1) (lam g x)) - 1 + lam g x) ∧
      ∀ N, 3 * (mu g x + lam g x) ≤ N → brentLam g x N = lam g x

end TAOCP.S3_1.Ex7
