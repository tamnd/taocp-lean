/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-17 [M25]

Take real numbers `U_0, ..., U_{n-1}` and `V_0, ..., V_{n-1}` with means `ū` and `v̄`, and let `a_k = U_k - ū` and `b_k = V_k - v̄`.

(a) Show that the correlation coefficient (24), `corr U V`, equals `N / D` with `N = ∑ a_k b_k` and `D = √(∑ a_k ^ 2 ∑ b_k ^ 2)`.

(b) Show that `N ^ 2 ≤ D ^ 2`, so that `-1 ≤ C ≤ 1`, and find a formula for `D ^ 2 - N ^ 2`. The statement gives Lagrange's identity: `D ^ 2 - N ^ 2` is half the sum of `(a_k b_j - a_j b_k) ^ 2` over all ordered pairs `(j, k)`.

(c) Show that if `C = ±1` then `α U_k + β V_k = r` for all `k`, for some constants with `α` and `β` not both zero.

When the denominator of (24) is zero, `corr U V` is `0`, as division by zero gives `0` in Lean.

Kind: K3.
-/

namespace TAOCP.S3_3_2.Ex17

def statement : Prop :=
  ∀ (n : ℕ) (U V a b : Fin n → ℝ),
    (∀ k, a k = U k - (∑ j, U j) / n) → (∀ k, b k = V k - (∑ j, V j) / n) →
    corr U V = (∑ k, a k * b k) / Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) ∧
    ((∑ k, a k * b k) ^ 2 ≤ Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) ^ 2 ∧
      -1 ≤ corr U V ∧ corr U V ≤ 1 ∧
      Real.sqrt ((∑ k, a k ^ 2) * ∑ k, b k ^ 2) ^ 2 - (∑ k, a k * b k) ^ 2 =
        1 / 2 * ∑ j, ∑ k, (a k * b j - a j * b k) ^ 2) ∧
    (corr U V = 1 ∨ corr U V = -1 →
      ∃ α β r : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ k, α * U k + β * V k = r)

end TAOCP.S3_3_2.Ex17
