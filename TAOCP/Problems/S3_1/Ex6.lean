/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-6 [M21]

Let `f` map `{0, ..., m - 1}` into itself and `X_{n+1} = f(X_n)` with `X_0 < m`.

(a) Show that there are `μ` and `λ` such that `X_0, ..., X_{μ+λ-1}` are distinct and
`X_{n+λ} = X_n` for `n ≥ μ`, and find the extreme values of `μ` and `λ`. The statement gives the
pair `(TAOCP.S3_1.mu, TAOCP.S3_1.lam)` with the shape `IsRho`, shows that no other pair has it,
and that `μ + λ ≤ m`; so `μ ≤ m - 1` and `1 ≤ λ ≤ m`. The bounds are reached: the rotation
`x ↦ (x + 1) mod m` from `0` has `μ = 0` and `λ = m`, and `x ↦ min (x + 1) (m - 1)` from `0` has
`μ = m - 1` and `λ = 1`.

(b) (Floyd.) Show that some `n > 0` has `X_n = X_{2n}`, that the least such `n` satisfies
`μ ≤ n ≤ μ + λ`, and that all `n > 0` with `X_n = X_{2n}` give the same value `X_n`.

(c) Design an algorithm that finds `μ` and `λ` in `O(μ + λ)` steps with a bounded amount of
memory. The algorithm is `TAOCP.S3_1.floydMuLam`: three loops, each run at most `N` times, that
keep two values of the sequence and two counters. The statement says that it returns `(μ, λ)`
whenever `N ≥ μ + λ`.

Kind: K1 for (a) and (b), K5 for (c).
-/

namespace TAOCP.S3_1.Ex6

open Function

-- In (a), `m - 1` with `0 < m` does not truncate.
def statement : Prop :=
  (∀ (m : ℕ) (g : ℕ → ℕ) (x : ℕ), (∀ y, y < m → g y < m) → x < m →
      IsRho (fun n => g^[n] x) (mu g x) (lam g x) ∧ mu g x + lam g x ≤ m ∧
      ∀ μ l : ℕ, IsRho (fun n => g^[n] x) μ l → μ = mu g x ∧ l = lam g x) ∧
    (∀ m : ℕ, 0 < m →
      mu (fun y => (y + 1) % m) 0 = 0 ∧ lam (fun y => (y + 1) % m) 0 = m ∧
      mu (fun y => min (y + 1) (m - 1)) 0 = m - 1 ∧ lam (fun y => min (y + 1) (m - 1)) 0 = 1) ∧
    ∀ (m : ℕ) (g : ℕ → ℕ) (x : ℕ), (∀ y, y < m → g y < m) → x < m →
      (∃ n, 0 < n ∧ g^[n] x = g^[2 * n] x) ∧
      (∀ n, IsLeast {n | 0 < n ∧ g^[n] x = g^[2 * n] x} n →
        mu g x ≤ n ∧ n ≤ mu g x + lam g x) ∧
      (∀ n r : ℕ, 0 < n → 0 < r → g^[n] x = g^[2 * n] x → g^[r] x = g^[2 * r] x →
        g^[n] x = g^[r] x) ∧
      ∀ N, mu g x + lam g x ≤ N → floydMuLam g x N = (mu g x, lam g x)

end TAOCP.S3_1.Ex6
