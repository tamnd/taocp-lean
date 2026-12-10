/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.2-2 [M20]

Does Theorem C stay true when `a`, the `u_j` and `u` may be real numbers? For reals,
`u ≡ u_j (modulo m_j)` means that `u - u_j` is an integer multiple of `m_j`. The answer is no.
The statement has two parts. Uniqueness survives: for pairwise coprime positive moduli
`m₀, ..., m_r` (at least one of them) with product `m`, two real solutions in the same window
`a ≤ u < a + m` are equal. Existence fails: not every choice of moduli and real data has a solution
in the window.

Kind: K2.
-/

namespace TAOCP.S4_3_2.Ex2

open scoped Function

def statement : Prop :=
  (∀ (r : ℕ) (m : Fin (r + 1) → ℕ), (∀ j, 0 < m j) → Pairwise (Nat.Coprime on m) →
    ∀ (a u v : ℝ) (w : Fin (r + 1) → ℝ),
      a ≤ u → u < a + ∏ j, (m j : ℝ) → a ≤ v → v < a + ∏ j, (m j : ℝ) →
      (∀ j, ∃ k : ℤ, u - w j = k * m j) → (∀ j, ∃ k : ℤ, v - w j = k * m j) → u = v) ∧
  ¬ (∀ (r : ℕ) (m : Fin (r + 1) → ℕ), (∀ j, 0 < m j) → Pairwise (Nat.Coprime on m) →
    ∀ (a : ℝ) (w : Fin (r + 1) → ℝ), ∃ u : ℝ,
      a ≤ u ∧ u < a + ∏ j, (m j : ℝ) ∧ ∀ j, ∃ k : ℤ, u - w j = k * m j)

end TAOCP.S4_3_2.Ex2
