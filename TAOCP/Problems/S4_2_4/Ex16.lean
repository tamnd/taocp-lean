/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.2.4-16 [HM28]

(P. Diaconis.) Let each `P₀(n)` be `0` or `1`, and form `P_{m+1}(n)` by repeated averaging as in
Eq. (9). Show that if `P₁(n)` has no limit as `n → ∞`, then no `P_m(n)` has a limit either. The
book's hint, a Tauberian lemma on sequences with `a_{n+1} ≤ a_n + M / n`, is not stated.

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex16

open Filter Topology

def statement : Prop :=
  ∀ P : ℕ → ℕ → ℝ, (∀ n, P 0 n = 0 ∨ P 0 n = 1) →
    (∀ m n, 1 ≤ n → P (m + 1) n = (∑ k ∈ Finset.Icc 1 n, P m k) / n) →
    (¬ ∃ L, Tendsto (P 1) atTop (𝓝 L)) →
    ∀ m, ¬ ∃ L, Tendsto (P m) atTop (𝓝 L)

end TAOCP.S4_2_4.Ex16
