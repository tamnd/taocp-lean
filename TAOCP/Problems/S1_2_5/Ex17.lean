/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-17 [HM20]

Let `α₁, ..., α_k` and `β₁, ..., β_k` be real numbers with the same sum, and suppose that no `β_i` is a negative integer. Show that the infinite product over `n ≥ 1` of `((n + α₁) ... (n + α_k)) / ((n + β₁) ... (n + β_k))` converges to `Γ(1+β₁) ... Γ(1+β_k) / (Γ(1+α₁) ... Γ(1+α_k))`. The product is the limit of its partial products. Mathlib has `Γ = 0` at the poles and `x / 0 = 0`, so the statement also covers the case where some `α_i` is a negative integer: both sides are 0.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_5.Ex17

def statement : Prop :=
  ∀ (k : ℕ) (α β : Fin k → ℝ), ∑ i, α i = ∑ i, β i → (∀ (i : Fin k) (m : ℕ), β i ≠ -((m : ℝ) + 1)) →
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, ((∏ i, ((n : ℝ) + α i)) / ∏ i, ((n : ℝ) + β i)))
      atTop (𝓝 ((∏ i, Real.Gamma (1 + β i)) / ∏ i, Real.Gamma (1 + α i)))

end TAOCP.S1_2_5.Ex17
