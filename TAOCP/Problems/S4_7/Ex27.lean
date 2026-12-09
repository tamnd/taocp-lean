/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-27 [M22]

(D. Zeilberger.) Find a rule like (9) for the coefficients of `W(z) = V(z) V(qz) ⋯ V(q^(m-1) z)`, given `q`, `m` and `V(z) = 1 + V₁ z + V₂ z² + ⋯`, when `q` is not a root of unity. The answer comes from `W(qz) V(z) = W(z) V(q^m z)`: `W₀ = 1` and `Wₙ₊₁ = ∑_{k=1}^{n+1} (q^(mk) - q^(n+1-k)) Vₖ Wₙ₊₁₋ₖ / (q^(n+1) - 1)`. The pair `p` of the sum below is `(n + 1 - k, k - 1)`, and `V(az)` is Mathlib's `rescale a V`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex27

open Finset PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] (q : K) (m : ℕ) (V : K⟦X⟧), (∀ n : ℕ, q ^ (n + 1) ≠ 1) →
    constantCoeff V = 1 →
    let W := ∏ j ∈ Finset.range m, rescale (q ^ j) V
    coeff 0 W = 1 ∧ ∀ n : ℕ, coeff (n + 1) W =
      (∑ p ∈ antidiagonal n, (q ^ (m * (p.2 + 1)) - q ^ p.1) * coeff (p.2 + 1) V *
        coeff p.1 W) / (q ^ (n + 1) - 1)

end TAOCP.S4_7.Ex27
