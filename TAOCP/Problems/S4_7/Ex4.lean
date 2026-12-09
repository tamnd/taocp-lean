/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-4 [HM23]

Show that small changes to Euler's rule (9) compute `e^{V(z)}` when `V₀ = 0` and `ln V(z)` when `V₀ = 1`. The answer comes from the differential equations `W' = W V'` and `W' V = V'`. For `W = e^{V}` the rule is `W₀ = 1` and `(n + 1) Wₙ₊₁ = ∑_{k=1}^{n+1} k Vₖ Wₙ₊₁₋ₖ`. For `W = ln V` the rule is `W₀ = 0` and `(n + 1) Wₙ₊₁ = (n + 1) Vₙ₊₁ - ∑_{k=1}^{n} k Wₖ Vₙ₊₁₋ₖ`. In the sums below the pair `p` runs over the antidiagonal of `n`. The series `e^{V}` is Mathlib's `exp` composed with `V`, and `ln V` is Mathlib's `logOf V`, the series of `ln(1 + x)` composed with `V - 1`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex4

open Finset PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (V : K⟦X⟧),
    (constantCoeff V = 0 →
      let W := (exp K).subst V
      coeff 0 W = 1 ∧ ∀ n : ℕ, ((n : K) + 1) * coeff (n + 1) W =
        ∑ p ∈ antidiagonal n, ((p.2 : K) + 1) * coeff (p.2 + 1) V * coeff p.1 W) ∧
    (constantCoeff V = 1 →
      let W := logOf V
      coeff 0 W = 0 ∧ ∀ n : ℕ, ((n : K) + 1) * coeff (n + 1) W =
        ((n : K) + 1) * coeff (n + 1) V -
          ∑ p ∈ antidiagonal n, (p.1 : K) * coeff p.1 W * coeff (p.2 + 1) V)

end TAOCP.S4_7.Ex4
