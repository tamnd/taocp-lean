/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-5 [M00]

What happens when a power series is reverted twice? Let `P = P₁ z + P₂ z² + ⋯` with `P₁ ≠ 0`, and let `Q` with `Q₀ = 0` be its reversion, so `P(Q(z)) = z`. The answer: reverting `Q` gives `P` back. That is, `Q(P(z)) = z`, and `P` is the only series `R` with `R₀ = 0` and `Q(R(z)) = z`. Composition is Mathlib's `PowerSeries.subst`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex5

open PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] (P Q : K⟦X⟧), constantCoeff P = 0 → coeff 1 P ≠ 0 →
    constantCoeff Q = 0 → P.subst Q = X →
      Q.subst P = X ∧ ∀ R : K⟦X⟧, constantCoeff R = 0 → Q.subst R = X → R = P

end TAOCP.S4_7.Ex5
