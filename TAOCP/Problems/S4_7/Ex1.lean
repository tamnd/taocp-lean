/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-1 [M10]

Explain how to divide `U(z)` by `V(z)` when `V₀ = 0`. Write a nonzero `V` as `V = z^m V̂` with `V̂(0) ≠ 0` (every nonzero power series over a field has this form). The answer: a power series quotient `Q` with `U = Q V` exists exactly when `U₀ = ⋯ = U_{m-1} = 0`, and then it is unique: shift `U` down by `m` places and divide by `V̂` with the usual rule.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex1

open PowerSeries

def statement : Prop :=
  ∀ (K : Type) [Field K] (U V V' : K⟦X⟧) (m : ℕ), V = X ^ m * V' → constantCoeff V' ≠ 0 →
    ((∃ Q, U = Q * V) ↔ ∀ j < m, coeff j U = 0) ∧
      ∀ Q, U = Q * V → Q = mk (fun i => coeff (i + m) U) * V'⁻¹

end TAOCP.S4_7.Ex1
