/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.7-2 [20]

Let `U` and `V` have integer coefficients with `V₀ ≠ 0`, and let `W = U / V`. Find a recurrence for the numbers `W'ₙ = V₀^(n+1) Wₙ` that uses only integers. The answer: `W'₀ = U₀` and `W'ₙ = V₀ⁿ Uₙ - ∑_{k=1}^{n} V₀^(k-1) Vₖ W'ₙ₋ₖ`; in particular every `W'ₙ` is an integer, so the division can be done in integers, with one division by `V₀^(n+1)` at the end. Below the term of the sum for `n + 1` with `k = p.2 + 1` is written with the pair `p = (n + 1 - k, k - 1)` of the antidiagonal of `n`.

Kind: K1.
-/

namespace TAOCP.S4_7.Ex2

open Finset PowerSeries

def statement : Prop :=
  ∀ U V : ℤ⟦X⟧, constantCoeff V ≠ 0 →
    let v0 : ℚ := (constantCoeff V : ℤ)
    let W : ℚ⟦X⟧ := map (Int.castRingHom ℚ) U * (map (Int.castRingHom ℚ) V)⁻¹
    let W' : ℕ → ℚ := fun n => v0 ^ (n + 1) * coeff n W
    W' 0 = (coeff 0 U : ℤ) ∧
      (∀ n, W' (n + 1) = v0 ^ (n + 1) * (coeff (n + 1) U : ℤ) -
        ∑ p ∈ antidiagonal n, v0 ^ p.2 * (coeff (p.2 + 1) V : ℤ) * W' p.1) ∧
      ∀ n, ∃ c : ℤ, W' n = c

end TAOCP.S4_7.Ex2
