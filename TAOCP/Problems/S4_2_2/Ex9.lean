/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-9 [M22]

Prove (33): `u ≈ v (ε₁)` and `v ≈ w (ε₂)` give `u ∼ w (ε₁ + ε₂)`. Show also that the conclusion
cannot be replaced by `u ≈ w (ε₁ + ε₂)`.

The first part is stated for pairs `(e, f)` in any base `b > 1` and excess `q`. The second part
gives normalized eight-digit decimal numbers, excess `0`, and positive `ε₁`, `ε₂` for which
`u ≈ v (ε₁)` and `v ≈ w (ε₂)` hold but `u ≈ w (ε₁ + ε₂)` does not.

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex9

open TAOCP.S4_2_1

def statement : Prop :=
  (∀ b : ℕ, 1 < b → ∀ (q : ℤ) (ε₁ ε₂ : ℝ) (u v w : ℤ × ℝ),
      Approx b q ε₁ u v → Approx b q ε₂ v w → Sim b q (ε₁ + ε₂) u w) ∧
    ∃ (ε₁ ε₂ : ℚ) (u v w : ℤ × ℚ), 0 < ε₁ ∧ 0 < ε₂ ∧ Normalized 10 8 u.2 ∧
      Normalized 10 8 v.2 ∧ Normalized 10 8 w.2 ∧ Approx 10 0 ε₁ u v ∧ Approx 10 0 ε₂ v w ∧
      ¬ Approx 10 0 (ε₁ + ε₂) u w

end TAOCP.S4_2_2.Ex9
