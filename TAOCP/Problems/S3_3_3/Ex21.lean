/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-21 [HM23]

A result of R. R. Coveyou. Average over all real `x` in `[0, 1)` instead of the integers: with `{t}` the fractional part and `0 ≤ θ < 1`, the serial correlation of `x ↦ {a x + θ}` is `C = (∫₀¹ x {a x + θ} dx - (∫₀¹ x dx)²) / (∫₀¹ x² dx - (∫₀¹ x dx)²)`. What is `C` for an integer `a`? The answer is `(1 - 6θ + 6θ²)/a`. It needs `a ≠ 0`; for `a = 0` the map is constant.

Kind: K3.
-/

namespace TAOCP.S3_3_3.Ex21

noncomputable def answer (a : ℤ) (θ : ℝ) : ℝ := (1 - 6 * θ + 6 * θ ^ 2) / a

def statement : Prop :=
  ∀ (a : ℤ) (θ : ℝ), a ≠ 0 → 0 ≤ θ → θ < 1 →
    ((∫ x in (0 : ℝ)..1, x * Int.fract (a * x + θ)) - (∫ x in (0 : ℝ)..1, x) ^ 2) /
      ((∫ x in (0 : ℝ)..1, x ^ 2) - (∫ x in (0 : ℝ)..1, x) ^ 2) = answer a θ

end TAOCP.S3_3_3.Ex21
