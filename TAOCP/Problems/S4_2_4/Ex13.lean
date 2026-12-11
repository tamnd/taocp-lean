/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-13 [M20]

Algorithm 4.2.1M shifts the product left once during normalization when `f_u f_v < 1 / b`, and
not at all otherwise. If `u` and `v` are independent and both follow the logarithmic law, find the
probability that no left shift is needed, that is, that `f_u f_v ≥ 1 / b`. The pair has the
product law `μ.prod ρ`. The answer is `1 / 2`.

Kind: K3.
-/

namespace TAOCP.S4_2_4.Ex13

open MeasureTheory

def statement : Prop :=
  ∀ b : ℝ, 1 < b → ∀ μ ρ : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ρ →
    IsLogLaw b μ → IsLogLaw b ρ →
      (μ.prod ρ).real {p | 1 / b ≤ frac b p.1 * frac b p.2} = 1 / 2

end TAOCP.S4_2_4.Ex13
