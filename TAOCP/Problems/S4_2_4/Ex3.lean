/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-3 [15]

Under the logarithmic law, find the probability that a floating decimal number starts with the
two digits `23`. The two leading digits are `23` when `23 ≤ 100 f < 24` for the fraction part
`f = TAOCP.S4_2_4.frac 10 x`, and the law is `TAOCP.S4_2_4.IsLogLaw 10 μ`. The answer is
`log₁₀ 24 - log₁₀ 23`, about `1.85` percent.

Kind: K3.
-/

namespace TAOCP.S4_2_4.Ex3

open MeasureTheory Real

def statement : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsLogLaw 10 μ →
    μ.real {x | 23 ≤ 100 * frac 10 x ∧ 100 * frac 10 x < 24} = logb 10 24 - logb 10 23

end TAOCP.S4_2_4.Ex3
