/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-4 [M18]

A table of logarithms is looked up by the value of `x`, and its front pages wear out first. An
antilogarithm table is looked up by `log₁₀ x`, and only the part `(log₁₀ x) mod 1` matters for the
page. Which pages wear out first? None: under the logarithmic law that part is uniform on
`[0, 1)`, so every range `[u, v)` of it is used with probability `v - u` and the pages wear evenly.

Kind: K1.
-/

namespace TAOCP.S4_2_4.Ex4

open MeasureTheory Real Set

def statement : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsLogLaw 10 μ →
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      μ.real {x | Int.fract (logb 10 x) ∈ Ico u v} = v - u

end TAOCP.S4_2_4.Ex4
