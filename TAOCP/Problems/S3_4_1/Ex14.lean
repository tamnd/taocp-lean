/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-14 [M21]

If `X` has the continuous distribution function `F` and `c` is a constant, possibly negative,
what is the distribution function of `c X`? The answer is `F(x / c)` for `c > 0`, the step
`[x ≥ 0]` for `c = 0`, and `1 - F(x / c)` for `c < 0`. The law of `X` is a probability measure
`μ` on `ℝ` with Mathlib's distribution function `cdf μ`, and the law of `c X` is the image of `μ`.

Kind: K3.
-/

namespace TAOCP.S3_4_1.Ex14

open MeasureTheory ProbabilityTheory

def statement : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Continuous (cdf μ) → ∀ c x : ℝ,
    cdf (μ.map (c * ·)) x =
      if 0 < c then cdf μ (x / c)
      else if c = 0 then (if 0 ≤ x then 1 else 0) else 1 - cdf μ (x / c)

end TAOCP.S3_4_1.Ex14
