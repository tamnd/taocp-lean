/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-4 [M20]

Prove the relations (8): if `X` and `Y` are independent with distribution functions `F` and `G`,
then `max(X, Y)` has the distribution function `F(x) G(x)` and `min(X, Y)` has
`1 - (1 - F(x)) (1 - G(x))`. The variables are measurable real functions on a probability space.

Kind: K1.
-/

namespace TAOCP.S3_4_1.Ex4

open MeasureTheory ProbabilityTheory

def statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
    Measurable X → Measurable Y → IndepFun X Y P → ∀ x : ℝ,
      P.real {ω | max (X ω) (Y ω) ≤ x} = P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ x} ∧
      P.real {ω | min (X ω) (Y ω) ≤ x} =
        1 - (1 - P.real {ω | X ω ≤ x}) * (1 - P.real {ω | Y ω ≤ x})

end TAOCP.S3_4_1.Ex4
