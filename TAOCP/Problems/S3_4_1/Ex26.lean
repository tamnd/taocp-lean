/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-26 [M18]

Let `N₁` and `N₂` be independent Poisson deviates with means `μ₁ > μ₂ ≥ 0`. Prove or disprove:
(a) `N₁ + N₂` is Poisson with mean `μ₁ + μ₂`; (b) `N₁ - N₂` is Poisson with mean `μ₁ - μ₂`. The
answers: (a) is true, and holds without the condition on the means; (b) is false unless
`μ₂ = 0`, since otherwise `N₁ - N₂` can be negative. The laws are Mathlib's `poissonMeasure`, and
in (b) the difference is taken in `ℤ` and compared with the Poisson law carried to `ℤ`.

Kind: K2 for each part.
-/

namespace TAOCP.S3_4_1.Ex26

open MeasureTheory ProbabilityTheory
open scoped NNReal

def statement : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (N₁ N₂ : Ω → ℕ) (r₁ r₂ : ℝ≥0),
    IndepFun N₁ N₂ P → HasLaw N₁ (poissonMeasure r₁) P → HasLaw N₂ (poissonMeasure r₂) P →
      HasLaw (fun ω => N₁ ω + N₂ ω) (poissonMeasure (r₁ + r₂)) P) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N₁ N₂ : Ω → ℕ)
    (r₁ r₂ : ℝ≥0), r₂ < r₁ →
    IndepFun N₁ N₂ P → HasLaw N₁ (poissonMeasure r₁) P → HasLaw N₂ (poissonMeasure r₂) P →
      -- `r₂ < r₁`, so `r₁ - r₂` does not truncate in `ℝ≥0`
      (HasLaw (fun ω => (N₁ ω : ℤ) - N₂ ω) ((poissonMeasure (r₁ - r₂)).map (Nat.cast : ℕ → ℤ)) P ↔
        r₂ = 0)

end TAOCP.S3_4_1.Ex26
