/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-31 [HM39]

Part (a): if `a₁² + ... + aₙ² = 1` and `X₁, ..., Xₙ` are independent normal deviates with mean 0
and variance 1, then `a₁ X₁ + ... + aₙ Xₙ` is normal with mean 0 and variance 1. The laws are
Mathlib's `gaussianReal`. The later parts, on generating normal deviates from old ones by a
recurrence and on the quality of that method, are not stated.

Kind: K1.
-/

namespace TAOCP.S3_4_1.Ex31

open MeasureTheory ProbabilityTheory

def statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (a : Fin n → ℝ) (X : Fin n → Ω → ℝ),
    ∑ i, a i ^ 2 = 1 → iIndepFun X P → (∀ i, HasLaw (X i) (gaussianReal 0 1) P) →
      HasLaw (fun ω => ∑ i, a i * X i ω) (gaussianReal 0 1) P

end TAOCP.S3_4_1.Ex31
