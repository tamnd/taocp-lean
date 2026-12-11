/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-11 [M15]

If `U` follows the logarithmic law, show that `1 / U` follows it too. The law of `1 / U` is the
image of the law `μ` of `U` under `x ↦ 1 / x`; the statement is for every base `b > 1`.

Kind: K1.
-/

namespace TAOCP.S4_2_4.Ex11

open MeasureTheory

def statement : Prop :=
  ∀ b : ℝ, 1 < b → ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsLogLaw b μ →
    IsLogLaw b (μ.map (fun x => 1 / x))

end TAOCP.S4_2_4.Ex11
