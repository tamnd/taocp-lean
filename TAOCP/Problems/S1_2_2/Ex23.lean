/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-23 [M25]

Prove that `ln xy = ln x + ln y` with the area under the curve `1/t` of Fig. 6. The exercise asks for a geometric proof. The statement defines the natural logarithm as this area, the integral of `1/t` from 1 to `x`, and does not use `Real.log`. The geometric argument is in the handbook.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex23

/-- The area under `1/t` from 1 to `x`, with a sign when `x < 1`. -/
noncomputable def area (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, 1 / t

def statement : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → area (x * y) = area x + area y

end TAOCP.S1_2_2.Ex23
