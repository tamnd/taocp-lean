/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-5 [15]

Estimate `8!` with the refined form of Stirling's approximation, `√(2π n) (n/e)^n (1 + 1/(12 n))`. The statement says that the estimate for `n = 8` is within 1/2 of the integer `answer`. The value of `8!` is 40320.

Kind: K3.
-/

namespace TAOCP.S1_2_5.Ex5

/-- The refined Stirling estimate of `n!`. -/
noncomputable def stirlingRefined (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n * (1 + 1 / (12 * (n : ℝ)))

def answer : ℤ := 40318

def statement : Prop :=
  |stirlingRefined 8 - answer| < 1 / 2

end TAOCP.S1_2_5.Ex5
