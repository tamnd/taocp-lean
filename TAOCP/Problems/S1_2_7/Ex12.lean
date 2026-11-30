/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-12 [M10]

Evaluate `H_∞^(1000) = ∑_{k ≥ 1} 1/k^1000` correct to at least 100 decimal places. The statement says that the value 1 is within `(1/2) 10^(-100)` of the sum.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex12

noncomputable def answer : ℝ := 1

def statement : Prop :=
  |(∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 1000) - answer| ≤ 1 / 2 * (1 / 10 : ℝ) ^ 100

end TAOCP.S1_2_7.Ex12
