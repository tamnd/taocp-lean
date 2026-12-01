/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-5 [M13]

Find the mean and the standard deviation of the distribution of Fig. 11 of Section 1.2.10, which is the number of heads in 12 tosses of a coin that shows heads with probability `3/5`. The mean is `36/5` and the variance is `72/25`, so the standard deviation is `6 √2 / 5`.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex5

open TAOCP.S1_2_10

/-- The mean and the standard deviation. -/
noncomputable def answer : ℚ × ℝ := (36 / 5, 6 * Real.sqrt 2 / 5)

def statement : Prop :=
  mean (coin (3 / 5) 12) = answer.1 ∧ Real.sqrt (var (coin (3 / 5) 12) : ℝ) = answer.2

end TAOCP.S1_2_10.Ex5
