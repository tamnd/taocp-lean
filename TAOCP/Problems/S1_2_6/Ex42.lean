/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_6.Ex40

/-!
# Exercise 1.2.6-42 [HM10]

Express the binomial coefficient `C(r, k)` by the beta function of exercise 40. The answer is `1 / ((r + 1) B(k + 1, r - k + 1))`, for natural `k` and real `r > k - 1`, which is where the beta function is defined. The same formula, with a real `k`, is the generalized coefficient `binomGen` used in exercises 44 and 45.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex42

/-- The generalized binomial coefficient with real lower index, defined by the answer of this exercise. -/
noncomputable def binomGen (r k : ℝ) : ℝ := 1 / ((r + 1) * Ex40.beta (k + 1) (r - k + 1))

def statement : Prop :=
  ∀ (r : ℝ) (k : ℕ), (k : ℝ) - 1 < r → binom r k = binomGen r k

end TAOCP.S1_2_6.Ex42
