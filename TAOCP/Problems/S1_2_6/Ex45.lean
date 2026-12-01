/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.Problems.S1_2_6.Ex42

/-!
# Exercise 1.2.6-45 [HM21]

Use the generalized binomial coefficient of exercise 42 to find `lim C(r, k) / r ^ k` as `r → ∞`. The answer is `1 / Γ(k + 1)`, which is `1 / k!` for a natural `k`. The statement is for every real `k > -1`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex45

/-- The value of the limit. -/
noncomputable def answer (k : ℝ) : ℝ := 1 / Real.Gamma (k + 1)

def statement : Prop :=
  ∀ k : ℝ, -1 < k →
    Filter.Tendsto (fun r : ℝ => Ex42.binomGen r k / r ^ k) Filter.atTop (nhds (answer k))

end TAOCP.S1_2_6.Ex45
