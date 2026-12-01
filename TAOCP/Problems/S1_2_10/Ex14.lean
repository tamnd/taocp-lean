/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-14 [HM30]

A. de Moivre. Show that the binomial distribution of Eq. (18) of Section 1.2.10, with generating function `(q + p z)^n`, approaches the normal distribution in the sense of exercise 13. The mean is `n p` and the deviation is `√(p q n)`. The probability `p` is fixed, with `0 < p < 1`, and `q = 1 - p`.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_10.Ex14

def statement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ,
    Tendsto (fun n : ℕ =>
        Complex.exp (-(Complex.I * t * (n * p) / Real.sqrt (p * (1 - p) * n))) *
          ((1 - p : ℝ) + p * Complex.exp (Complex.I * t / Real.sqrt (p * (1 - p) * n))) ^ n)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2)))

end TAOCP.S1_2_10.Ex14
