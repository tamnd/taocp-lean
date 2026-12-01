/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.10-13 [HM38]

A sequence of generating functions `G_n` with means `μ_n` and deviations `σ_n` approaches a normal distribution when `e^(-i t μ_n / σ_n) G_n(e^(i t / σ_n))` tends to `e^(-t^2/2)` for every real `t`. Show this for the `G_n` of Eq. (8) of Section 1.2.10, which is `(z + 1) (z + 2) ... (z + n - 1) / n!`, with `μ_n = H_n - 1` and `σ_n^2 = H_n - H_n^(2)`.

Kind: K1.
-/

open Filter Topology

namespace TAOCP.S1_2_10.Ex13

/-- The mean of `G_n`. -/
noncomputable def mu (n : ℕ) : ℝ := (harmonic n : ℝ) - 1

/-- The standard deviation of `G_n`. -/
noncomputable def sigma (n : ℕ) : ℝ := Real.sqrt ((harmonic n : ℝ) - (harmonicPow 2 n : ℝ))

/-- The generating function (8) at the complex number `z`. -/
noncomputable def G (n : ℕ) (z : ℂ) : ℂ := ∏ k ∈ Finset.Icc 2 n, (z + k - 1) / k

def statement : Prop :=
  ∀ t : ℝ,
    Tendsto (fun n : ℕ =>
        Complex.exp (-(Complex.I * t * mu n / sigma n)) * G n (Complex.exp (Complex.I * t / sigma n)))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2)))

end TAOCP.S1_2_10.Ex13
