/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-15 [HM23]

A quantity has the Poisson distribution with mean `μ` when it takes the value `k` with probability `e^(-μ) μ^k / k!`. (a) Find the generating function. It is `e^(μ (z - 1))`. (b) Find the semi-invariants. Every one of them is `μ`. (c) Show that the Poisson distribution with mean `n p` approaches the normal distribution as `n → ∞`, in the sense of exercise 13, for fixed `p > 0`. The mean is `n p` and the deviation is `√(n p)`. The statement has the three parts, for `μ ≥ 0`.

Kind: K3 for (a) and (b), K1 for (c).
-/

open Filter Topology

namespace TAOCP.S1_2_10.Ex15

open TAOCP.S1_2_10

/-- The generating function (a), at a complex number `z`. -/
noncomputable def answer (μ : ℝ) (z : ℂ) : ℂ := Complex.exp (μ * (z - 1))

/-- The value of every semi-invariant `κ_n`, for `n ≥ 1`. -/
def kap (μ : ℝ) : ℝ := μ

def statement : Prop :=
  (∀ (μ : ℝ), 0 ≤ μ → ∀ z : ℂ,
    HasSum (fun k : ℕ => (Real.exp (-μ) * μ ^ k / (k.factorial : ℝ) : ℝ) * z ^ k) (answer μ z)) ∧
  (∀ (μ : ℝ), 0 ≤ μ → ∀ n : ℕ, 1 ≤ n →
    kappa (fun z : ℝ => Real.exp (μ * (z - 1))) n = kap μ) ∧
  (∀ p : ℝ, 0 < p → ∀ t : ℝ,
    Tendsto (fun n : ℕ =>
        Complex.exp (-(Complex.I * t * (n * p) / Real.sqrt (n * p))) *
          answer (n * p) (Complex.exp (Complex.I * t / Real.sqrt (n * p))))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))))

end TAOCP.S1_2_10.Ex15
