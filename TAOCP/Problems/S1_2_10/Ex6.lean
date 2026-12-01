/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-6 [HM27]

Find the third semi-invariant `κ_3` of the distributions (8), (18) and (20) of Section 1.2.10. Here `κ_3` is the third derivative at `t = 0` of `ln G(e^t)`, as in Eq. (23). The distribution (8) has `G_n(z) = (z + 1) ... (z + n - 1) / n!`, and the answer is `H_n - 3 H_n^(2) + 2 H_n^(3)`. The coin of (18) has `κ_3 = n p (1 - p) (1 - 2 p)`, for `0 ≤ p ≤ 1`. The uniform law (20) on `1, ..., n` is symmetric about its mean, so `κ_3 = 0`.

Kind: K3 for each part.
-/

namespace TAOCP.S1_2_10.Ex6

open TAOCP.S1_2_10

/-- The values of `κ_3` for (8), as a function of `n`, for (18), as a function of `p` and `n`, and for (20), as a function of `n`. -/
noncomputable def answer : (ℕ → ℝ) × (ℝ → ℕ → ℝ) × (ℕ → ℝ) :=
  (fun n => (harmonic n : ℝ) - 3 * (harmonicPow 2 n : ℝ) + 2 * (harmonicPow 3 n : ℝ),
   fun p n => n * p * (1 - p) * (1 - 2 * p),
   fun _ => 0)

def statement : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    kappa (fun z : ℝ => ∏ k ∈ Finset.Icc 2 n, (z + k - 1) / k) 3 = answer.1 n) ∧
  (∀ (p : ℝ) (n : ℕ), 0 ≤ p → p ≤ 1 →
    kappa (fun z : ℝ => (1 - p + p * z) ^ n) 3 = answer.2.1 p n) ∧
  (∀ n : ℕ, 1 ≤ n →
    kappa (fun z : ℝ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, z ^ k) 3 = answer.2.2 n)

end TAOCP.S1_2_10.Ex6
