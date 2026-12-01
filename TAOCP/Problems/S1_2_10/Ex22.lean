/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-22 [HM22]

Let `X` have the generating function `(q_1 + p_1 z) (q_2 + p_2 z) ... (q_n + p_n z)` with `p_k + q_k = 1`, and let `μ = EX = p_1 + ... + p_n`. Prove that `Pr(X ≤ μ r) ≤ (r^(-r) e^(r-1))^μ` for `0 < r ≤ 1`, and `Pr(X ≥ μ r) ≤ (r^(-r) e^(r-1))^μ` for `r ≥ 1`. Each `p_k` lies in `[0, 1]`. The statement has part (a), the only part that the exercise gives.

Kind: K1.
-/

open Polynomial

namespace TAOCP.S1_2_10.Ex22

/-- The bound `(r^(-r) e^(r-1))^μ`. -/
noncomputable def bound (r μ : ℝ) : ℝ := (r ^ (-r) * Real.exp (r - 1)) ^ μ

def statement : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ k, 0 ≤ p k ∧ p k ≤ 1) →
    ∀ r : ℝ,
      (0 < r → r ≤ 1 →
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (∑ k, p k) * r),
          (∏ k, (C (1 - p k) + C (p k) * X) : ℝ[X]).coeff j ≤ bound r (∑ k, p k)) ∧
      (1 ≤ r →
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (∑ k, p k) * r ≤ (j : ℝ)),
          (∏ k, (C (1 - p k) + C (p k) * X) : ℝ[X]).coeff j ≤ bound r (∑ k, p k))

end TAOCP.S1_2_10.Ex22
