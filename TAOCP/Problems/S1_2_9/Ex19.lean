/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-19 [HM32]

Gauss, 1812. With `H_x = ∑_(n ≥ 1) (1 / n - 1 / (n + x))`, prove that for integers `0 < p < q` the number `H_(p/q)` equals `q / p - (π / 2) cot (p π / q) - ln (2 q) + 2 ∑_(0 < k < q / 2) cos (2 p k π / q) ln sin (k π / q)`. This is about real series. The statement says that the series for `H_(p/q)` converges to this value.

Kind: K1.
-/

namespace TAOCP.S1_2_9.Ex19

/-- The closed form of `H_(p/q)`. -/
noncomputable def answer (p q : ℕ) : ℝ :=
  (q : ℝ) / p - Real.pi / 2 * Real.cot (p * Real.pi / q) - Real.log (2 * q) +
    2 * ∑ k ∈ (Finset.range q).filter (fun k => 0 < k ∧ 2 * k < q),
      Real.cos (2 * p * k * Real.pi / q) * Real.log (Real.sin (k * Real.pi / q))

def statement : Prop :=
  ∀ p q : ℕ, 0 < p → p < q →
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + (p : ℝ) / q)) (answer p q)

end TAOCP.S1_2_9.Ex19
