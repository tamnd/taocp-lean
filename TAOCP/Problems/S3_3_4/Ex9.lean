/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-9 [HM32]

Hermite's inequality (1846). Let `U` be a nonsingular real `t × t` matrix and
`f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` the positive definite quadratic form of (17), with the rows
`U_i` of `U`. Its least value `θ` at a nonzero integer point satisfies
`θ ≤ (4/3)^{(t-1)/2} |det U|^{2/t}`; here: some nonzero integer point has a value of `f` at
most this bound.

Kind: K1.
-/

namespace TAOCP.S3_3_4.Ex9

/-- The quadratic form `f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` of (17). -/
def form {t : ℕ} (U : Matrix (Fin t) (Fin t) ℝ) (x : Fin t → ℤ) : ℝ :=
  ∑ j, (∑ i, (x i : ℝ) * U i j) ^ 2

def statement : Prop :=
  ∀ (t : ℕ) (U : Matrix (Fin t) (Fin t) ℝ), 0 < t → U.det ≠ 0 →
    ∃ x : Fin t → ℤ, x ≠ 0 ∧
      form U x ≤ (4 / 3 : ℝ) ^ (((t : ℝ) - 1) / 2) * |U.det| ^ ((2 : ℝ) / t)

end TAOCP.S3_3_4.Ex9
