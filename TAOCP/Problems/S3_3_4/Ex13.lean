/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-13 [HM22]

Lemma A needs `U` to be nonsingular. Show this by giving a singular matrix `U` whose form
`f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` of (17) is positive at every nonzero integer point but takes
values arbitrarily close to `0` there.

Kind: K3.
-/

namespace TAOCP.S3_3_4.Ex13

/-- The quadratic form `f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` of (17). -/
def form {t : ℕ} (U : Matrix (Fin t) (Fin t) ℝ) (x : Fin t → ℤ) : ℝ :=
  ∑ j, (∑ i, (x i : ℝ) * U i j) ^ 2

def statement : Prop :=
  ∃ (t : ℕ) (U : Matrix (Fin t) (Fin t) ℝ), U.det = 0 ∧
    (∀ x : Fin t → ℤ, x ≠ 0 → 0 < form U x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x : Fin t → ℤ, x ≠ 0 ∧ form U x < ε

end TAOCP.S3_3_4.Ex13
