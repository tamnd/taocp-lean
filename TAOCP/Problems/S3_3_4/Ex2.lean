/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-2 [HM20]

Let the rows `V₁, …, V_t` of a nonsingular real matrix `V` span the lattice `L₀` of all integer
combinations `y₁ V₁ + ⋯ + y_t V_t` (Eq. (10)), and let the rows `U₁, …, U_t` of `U` satisfy
`U_i · V_j = δ_{ij}` (Eq. (19)). Show that over all families of parallel hyperplanes that cover
`L₀`, the largest distance between neighbouring hyperplanes is `1/θ^{1/2}`, where `θ` is the
least value at a nonzero integer point of the form `f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` of (17).

Kind: K1.
-/

namespace TAOCP.S3_3_4.Ex2

open TAOCP.S3_3_4

/-- The lattice of integer combinations of the rows of `V`. -/
def lattice {t : ℕ} (V : Matrix (Fin t) (Fin t) ℝ) : Set (Fin t → ℝ) :=
  {v | ∃ y : Fin t → ℤ, v = fun j => ∑ i, (y i : ℝ) * V i j}

/-- The quadratic form `f(x) = (x₁ U₁ + ⋯ + x_t U_t)²` of (17). -/
def form {t : ℕ} (U : Matrix (Fin t) (Fin t) ℝ) (x : Fin t → ℤ) : ℝ :=
  ∑ j, (∑ i, (x i : ℝ) * U i j) ^ 2

def statement : Prop :=
  ∀ (t : ℕ) (U V : Matrix (Fin t) (Fin t) ℝ), 0 < t → V.det ≠ 0 → V * U.transpose = 1 →
    IsGreatest {d | ∃ W : Fin t → ℝ, W ≠ 0 ∧ Covers (lattice V) W ∧ d = gap W}
      (1 / Real.sqrt (sInf {r | ∃ x : Fin t → ℤ, x ≠ 0 ∧ r = form U x}))

end TAOCP.S3_3_4.Ex2
