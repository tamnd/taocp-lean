/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-10 [M25]

The elementary symmetric function `e_m` is the sum of `x_(j_1) ... x_(j_m)` over `1 ≤ j_1 < ... < j_m ≤ n`. Find its generating function and express `e_m` in terms of the power sums `S_j` of Eq. (34). Write out `e_1, e_2, e_3, e_4`. The generating function is `(1 + x_1 z) ... (1 + x_n z)`. The statement says that its coefficients are the `e_m`, that the `e_m` obey the recurrence `(m + 1) e_(m+1) = ∑_(i + j = m) (-1)^j e_i S_(j+1)`, and that `e_1, ..., e_4` have the stated formulas in the power sums. The sum for `e_m` runs over the subsets of size `m` of the index set.

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex10

/-- The elementary symmetric function `e_m`, as a sum over the subsets of size `m`. -/
def e {ι : Type} (s : Finset ι) (x : ι → ℚ) (m : ℕ) : ℚ :=
  ∑ t ∈ s.powersetCard m, ∏ i ∈ t, x i

/-- The generating function. -/
noncomputable def answer {ι : Type} (s : Finset ι) (x : ι → ℚ) : ℚ⟦X⟧ :=
  ∏ i ∈ s, (1 + C (x i) * X)

/-- The formulas for `e_1, e_2, e_3, e_4` in the power sums. -/
def answerE (S₁ S₂ S₃ S₄ : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (S₁, (S₁ ^ 2 - S₂) / 2, (S₁ ^ 3 - 3 * S₁ * S₂ + 2 * S₃) / 6,
    (S₁ ^ 4 - 6 * S₁ ^ 2 * S₂ + 3 * S₂ ^ 2 + 8 * S₁ * S₃ - 6 * S₄) / 24)

def statement : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x : ι → ℚ),
    (∀ m : ℕ, coeff m (answer s x) = e s x m) ∧
    (∀ m : ℕ, ((m : ℚ) + 1) * e s x (m + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (-1 : ℚ) ^ p.2 * e s x p.1 * powSum s x (p.2 + 1)) ∧
    (e s x 1, e s x 2, e s x 3, e s x 4) =
      answerE (powSum s x 1) (powSum s x 2) (powSum s x 3) (powSum s x 4)

end TAOCP.S1_2_9.Ex10
