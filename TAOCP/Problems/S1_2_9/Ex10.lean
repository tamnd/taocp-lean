/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-10 [M25]

The elementary symmetric function `e_m` is the sum of `x_(j_1) ... x_(j_m)` over `1 ≤ j_1 < ... < j_m ≤ n`. Find its generating function and express `e_m` in terms of the power sums `S_j` of Eq. (34). Write out `e_1, e_2, e_3, e_4`. The generating function is `(1 + x_1 z) ... (1 + x_n z)`, which is `exp(S_1 z - S_2 z^2 / 2 + S_3 z^3 / 3 - ...)`. So `e_m` is a sum over the partitions of `m` like Eq. (38): the partition with `k_j` parts equal to `j` gives the product of `((-1)^(j+1) S_j)^(k_j) / (j^(k_j) k_j!)`. The statement says that the coefficients of the generating function are the `e_m`, that `e_m` is this sum, and that `e_1, ..., e_4` have the stated formulas in the power sums. The sum for `e_m` runs over the subsets of size `m` of the index set.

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

/-- The term of the formula for `e_m` that belongs to the partition `p` of `m`. -/
def answerTerm {ι : Type} (s : Finset ι) (x : ι → ℚ) {m : ℕ} (p : Nat.Partition m) : ℚ :=
  ∏ j ∈ p.parts.toFinset, ((-1 : ℚ) ^ (j + 1) * powSum s x j) ^ p.parts.count j /
    ((j : ℚ) ^ p.parts.count j * (p.parts.count j).factorial)

/-- The formulas for `e_1, e_2, e_3, e_4` in the power sums. -/
def answerE (S₁ S₂ S₃ S₄ : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (S₁, (S₁ ^ 2 - S₂) / 2, (S₁ ^ 3 - 3 * S₁ * S₂ + 2 * S₃) / 6,
    (S₁ ^ 4 - 6 * S₁ ^ 2 * S₂ + 3 * S₂ ^ 2 + 8 * S₁ * S₃ - 6 * S₄) / 24)

def statement : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x : ι → ℚ),
    (∀ m : ℕ, coeff m (answer s x) = e s x m) ∧
    (∀ m : ℕ, e s x m = ∑ p : Nat.Partition m, answerTerm s x p) ∧
    (e s x 1, e s x 2, e s x 3, e s x 4) =
      answerE (powSum s x 1) (powSum s x 2) (powSum s x 3) (powSum s x 4)

end TAOCP.S1_2_9.Ex10
