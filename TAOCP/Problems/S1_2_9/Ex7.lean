/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-7 [M15]

Verify the steps that lead to Eq. (38) of the section, the formula for `h_m` in terms of the power sums `S_j`. The formal core is Eq. (38) itself: `h_m` is the sum, over the partitions of `m` with `k_j` parts equal to `j`, of the product of `S_j^(k_j) / (j^(k_j) k_j!)`. This is about formal power series and finite sums, with `h_m` and `S_j` as in the section file.

Kind: K1.
-/

namespace TAOCP.S1_2_9.Ex7

def statement : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x : ι → ℚ) (m : ℕ),
    hh s x m = ∑ p : Nat.Partition m,
      ∏ j ∈ p.parts.toFinset,
        powSum s x j ^ p.parts.count j / ((j : ℚ) ^ p.parts.count j * (p.parts.count j).factorial)

end TAOCP.S1_2_9.Ex7
