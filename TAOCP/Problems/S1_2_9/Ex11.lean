/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_9

/-!
# Exercise 1.2.9-11 [M25]

Eq. (39) also gives the power sums `S_m` in terms of the `h_j`: `S_1 = h_1`, `S_2 = 2 h_2 - h_1^2`, `S_3 = 3 h_3 - 3 h_1 h_2 + h_1^3`, and so on. Find the coefficient of `h_1^(k_1) ... h_m^(k_m)` when `k_1 + 2 k_2 + ... + m k_m = m`. The monomials correspond to the partitions of `m`, with `k_j` parts equal to `j`. The coefficient is `(-1)^(k - 1) m (k - 1)! / (k_1! ... k_m!)` where `k = k_1 + ... + k_m`. The statement says that `S_m` is the sum of these terms, for `m ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex11

/-- The coefficient for the partition `p`. The number of parts is at least one for `m ≥ 1`, so the subtraction `k - 1` does not truncate. -/
def answer (m : ℕ) (p : Nat.Partition m) : ℚ :=
  (-1 : ℚ) ^ (Multiset.card p.parts - 1) * m * ((Multiset.card p.parts - 1).factorial : ℚ) /
    ∏ j ∈ p.parts.toFinset, ((p.parts.count j).factorial : ℚ)

def statement : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x : ι → ℚ) (m : ℕ), 1 ≤ m →
    powSum s x m = ∑ p : Nat.Partition m, answer m p * (p.parts.map (hh s x)).prod

end TAOCP.S1_2_9.Ex11
