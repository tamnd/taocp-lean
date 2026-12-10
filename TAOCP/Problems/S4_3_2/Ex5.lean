/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_2

/-!
# Exercise 4.3.2-5 [M23]

(a) Does the greedy choice (13), run until no modulus can be added, give the largest product
`m₁ m₂ ⋯ m_r` of odd positive numbers below `100` that are pairwise coprime? The answer is no: some
list of such numbers has a larger product than the greedy list.

(b) What is the largest product `m₁ m₂ ⋯ m_r` of pairwise coprime moduli when every residue must
fit in eight bits? A residue `0 ≤ u_j < m_j` fits in eight bits exactly when `m_j ≤ 256`. The
statement says that the largest product is the least common multiple of `1, 2, ..., 256`, written
out, a number of `110` digits.

Kind: K3.
-/

namespace TAOCP.S4_3_2.Ex5

def statement : Prop :=
  (∃ l : List ℕ, (∀ x ∈ l, x % 2 = 1 ∧ x < 100) ∧ l.Pairwise Nat.Coprime ∧
    (TAOCP.S4_3_2.greedy 100).prod < l.prod) ∧
  IsGreatest {p : ℕ | ∃ l : List ℕ, (∀ x ∈ l, 0 < x ∧ x ≤ 256) ∧ l.Pairwise Nat.Coprime ∧
      l.prod = p}
    16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

end TAOCP.S4_3_2.Ex5
