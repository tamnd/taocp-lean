/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-28 [25]

The total displacement of a permutation `a_1 ... a_n` is the sum of `|a_j - j|`. Find upper and lower bounds for it in terms of the number of inversions. The answer is that the total displacement lies between the number of inversions and twice that number, and the statement says so. The places and the values are numbered from `0`, which does not change the displacement.

Kind: K3.
-/

namespace TAOCP.S5_1_1.Ex28

open TAOCP.S5_1_1 Finset

def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    (inv σ : ℤ) ≤ ∑ j, |(σ j : ℤ) - j| ∧ ∑ j, |(σ j : ℤ) - j| ≤ 2 * inv σ

end TAOCP.S5_1_1.Ex28
