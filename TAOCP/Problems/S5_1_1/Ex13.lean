/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-13 [M23]

Half of the permutations of `n ≥ 2` things have an even number of inversions and half have an odd number, as the expansion of a determinant shows. Show more generally that, for any integer `t` and any `m` with `1 ≤ m ≤ n`, exactly `n! / m` permutations have a number of inversions congruent to `t` modulo `m`. The statement says `m` times the number of such permutations is `n!`, which also says that `m` divides `n!`.

Kind: K1.
-/

namespace TAOCP.S5_1_1.Ex13

open TAOCP.S5_1_1 Finset

def statement : Prop :=
  ∀ (n m : ℕ) (t : ℤ), 1 ≤ m → m ≤ n →
    m * #(univ.filter fun σ : Equiv.Perm (Fin n) => (inv σ : ℤ) ≡ t [ZMOD m]) = n.factorial

end TAOCP.S5_1_1.Ex13
