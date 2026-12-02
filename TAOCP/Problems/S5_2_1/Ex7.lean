/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.2.1-7 [M20]

For a random permutation `a₁ ... aₙ` of `{1, ..., n}`, the mean value of `|a₁ - 1| + ... + |aₙ - n|` is `(n ^ 2 - 1) / 3`. Here the permutation is an element `σ` of `Equiv.Perm (Fin n)` and the entries are numbered from `0`, which changes no difference `σ i - i`.

Kind: K3.
-/

namespace TAOCP.S5_2_1.Ex7

def statement : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, |((σ i : ℕ) : ℚ) - (i : ℕ)|) / n.factorial =
      ((n : ℚ) ^ 2 - 1) / 3

end TAOCP.S5_2_1.Ex7
