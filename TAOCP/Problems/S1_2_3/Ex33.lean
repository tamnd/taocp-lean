/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-33 [M30]

The exercise shows four identities in three variables and asks for the general law. For distinct numbers `x₁, ..., x_n`, the sum over `j` of `x_j^r` divided by the product of `x_j - x_k` over `k ≠ j` is 0 for `0 ≤ r < n - 1`, is 1 for `r = n - 1`, and is `x₁ + ... + x_n` for `r = n`. The statement is this law for `n ≥ 1` in a field.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex33

def statement : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (x : Fin n → K), 1 ≤ n → Function.Injective x →
    let s := fun r : ℕ => ∑ j, x j ^ r / ∏ k ∈ Finset.univ.erase j, (x j - x k)
    (∀ r, r < n - 1 → s r = 0) ∧ s (n - 1) = 1 ∧ s n = ∑ j, x j

end TAOCP.S1_2_3.Ex33
