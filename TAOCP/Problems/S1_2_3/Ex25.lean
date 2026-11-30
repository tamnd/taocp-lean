/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-25 [15]

The exercise gives a derivation that the product of the sum of `a_i` and the sum of `1/a_j`, for `i` and `j` from 1 to `n`, is `n`, and asks if something is wrong. The formal core is the claim that the result holds for all nonzero `a`. The place of the error is in the handbook.

Kind: K2.
-/

namespace TAOCP.S1_2_3.Ex25

def answer : Bool := false

def statement : Prop :=
  (∀ (n : ℕ) (a : ℕ → ℚ), (∀ j, a j ≠ 0) →
    (∑ i ∈ Finset.Icc 1 n, a i) * (∑ j ∈ Finset.Icc 1 n, 1 / a j) = n) ↔ answer = true

end TAOCP.S1_2_3.Ex25
