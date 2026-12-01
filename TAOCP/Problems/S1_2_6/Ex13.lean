/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-13 [M13]

Prove the summation formula, Eq. (10): `∑ C(r + k, k) = C(r + n + 1, n)`, the sum over `0 ≤ k ≤ n`, for real `r` and natural `n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex13

def statement : Prop :=
  ∀ (r : ℝ) (n : ℕ),
    ∑ k ∈ Finset.range (n + 1), TAOCP.binom (r + k) (k : ℤ) = TAOCP.binom (r + n + 1) (n : ℤ)

end TAOCP.S1_2_6.Ex13
