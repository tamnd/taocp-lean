/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-3 [M21]

Generalize the argument of exercise 2 to show that for real `r > 1` the sum `H_n^(r) = 1 + 1/2^r + ... + 1/n^r` stays bounded for all `n`, and find an upper bound. The statement gives the bound `1 / (1 - 2^(1-r))`. This is one valid choice of the bound, which the block argument gives.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex3

/-- The sum `H_n^(r)` for a real exponent `r`. -/
noncomputable def hpow (r : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ r

noncomputable def answer (r : ℝ) : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - r))

def statement : Prop :=
  ∀ r : ℝ, 1 < r → ∀ n : ℕ, hpow r n ≤ answer r

end TAOCP.S1_2_7.Ex3
