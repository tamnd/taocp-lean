/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-22 [M28]

Evaluate `∑_{k=0}^n H_k H_(n-k)`. The sum runs over the pairs `(k, n - k)` of the antidiagonal of `n`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex22

def answer (n : ℕ) : ℚ := (n + 1) * (harmonic n ^ 2 - harmonicPow 2 n) - 2 * n * (harmonic n - 1)

def statement : Prop :=
  ∀ n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, harmonic p.1 * harmonic p.2 = answer n

end TAOCP.S1_2_7.Ex22
