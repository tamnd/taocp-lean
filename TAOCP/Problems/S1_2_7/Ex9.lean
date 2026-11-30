/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-9 [M18]

Theorem A needs `x > 0`. What is `∑_{k=1}^n C(n, k) x^k H_k` when `x = -1`? The statement takes `n ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex9

def answer (n : ℕ) : ℚ := -1 / n

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (-1) ^ k * (n.choose k : ℚ) * harmonic k = answer n

end TAOCP.S1_2_7.Ex9
