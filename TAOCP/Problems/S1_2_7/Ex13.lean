/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-13 [M22]

Prove that `∑_{k=1}^n x^k / k = H_n + ∑_{k=1}^n C(n, k) (x - 1)^k / k` for every real `x` and every `n ≥ 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex13

def statement : Prop :=
  ∀ (x : ℝ) (n : ℕ), ∑ k ∈ Finset.Icc 1 n, x ^ k / k =
    ((harmonic n : ℚ) : ℝ) + ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (x - 1) ^ k / k

end TAOCP.S1_2_7.Ex13
