/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-21 [M24]

Evaluate `∑_{k=1}^n H_k / (n + 1 - k)`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex21

def answer (n : ℕ) : ℚ := harmonic (n + 1) ^ 2 - harmonicPow 2 (n + 1)

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, harmonic k / ((n : ℚ) + 1 - k) = answer n

end TAOCP.S1_2_7.Ex21
