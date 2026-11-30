/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-16 [18]

Express `1 + 1/3 + ... + 1/(2n - 1)` with harmonic numbers.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex16

def answer (n : ℕ) : ℚ := harmonic (2 * n) - harmonic n / 2

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1) = answer n

end TAOCP.S1_2_7.Ex16
