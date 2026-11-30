/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-15 [M23]

Express `∑_{k=1}^n H_k²` in terms of `n` and `H_n`. The answer takes `n` and the value `h = H_n`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex15

def answer (n : ℕ) (h : ℚ) : ℚ := (n + 1) * h ^ 2 - (2 * n + 1) * h + 2 * n

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, harmonic k ^ 2 = answer n (harmonic n)

end TAOCP.S1_2_7.Ex15
