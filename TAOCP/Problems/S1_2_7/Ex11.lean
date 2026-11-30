/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-11 [M21]

Evaluate `∑ H_k / (k (k - 1))` over `1 < k ≤ n`, with summation by parts. The statement takes `n ≥ 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex11

def answer (n : ℕ) : ℚ := 2 - (harmonic n + 1) / n

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ioc 1 n, harmonic k / ((k : ℚ) * ((k : ℚ) - 1)) = answer n

end TAOCP.S1_2_7.Ex11
