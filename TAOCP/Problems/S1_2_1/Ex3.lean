/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-3 [18]

The exercise gives a wrong formula, with a proof by induction, for the sum `1/(1·2) + 1/(2·3) + ... + 1/((n-1)·n)`, and asks for the mistake. The formal core is the correct value of the sum for every `n ≥ 1`. For `n = 1` the sum is empty. The place of the mistake is explained in the handbook.

Kind: K3.
-/

namespace TAOCP.S1_2_1.Ex3

def answer (n : ℕ) : ℚ := 1 - 1 / n

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (k * (k + 1)) = answer n

end TAOCP.S1_2_1.Ex3
