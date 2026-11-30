/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-2 [01]

What does the sum over `1 ≤ j ≤ n` mean for `n = 3.14`? The index `j` is an integer. The answer is the set of the indices of the terms.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex2

def answer : Finset ℤ := {1, 2, 3}

def statement : Prop :=
  ∀ j : ℤ, (1 ≤ j ∧ (j : ℝ) ≤ 3.14) ↔ j ∈ answer

end TAOCP.S1_2_3.Ex2
