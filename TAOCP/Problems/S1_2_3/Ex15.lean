/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-15 [M22]

Find the sum of `j 2^j` for `j` from 1 to `n`. The exercise asks to compute small cases and to see the pattern. The answer is the closed form.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex15

def answer (n : ℕ) : ℤ := ((n : ℤ) - 1) * 2 ^ (n + 1) + 2

def statement : Prop :=
  ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℤ) * 2 ^ j = answer n

end TAOCP.S1_2_3.Ex15
