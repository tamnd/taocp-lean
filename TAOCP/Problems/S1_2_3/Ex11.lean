/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-11 [03]

What is the right side of Eq. (14), the sum of a geometric progression, when `x = 1`? The answer is the value of the sum for `x = 1`.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex11

def answer (a : ℚ) (n : ℕ) : ℚ := (n + 1) * a

def statement : Prop :=
  ∀ (a : ℚ) (n : ℕ), ∑ j ∈ Finset.range (n + 1), a * 1 ^ j = answer a n

end TAOCP.S1_2_3.Ex11
