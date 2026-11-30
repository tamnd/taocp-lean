/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-12 [10]

Find the sum of the powers `(1/7)^j` for `j = 0, 1, ..., n`.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex12

def answer (n : ℕ) : ℚ := 7 / 6 * (1 - 1 / 7 ^ (n + 1))

def statement : Prop :=
  ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (1 / 7 : ℚ) ^ j = answer n

end TAOCP.S1_2_3.Ex12
