/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-9 [01]

What is the value of `C(n, n)` for every integer `n`, with the book's binomial coefficient, which is zero when the lower index is negative?

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex9

def answer (n : ℤ) : ℚ := if 0 ≤ n then 1 else 0

def statement : Prop :=
  ∀ n : ℤ, TAOCP.binom (n : ℚ) n = answer n

end TAOCP.S1_2_6.Ex9
