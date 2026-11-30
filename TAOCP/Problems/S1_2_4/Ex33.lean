/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-33 [M18]

For integers `m` and `n`, find (a) `⌊(n + m)/2⌋ + ⌊(n - m + 1)/2⌋` and (b) `⌈(n + m)/2⌉ + ⌈(n - m + 1)/2⌉`. The answer is the pair of values.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex33

def answer (_m n : ℤ) : ℤ × ℤ := (n, n + 1)

def statement : Prop :=
  ∀ m n : ℤ, ⌊((n + m : ℤ) : ℚ) / 2⌋ + ⌊((n - m + 1 : ℤ) : ℚ) / 2⌋ = (answer m n).1 ∧
    ⌈((n + m : ℤ) : ℚ) / 2⌉ + ⌈((n - m + 1 : ℤ) : ℚ) / 2⌉ = (answer m n).2

end TAOCP.S1_2_4.Ex33
