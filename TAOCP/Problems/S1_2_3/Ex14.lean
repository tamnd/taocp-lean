/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-14 [11]

Use exercise 13 to find the double sum of `j k` for `j` from `m` to `n` and `k` from `r` to `s`, where `m ≤ n` and `r ≤ s`. The bounds are integers.

Kind: K3.
-/

namespace TAOCP.S1_2_3.Ex14

def answer (m n r s : ℤ) : ℚ := (n * (n + 1) - m * (m - 1)) * (s * (s + 1) - r * (r - 1)) / 4

def statement : Prop :=
  ∀ m n r s : ℤ, m ≤ n → r ≤ s →
    ∑ j ∈ Finset.Icc m n, ∑ k ∈ Finset.Icc r s, ((j : ℚ) * k) = answer m n r s

end TAOCP.S1_2_3.Ex14
