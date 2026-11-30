/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-13 [M23]

(a) For a positive real `x` and a positive integer `n`, the `n`th root of `1 + x`, less 1, is at most `x/n`. (b) Use (a) to support the remark of the section after Eq. (7). The statement is part (a). Part (b) is an explanation, and the handbook gives it.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex13

def statement : Prop :=
  ∀ x : ℝ, 0 < x → ∀ n : ℕ, 0 < n → (1 + x) ^ ((1 : ℝ) / n) - 1 ≤ x / n

end TAOCP.S1_2_2.Ex13
