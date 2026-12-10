/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-5 [M20]

Is `u ⊘ v = u ⊗ (1 ⊘ v)` true for all floating point numbers `u` and `v ≠ 0` (with no exponent
overflow or underflow)? The answer is no; the statement says that the law already fails in
eight-digit decimal arithmetic.

Kind: K2.
-/

namespace TAOCP.S4_2_2.Ex5

open TAOCP.S4_2_1

def statement : Prop :=
  ¬ ∀ u v : ℚ, IsFP 10 8 u → IsFP 10 8 v → v ≠ 0 →
    fdiv 10 8 u v = fmul 10 8 u (fdiv 10 8 1 v)

end TAOCP.S4_2_2.Ex5
