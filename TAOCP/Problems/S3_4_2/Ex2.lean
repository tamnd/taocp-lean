/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-2 [20]

Algorithm S must not run past the end of its input. In `stateS`, the state `(t, m)` after `i` steps holds the count `t` of records passed over and the count `m` of records chosen. Step `i` uses the number `u t` in `[0, 1)`, and the sample size satisfies `n ≤ N`. The statement says that `t ≤ N` after every step.

Kind: K1.
-/

namespace TAOCP.S3_4_2.Ex2

def statement : Prop :=
  ∀ (N n : ℕ) (u : ℕ → ℚ), n ≤ N → (∀ i, 0 ≤ u i ∧ u i < 1) →
    ∀ i, (TAOCP.S3_4_2.stateS N n u i).1 ≤ N

end TAOCP.S3_4_2.Ex2
