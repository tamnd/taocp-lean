/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_2

/-!
# Exercise 3.4.2-2 [20]

Prove that Algorithm S never tries to read more than `N` records of its input file. The algorithm is `stateS`: the state `(t, m)` after `i` steps holds the number `t` of records read and the number `m` selected, the step `i` uses the number `u t` in `[0, 1)`, and the sample wanted has `n ≤ N` records. The statement says that `t ≤ N` at every step.

Kind: K1.
-/

namespace TAOCP.S3_4_2.Ex2

def statement : Prop :=
  ∀ (N n : ℕ) (u : ℕ → ℚ), n ≤ N → (∀ i, 0 ≤ u i ∧ u i < 1) →
    ∀ i, (TAOCP.S3_4_2.stateS N n u i).1 ≤ N

end TAOCP.S3_4_2.Ex2
