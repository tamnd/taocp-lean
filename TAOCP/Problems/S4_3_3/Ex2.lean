/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.3-2 [M22]

In step T1 of Algorithm T the pair `(Q, R)` is updated by `Q ← Q + R` and then `R ← ⌊√Q⌋`, starting from `R = ⌊√Q⌋`. The new `R` is either the old `R` or the old `R` plus one, so no square root has to be computed. The statement says this for every natural `Q`, with `R = ⌊√Q⌋` before the step.

Kind: K1.
-/

namespace TAOCP.S4_3_3.Ex2

def statement : Prop :=
  ∀ Q : ℕ, Nat.sqrt (Q + Nat.sqrt Q) = Nat.sqrt Q ∨ Nat.sqrt (Q + Nat.sqrt Q) = Nat.sqrt Q + 1

end TAOCP.S4_3_3.Ex2
