/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-1 [00]

Is there a smallest positive rational number?

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex1

def answer : Bool := false

def statement : Prop :=
  (∃ q : ℚ, 0 < q ∧ ∀ r : ℚ, 0 < r → q ≤ r) ↔ answer = true

end TAOCP.S1_2_2.Ex1
