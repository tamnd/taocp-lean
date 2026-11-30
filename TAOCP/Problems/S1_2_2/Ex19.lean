/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-19 [20]

An integer `n` has 14 decimal digits. Does it fit in a word of 47 bits and a sign? The statement uses the bound `|n| < 10^14`, which holds for every integer with at most 14 digits, and the condition `|n| < 2^47` for the word.

Kind: K2.
-/

namespace TAOCP.S1_2_2.Ex19

def answer : Bool := true

def statement : Prop :=
  (∀ n : ℤ, |n| < 10 ^ 14 → |n| < 2 ^ 47) ↔ answer = true

end TAOCP.S1_2_2.Ex19
