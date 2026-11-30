/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-19 [M30]

List all nonnegative integers `n` for which `H_n` is an integer.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex19

def answer : Set ℕ := {0, 1}

def statement : Prop :=
  {n : ℕ | ∃ z : ℤ, harmonic n = z} = answer

end TAOCP.S1_2_7.Ex19
