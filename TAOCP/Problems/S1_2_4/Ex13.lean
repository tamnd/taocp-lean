/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-13 [M00]

The greatest common divisor of 0 and `n` is `|n|`. Which integers are relatively prime to 0?

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex13

def answer : Set ℤ := {1, -1}

def statement : Prop :=
  {n : ℤ | Int.gcd n 0 = 1} = answer

end TAOCP.S1_2_4.Ex13
