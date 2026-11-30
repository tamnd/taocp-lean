/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-12 [00]

Which integers are relatively prime to 1? Two integers are relatively prime when their greatest common divisor is 1.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex12

def answer : Set ℤ := Set.univ

def statement : Prop :=
  {n : ℤ | Int.gcd n 1 = 1} = answer

end TAOCP.S1_2_4.Ex12
