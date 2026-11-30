/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-10 [18]

Show that the common logarithm of 2 is irrational.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex10

def statement : Prop :=
  Irrational (Real.logb 10 2)

end TAOCP.S1_2_2.Ex10
