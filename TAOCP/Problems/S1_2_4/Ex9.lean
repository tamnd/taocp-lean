/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-9 [05]

Find `5 mod (-3)`, `18 mod (-3)` and `-2 mod (-3)`. The `mod` is `kmod` on the rationals.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex9

def answer : ℚ × ℚ × ℚ := (-1, 0, -2)

def statement : Prop :=
  kmod (5 : ℚ) (-3) = answer.1 ∧ kmod (18 : ℚ) (-3) = answer.2.1 ∧ kmod (-2 : ℚ) (-3) = answer.2.2

end TAOCP.S1_2_4.Ex9
