/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.1-2 [M15]

Show that dividing two integers, not both zero, by their greatest common divisor leaves two integers with greatest common divisor `1`.

Kind: K1.
-/

namespace TAOCP.S4_5_1.Ex2

def statement : Prop :=
  ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → Int.gcd (u / Int.gcd u v) (v / Int.gcd u v) = 1

end TAOCP.S4_5_1.Ex2
