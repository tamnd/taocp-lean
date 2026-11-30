/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-14 [12]

If `x mod 3 = 2` and `x mod 5 = 3`, what is `x mod 15`? For a positive modulus the `mod` of the section is the `%` of `ℤ` (see `kmod_intCast` in `TAOCP/Notation`).

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex14

def answer : ℤ := 8

def statement : Prop :=
  ∀ x : ℤ, x % 3 = 2 → x % 5 = 3 → x % 15 = answer

end TAOCP.S1_2_4.Ex14
