/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-8 [00]

Find `100 mod 3`, `100 mod 7`, `-100 mod 7` and `-100 mod 0`. The `mod` is `kmod` of Eq. (1) of the section, on the rationals.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex8

def answer : ℚ × ℚ × ℚ × ℚ := (1, 2, 5, -100)

def statement : Prop :=
  kmod (100 : ℚ) 3 = answer.1 ∧ kmod (100 : ℚ) 7 = answer.2.1 ∧ kmod (-100 : ℚ) 7 = answer.2.2.1 ∧
    kmod (-100 : ℚ) 0 = answer.2.2.2

end TAOCP.S1_2_4.Ex8
