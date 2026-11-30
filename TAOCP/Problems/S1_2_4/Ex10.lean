/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-10 [10]

Find `1.1 mod 1`, `0.11 mod 0.1` and `0.11 mod (-0.1)`. The numbers are exact decimals, so the statement uses `kmod` on the rationals.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex10

def answer : ℚ × ℚ × ℚ := (1 / 10, 1 / 100, -9 / 100)

def statement : Prop :=
  kmod (11 / 10 : ℚ) 1 = answer.1 ∧ kmod (11 / 100 : ℚ) (1 / 10) = answer.2.1 ∧
    kmod (11 / 100 : ℚ) (-1 / 10) = answer.2.2

end TAOCP.S1_2_4.Ex10
