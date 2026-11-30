/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-1 [01]

Find the harmonic numbers `H₀`, `H₁` and `H₂`. The harmonic number is the one of Mathlib, `harmonic n = 1 + 1/2 + ... + 1/n`, with `harmonic 0 = 0`.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex1

def answer : ℚ × ℚ × ℚ := (0, 1, 3 / 2)

def statement : Prop :=
  (harmonic 0, harmonic 1, harmonic 2) = answer

end TAOCP.S1_2_7.Ex1
