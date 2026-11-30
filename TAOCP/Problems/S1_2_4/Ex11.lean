/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-11 [00]

What does `x ≡ y (modulo 0)` mean? By the section, `x ≡ y (modulo z)` means `x mod z = y mod z`. The answer is a relation on the reals.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex11

def answer (x y : ℝ) : Prop := x = y

def statement : Prop :=
  ∀ x y : ℝ, kmod x 0 = kmod y 0 ↔ answer x y

end TAOCP.S1_2_4.Ex11
