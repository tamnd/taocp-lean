/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-2 [00]

What is `0 ^ 0`? The book's convention is stated for the real numbers.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex2

def answer : ℝ := 1

def statement : Prop :=
  (0 : ℝ) ^ (0 : ℕ) = answer

end TAOCP.S1_2_6.Ex2
