/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-1 [00]

Find `⌊1.1⌋`, `⌈-1.1⌉`, `⌊-1.1⌋`, `⌊0.99999⌋` and `⌊lg 35⌋`.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex1

def answer : ℤ × ℤ × ℤ × ℤ × ℤ := (1, -1, -2, 0, 5)

def statement : Prop :=
  ⌊(1.1 : ℝ)⌋ = answer.1 ∧ ⌈(-1.1 : ℝ)⌉ = answer.2.1 ∧ ⌊(-1.1 : ℝ)⌋ = answer.2.2.1 ∧
    ⌊(0.99999 : ℝ)⌋ = answer.2.2.2.1 ∧ ⌊lg 35⌋ = answer.2.2.2.2

end TAOCP.S1_2_4.Ex1
