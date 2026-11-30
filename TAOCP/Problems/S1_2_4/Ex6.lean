/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-6 [20]

Which of these equations hold for all positive real `x`: (a) `⌊√⌊x⌋⌋ = ⌊√x⌋`, (b) `⌈√⌊x⌋⌉ = ⌈√x⌉`, (c) `⌈√⌊x⌋⌉ = ⌊√x⌋`? The answer has one Boolean for each equation.

Kind: K2.
-/

namespace TAOCP.S1_2_4.Ex6

def answer : Bool × Bool × Bool := (true, false, false)

def statement : Prop :=
  ((∀ x : ℝ, 0 < x → ⌊Real.sqrt ⌊x⌋⌋ = ⌊Real.sqrt x⌋) ↔ answer.1 = true) ∧
    ((∀ x : ℝ, 0 < x → ⌈Real.sqrt ⌊x⌋⌉ = ⌈Real.sqrt x⌉) ↔ answer.2.1 = true) ∧
    ((∀ x : ℝ, 0 < x → ⌈Real.sqrt ⌊x⌋⌉ = ⌊Real.sqrt x⌋) ↔ answer.2.2 = true)

end TAOCP.S1_2_4.Ex6
