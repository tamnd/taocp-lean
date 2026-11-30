/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-17 [05]

Find `lg 32`, the logarithm of `π` to the base `π`, `ln e`, and the logarithm of 1 to a base `b`. Also, is the logarithm of `-1` to a base `b` defined? The answer is the four values and a Boolean. The Boolean says if some power `b^y` of a positive base is `-1`. Mathlib gives a value to `Real.logb b (-1)`, so the statement asks about the power and not about `Real.logb`.

Kinds: K3, K2.
-/

namespace TAOCP.S1_2_2.Ex17

noncomputable def answer : ℝ × ℝ × ℝ × ℝ := (5, 1, 1, 0)

def defined : Bool := false

def statement : Prop :=
  lg 32 = answer.1 ∧ Real.logb Real.pi Real.pi = answer.2.1 ∧ Real.log (Real.exp 1) = answer.2.2.1 ∧
    (∀ b : ℝ, 0 < b → b ≠ 1 → Real.logb b 1 = answer.2.2.2) ∧
    ((∃ b : ℝ, 0 < b ∧ b ≠ 1 ∧ ∃ y : ℝ, b ^ y = -1) ↔ defined = true)

end TAOCP.S1_2_2.Ex17
