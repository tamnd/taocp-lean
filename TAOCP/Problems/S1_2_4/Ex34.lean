/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-34 [M21]

For which real `b > 1` is `⌊log_b x⌋ = ⌊log_b ⌊x⌋⌋` for all real `x ≥ 1`? The answer is the set of these `b`.

Kind: K3.
-/

namespace TAOCP.S1_2_4.Ex34

def answer : Set ℝ := {b | ∃ k : ℕ, b = k}

def statement : Prop :=
  ∀ b : ℝ, 1 < b → ((∀ x : ℝ, 1 ≤ x → ⌊Real.logb b x⌋ = ⌊Real.logb b ⌊x⌋⌋) ↔ b ∈ answer)

end TAOCP.S1_2_4.Ex34
