/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-3 [29]

Write `-49 + i` in the quater-imaginary system, radix `2i` with digits `0, 1, 2, 3`.

The answer is `(1010113.2)₂ᵢ`. With the digit after the radix point included, the digit list,
least significant digit first, is `[2, 3, 1, 1, 0, 1, 0, 1]`, and its value in radix `2i` is `2i`
times the number. Gaussian integers are `GaussianInt`, where `⟨a, b⟩` is `a + b i`.

Kind: K1.
-/

namespace TAOCP.S4_1.Ex3

/-- The digits of `(1010113.2)₂ᵢ`, least significant digit first. -/
def answer : List ℕ := [2, 3, 1, 1, 0, 1, 0, 1]

def statement : Prop :=
  (∀ d ∈ answer, d < 4) ∧
    Nat.ofDigits (⟨0, 2⟩ : GaussianInt) answer = ⟨0, 2⟩ * ⟨-49, 1⟩

end TAOCP.S4_1.Ex3
