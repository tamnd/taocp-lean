/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-14 [14]

Square the quater-imaginary number `(11321)₂ᵢ`, working in radix `2i`.

The number is `5 - 4i` and the answer is `(10311201)₂ᵢ`, which is `9 - 40i`. Digit lists are
least significant digit first, and Gaussian integers are `GaussianInt`, where `⟨a, b⟩` is
`a + b i`. The statement says that the answer has digits below `4` and is the square.

Kind: K1.
-/

namespace TAOCP.S4_1.Ex14

/-- The digits of `(10311201)₂ᵢ`, least significant digit first. -/
def answer : List ℕ := [1, 0, 2, 1, 1, 3, 0, 1]

def statement : Prop :=
  (∀ d ∈ answer, d < 4) ∧
    Nat.ofDigits (⟨0, 2⟩ : GaussianInt) answer =
      Nat.ofDigits (⟨0, 2⟩ : GaussianInt) [1, 2, 3, 1, 1] ^ 2

end TAOCP.S4_1.Ex14
