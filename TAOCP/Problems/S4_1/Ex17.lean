/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-17 [M30]

Can every Gaussian integer `a + b i` be written in radix `i + 1` with the digits `0` and `1` only?

The answer is no: `-1` cannot. Digit lists are least significant digit first, and Gaussian
integers are `GaussianInt`, where `⟨a, b⟩` is `a + b i`. The statement says that `answer` is
`true` exactly when every Gaussian integer has such a representation.

Kind: K2.
-/

namespace TAOCP.S4_1.Ex17

def answer : Bool := false

def statement : Prop :=
  (∀ z : GaussianInt, ∃ L : List ℕ, (∀ d ∈ L, d ≤ 1) ∧
    Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L = z) ↔ answer = true

end TAOCP.S4_1.Ex17
