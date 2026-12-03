/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-13 [M21]

In decimal some real numbers have two infinite expansions, such as `2.35999... = 2.36000...`.
Is the same true in radix `-10`?

The answer is yes: `(1.909090...)₋₁₀ = (0.090909...)₋₁₀ = 1 / 11`. The statement says that
`answer` is `true` exactly when some real number is the value of two different digit sequences `d₀.d₁d₂...` in radix `-10`, where
`d k` is the digit in position `-k` and has weight `(-10) ^ (-k)`. Leading digits further left can
be taken to be zero, so two different sequences of this shape are two different expansions.

Kind: K2.
-/

namespace TAOCP.S4_1.Ex13

def answer : Bool := true

def statement : Prop :=
  (∃ x : ℝ, ∃ d d' : ℕ → ℕ, (∀ k, d k < 10) ∧ (∀ k, d' k < 10) ∧ d ≠ d' ∧
    HasSum (fun k => (d k : ℝ) * (-10 : ℝ)⁻¹ ^ k) x ∧
    HasSum (fun k => (d' k : ℝ) * (-10 : ℝ)⁻¹ ^ k) x) ↔ answer = true

end TAOCP.S4_1.Ex13
