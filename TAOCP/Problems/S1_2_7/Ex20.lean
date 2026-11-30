/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-20 [HM22]

Let `f(x) = ∑ a_k x^k`. Show that `∑ a_k x₀^k H_k` equals `∫₀¹ (f(x₀) - f(x₀ y)) / (1 - y) dy`. The statement assumes that `∑ |a_k x₀^k| H_k` converges. This is stronger than the exercise, which assumes only that `f(x₀)` converges. With the stronger assumption the sum on the left is an absolutely convergent series and the integral is a Lebesgue integral, so the statement is weaker than the exercise.

Kind: K1.
-/

namespace TAOCP.S1_2_7.Ex20

def statement : Prop :=
  ∀ (a : ℕ → ℝ) (x₀ : ℝ), Summable (fun k : ℕ => |a k * x₀ ^ k| * ((harmonic k : ℚ) : ℝ)) →
    HasSum (fun k : ℕ => a k * x₀ ^ k * ((harmonic k : ℚ) : ℝ))
      (∫ y in (0 : ℝ)..1,
        ((∑' k : ℕ, a k * x₀ ^ k) - ∑' k : ℕ, a k * (x₀ * y) ^ k) / (1 - y))

end TAOCP.S1_2_7.Ex20
