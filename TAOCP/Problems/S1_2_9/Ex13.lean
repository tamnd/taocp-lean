/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-13 [HM22]

The Laplace transform of `f` is `∫_0^∞ e^(-st) f(t) dt`. Let `a_0, a_1, ...` have a convergent generating function and let `f(x)` be the step function `∑_k a_k [k ≤ x]`. Express the transform of `f` with the generating function `G`. This needs convergence. The statement is for real `s > 0` such that the series `∑ |a_k| e^(-s k)` converges. Then `f(t) e^(-s t)` is integrable on `(0, ∞)` and the transform is `G(e^(-s)) / s`, with `G(z) = ∑ a_k z^k`.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex13

/-- The step function `f(x) = ∑ a_k [k ≤ x]`. -/
noncomputable def step (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k : ℕ, if (k : ℝ) ≤ x then a k else 0

/-- The value of the generating function `G(z) = ∑ a_k z^k` at the real number `z`. -/
noncomputable def answer (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, a k * z ^ k

def statement : Prop :=
  ∀ (a : ℕ → ℝ) (s : ℝ), 0 < s → Summable (fun k : ℕ => |a k| * Real.exp (-s * k)) →
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-s * t) * step a t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * step a t = answer a (Real.exp (-s)) / s

end TAOCP.S1_2_9.Ex13
