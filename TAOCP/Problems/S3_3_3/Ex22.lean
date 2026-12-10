/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 3.3.3-22 [M22]

The real-number analogue of Theorem P. Let `a` be an integer, `0 ≤ θ < 1` and `s(x) = {a x + θ}`. For `x` uniform in `[0, 1)`, what is the probability that `s(x) < x`? The answer is `1/2`. It holds for every `a` other than `0` and `1`: for `a = 0` the probability is `1 - θ`, and for `a = 1` it is `θ`, so the statement leaves out these two values.

Kind: K3.
-/

open MeasureTheory

namespace TAOCP.S3_3_3.Ex22

noncomputable def answer : ℝ := 1 / 2

def statement : Prop :=
  ∀ (a : ℤ) (θ : ℝ), a ≠ 0 → a ≠ 1 → 0 ≤ θ → θ < 1 →
    (volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ Int.fract (a * x + θ) < x}).toReal = answer

end TAOCP.S3_3_3.Ex22
