/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_4

/-!
# Exercise 4.2.4-6 [25]

A word of `n + 1` bits can hold a binary floating point number with `p` fraction bits, or a
hexadecimal one with `p + 2` fraction bits and the same range. A normalized hexadecimal fraction
may start with up to three zero bits. Under the logarithmic law in base `16`, find the probability
of exactly `k` leading zero bits for `k = 0, 1, 2, 3`, that is, of
`(1 / 2) ^ (k + 1) ≤ f < (1 / 2) ^ k` for `f = TAOCP.S4_2_4.frac 16 x`. Each has probability
`1 / 4`. The exercise also asks to compare the two radices; that discussion is not formalized.

Kind: K7.
-/

namespace TAOCP.S4_2_4.Ex6

open MeasureTheory

def statement : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsLogLaw 16 μ →
    ∀ k : ℕ, k < 4 →
      μ.real {x | (1 / 2 : ℝ) ^ (k + 1) ≤ frac 16 x ∧ frac 16 x < (1 / 2) ^ k} = 1 / 4

end TAOCP.S4_2_4.Ex6
