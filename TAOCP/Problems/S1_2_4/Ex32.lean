/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-32 [M18]

Prove that the sum over `d ∣ n` and `c ∣ d` of `f(c, d)` is the sum over `c ∣ n` and `d ∣ n/c` of `f(c, c d)`, for any function `f`. The statement takes `n > 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex32

def statement : Prop :=
  ∀ (f : ℕ → ℕ → ℝ) (n : ℕ), 0 < n →
    ∑ d ∈ n.divisors, ∑ c ∈ d.divisors, f c d = ∑ c ∈ n.divisors, ∑ d ∈ (n / c).divisors, f c (c * d)

end TAOCP.S1_2_4.Ex32
