/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_3

/-!
# Exercise 3.3.3-3 [M23]

A result of N. J. Fine: for every real `x` and every `n ≥ 0`, the sum of the sawtooth values `((2^k x + 1/2))` over `0 ≤ k < n` has absolute value less than `1`.

Kind: K1.
-/

open Finset

namespace TAOCP.S3_3_3.Ex3

open TAOCP.S3_3_3

def statement : Prop :=
  ∀ (x : ℝ) (n : ℕ), |∑ k ∈ range n, saw (2 ^ k * x + 1 / 2)| < 1

end TAOCP.S3_3_3.Ex3
