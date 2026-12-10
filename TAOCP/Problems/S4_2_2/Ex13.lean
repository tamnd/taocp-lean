/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-13 [M25]

A machine has only floating point arithmetic, and a routine that computes `u mod 1` exactly.
To test whether an integer `m` is a multiple of an integer `n ≠ 0`, one checks whether
`(m ⊘ n) mod 1 = 0`. Give bounds on `m` and `n` under which this test is correct.

The answer: the test is correct when `0 < |n| < b ^ p` and `|m| ≤ 2 b ^ (p - 1)`. The second
bound is written `b |m| ≤ 2 b ^ p`, to avoid subtracting natural numbers. `u mod 1` is
`Int.fract u`.

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex13

open TAOCP.S4_2_1

def statement : Prop :=
  ∀ b p : ℕ, 1 < b → 1 ≤ p → ∀ m n : ℤ, n ≠ 0 → |n| < (b : ℤ) ^ p →
    (b : ℤ) * |m| ≤ 2 * (b : ℤ) ^ p → (n ∣ m ↔ Int.fract (fdiv b p (m : ℝ) n) = 0)

end TAOCP.S4_2_2.Ex13
