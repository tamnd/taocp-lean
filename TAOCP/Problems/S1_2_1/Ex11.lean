/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-11 [M30]

Find and prove a simple formula for the alternating sum of the terms `(2k+1)³ / ((2k+1)⁴ + 4)` for `k = 0, 1, ..., n`, where the term for `k` has the sign `(-1)^k`.

Kind: K3.
-/

namespace TAOCP.S1_2_1.Ex11

def answer (n : ℕ) : ℚ := (-1) ^ n * (n + 1) / (4 * (n + 1) ^ 2 + 1)

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k * (2 * k + 1) ^ 3 / ((2 * k + 1) ^ 4 + 4) = answer n

end TAOCP.S1_2_1.Ex11
