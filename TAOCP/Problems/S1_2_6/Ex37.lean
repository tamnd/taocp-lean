/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-37 [M10]

Deduce the sum of every other entry of a row, `C(n, 0) + C(n, 2) + C(n, 4) + ...`. The answer is `2 ^ (n - 1)` for `n ≥ 1` and `1` for `n = 0`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex37

/-- The sum of the entries of even position in row `n`. -/
def answer : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ n

def statement : Prop :=
  ∀ n : ℕ, ∑ᶠ k : ℤ, binom (n : ℝ) (2 * k) = (answer n : ℝ)

end TAOCP.S1_2_6.Ex37
