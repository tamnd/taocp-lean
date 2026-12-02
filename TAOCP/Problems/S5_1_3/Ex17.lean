/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_3

/-!
# Exercise 5.1.3-17 [M25]

Count the sequences `a₁ a₂ ... a_n` in which each `a_j` is `0` or `1` and exactly `k` runs occur, that is, `k - 1` places have `a_j > a_(j+1)`. The answer is the binomial coefficient `C(n + 1, 2k - 1)`, and the statement says so.

Kind: K3.
-/

namespace TAOCP.S5_1_3.Ex17

open TAOCP.S5_1_3 Finset

/-- The number of words of length `n` over `{0, 1}` with `k - 1` descents is `C(n + 1, 2k - 1)`, for `k ≥ 1`. -/
def statement : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    #(univ.filter fun w : Fin n → Fin 2 => des w = k - 1) = Nat.choose (n + 1) (2 * k - 1)

end TAOCP.S5_1_3.Ex17
