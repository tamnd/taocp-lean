/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-30 [M24]

Example 3 asks for the value of `∑ C(n + k, m + 2 k) C(2 k, k) (-1) ^ k / (k + 1)` for positive integers `m` and `n`, with the sum over all integers `k`. The exercise asks for a shorter derivation than the text's, by Eq. (26). The formal core is the value of the sum, `C(n - 1, m - 1)`. Only the terms with `0 ≤ k ≤ n` are nonzero.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex30

noncomputable def answer (m n : ℕ) : ℚ := TAOCP.binom ((n : ℚ) - 1) ((m : ℤ) - 1)

def statement : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∑ᶠ k : ℤ, TAOCP.binom ((n : ℚ) + k) ((m : ℤ) + 2 * k) * TAOCP.binom ((2 * k : ℤ) : ℚ) k *
        ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) = answer m n

end TAOCP.S1_2_6.Ex30
