/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-30 [M24]

Example 3 asks for the value of `∑ C(n + k, m + 2 k) C(2 k, k) (-1) ^ k / (k + 1)`, the sum over all integers `k`. The exercise asks for a shorter derivation than the text's, by Eq. (26). That derivation gives the value `C(n - 1, n - m)`, and it is valid for every natural `n` and every integer `m`. For positive `m` and `n` this is the text's answer `C(n - 1, m - 1)`, but for `n = 0` only `C(n - 1, n - m)` is right. The formal core is this value of the sum. Only the terms with `0 ≤ k ≤ n - m` are nonzero, and the term with `k = -1` is zero because `C(-2, -1) = 0`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex30

noncomputable def answer (m : ℤ) (n : ℕ) : ℝ := TAOCP.binom ((n : ℝ) - 1) ((n : ℤ) - m)

def statement : Prop :=
  ∀ (m : ℤ) (n : ℕ),
    ∑ᶠ k : ℤ, TAOCP.binom ((n : ℝ) + k) (m + 2 * k) * TAOCP.binom ((2 * k : ℤ) : ℝ) k *
        ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) = answer m n

end TAOCP.S1_2_6.Ex30
