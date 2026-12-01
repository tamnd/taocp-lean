/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-21 [M05]

Both sides of Eq. (25) are polynomials in `s`, so why is the equation not an identity in `s`? The left side has degree at most `n` in `s` and the right side has degree `m + n + 1`, so they are different polynomials, even though they agree at the `n + 1` points `s = 0, 1, ..., n`. The statement says that for all naturals `r`, `m` and `n`, Eq. (25) holds for every integer `s` with `0 ≤ s ≤ n`, and yet it fails for some real `s`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex21

def statement : Prop :=
  ∀ r m n : ℕ,
    (∀ s : ℕ, s ≤ n →
      ∑ k ∈ Finset.range (r + 1),
          TAOCP.binom ((r : ℝ) - k) (m : ℤ) * TAOCP.binom ((s : ℝ) + k) (n : ℤ) =
        TAOCP.binom ((r : ℝ) + s + 1) ((m : ℤ) + n + 1)) ∧
    ¬ ∀ s : ℝ,
      ∑ k ∈ Finset.range (r + 1),
          TAOCP.binom ((r : ℝ) - k) (m : ℤ) * TAOCP.binom (s + k) (n : ℤ) =
        TAOCP.binom ((r : ℝ) + s + 1) ((m : ℤ) + n + 1)

end TAOCP.S1_2_6.Ex21
