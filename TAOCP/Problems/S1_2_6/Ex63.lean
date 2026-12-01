/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-63 [M30]

For integers `l`, `m`, `n` with `n ≥ 0`, and real `r` and `s`, prove `∑_{j,k} (-1) ^ (j + k) C(j + k, k + l) C(r, j) C(n, k) C(s + n - j - k, m - j) = (-1) ^ l C(n + r, n + l) C(s - r, m - n - l)`. The sums over `j` and `k` run over all integers, and only finitely many terms are not zero.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex63

def statement : Prop :=
  ∀ (l m : ℤ) (n : ℕ) (r s : ℝ),
    ∑ᶠ j : ℤ, ∑ᶠ k : ℤ,
        (-1 : ℝ) ^ (j + k) * binom ((j : ℝ) + k) (k + l) * binom r j * binom (n : ℝ) k *
          binom (s + n - j - k) (m - j) =
      (-1 : ℝ) ^ l * binom ((n : ℝ) + r) (n + l) * binom (s - r) (m - n - l)

end TAOCP.S1_2_6.Ex63
