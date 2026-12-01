/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-48 [M25]

Show that `∑_k C(n, k) (-1) ^ k / (k + x) = n! / (x (x + 1) ... (x + n)) = 1 / (x C(n + x, n))`, if the denominators are not zero. The sum is over all integers `k`, and only `0 ≤ k ≤ n` contribute. The hypothesis is that `x + k ≠ 0` for `0 ≤ k ≤ n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex48

def statement : Prop :=
  ∀ (n : ℕ) (x : ℝ), (∀ k : ℕ, k ≤ n → x + k ≠ 0) →
    ∑ᶠ k : ℤ, binom (n : ℝ) k * (-1 : ℝ) ^ k / ((k : ℝ) + x) =
        (n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), (x + j) ∧
      (n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), (x + j) = 1 / (x * binom ((n : ℝ) + x) n)

end TAOCP.S1_2_6.Ex48
