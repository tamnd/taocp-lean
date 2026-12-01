/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-62 [M23]

Prove the identity `∑_k (-1) ^ k C(l + m, l + k) C(m + n, m + k) C(n + l, n + k) = (l + m + n)! / (l! m! n!)`, for natural `l`, `m`, `n`. The sum is over all integers `k`, and only finitely many terms are not zero.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex62

def statement : Prop :=
  ∀ l m n : ℕ,
    ∑ᶠ k : ℤ, (-1 : ℝ) ^ k * binom ((l : ℝ) + m) ((l : ℤ) + k) * binom ((m : ℝ) + n) ((m : ℤ) + k) *
        binom ((n : ℝ) + l) ((n : ℤ) + k) =
      ((l + m + n).factorial : ℝ) / ((l.factorial : ℝ) * m.factorial * n.factorial)

end TAOCP.S1_2_6.Ex62
