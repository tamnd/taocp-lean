/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-20 [M22]

To compute `max |a_k - b_k|` for `1 ≤ k ≤ n` when `b_1 ≤ b_2 ≤ ... ≤ b_n`, show that it is enough to compute `max (m_L, m_R)`, where `m_L` is the largest `a_k - b_k` over the left-to-right maxima `a_k` of `a`, and `m_R` is the largest `b_k - a_k` over the right-to-left minima `a_k` of `a`. A left-to-right maximum is a term larger than all terms before it, and a right-to-left minimum is a term smaller than all terms after it. The statement is for real sequences of length `n + 1`, so that the first term and the last term exist. They are always a left-to-right maximum and a right-to-left minimum, so the two sets are not empty.

Kind: K1.
-/

namespace TAOCP.S1_2_10.Ex20

def statement : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ), Monotone b →
    sSup (Set.range fun k => |a k - b k|) =
      max (sSup ((fun k => a k - b k) '' {k | ∀ j, j < k → a j < a k}))
        (sSup ((fun k => b k - a k) '' {k | ∀ j, k < j → a k < a j}))

end TAOCP.S1_2_10.Ex20
