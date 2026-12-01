/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-18 [M25]

For positive integers `n` and `r` find simple formulas for (a) the sum of `k_1 k_2 ... k_r` over `1 ≤ k_1 < k_2 < ... < k_r ≤ n`, and (b) the same sum over `1 ≤ k_1 ≤ k_2 ≤ ... ≤ k_r ≤ n`. The answers are the Stirling numbers `[n + 1, n + 1 - r]` of the first kind for (a) and `{n + r, n}` of the second kind for (b). The statement is for all natural `n` and `r`. A nondecreasing sequence is a multiset of size `r`.

Kind: K3.
-/

namespace TAOCP.S1_2_9.Ex18

/-- The answer to (a). For `r > n` the subtraction truncates to `0` and `[n + 1, 0] = 0`, which is the value of the empty sum. -/
def answerA (n r : ℕ) : ℕ := stirling1 (n + 1) (n + 1 - r)

/-- The answer to (b). -/
def answerB (n r : ℕ) : ℕ := stirling2 (n + r) n

def statement : Prop :=
  ∀ n r : ℕ,
    ∑ t ∈ (Finset.Icc 1 n).powersetCard r, ∏ k ∈ t, k = answerA n r ∧
    ∑ m ∈ (Finset.Icc 1 n).sym r, m.1.prod = answerB n r

end TAOCP.S1_2_9.Ex18
