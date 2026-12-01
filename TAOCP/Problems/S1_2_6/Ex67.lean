/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-67 [M20]

Prove the upper bound `C(n, k) ≤ (n e / k) ^ k` for `n ≥ k ≥ 0`. For `k = 0` both sides are `1`, with `0 ^ 0 = 1`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex67

def statement : Prop :=
  ∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ ((n : ℝ) * Real.exp 1 / k) ^ k

end TAOCP.S1_2_6.Ex67
