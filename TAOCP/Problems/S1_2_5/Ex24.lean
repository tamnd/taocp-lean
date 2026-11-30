/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-24 [HM21]

Prove the inequalities `n^n / e^(n-1) ≤ n! ≤ n^(n+1) / e^(n-1)` for integers `n ≥ 1`. The hint is `1 + x ≤ e^x`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex24

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) ^ n / Real.exp ((n : ℝ) - 1) ≤ (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤ (n : ℝ) ^ (n + 1) / Real.exp ((n : ℝ) - 1)

end TAOCP.S1_2_5.Ex24
