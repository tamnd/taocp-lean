/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Exercise 5.3.1-13 [M28]

Let `F n` be the number of comparisons of merge insertion, given by the recurrence of the section, and let `w k` be the sum of the first `k` terms of the sequence `t 0 = 1`, `t k = 2^k - t (k - 1)`. Prove that `F n - F (n - 1) = k` if and only if `w k < n ≤ w (k + 1)`. The statement is written for `n + 1` in place of `n`, so that no subtraction occurs.

Kind: K1.
-/

namespace TAOCP.S5_3_1.Ex13

open TAOCP.S5_3_1

def statement : Prop :=
  ∀ n k : ℕ, F (n + 1) = F n + k ↔ wSeq k < n + 1 ∧ n + 1 ≤ wSeq (k + 1)

end TAOCP.S5_3_1.Ex13
