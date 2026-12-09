/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_4_3

/-!
# Exercise 5.4.3-5 [20]

Prove the law of the six-tape cascade numbers: the sum of the products of the counts of level `k` and of level `n - k`, taken tape by tape over the five tapes, is the count `a_n` on the first tape of level `n`. The law holds for `0 ≤ k ≤ n`, so the subtraction `n - k` cannot truncate.

Kind: K1.
-/

namespace TAOCP.S5_4_3.Ex5

open TAOCP.S5_4_3 in
def statement : Prop :=
  ∀ n k : ℕ, k ≤ n →
    cdist 5 k 0 * cdist 5 (n - k) 0 + cdist 5 k 1 * cdist 5 (n - k) 1
      + cdist 5 k 2 * cdist 5 (n - k) 2 + cdist 5 k 3 * cdist 5 (n - k) 3
      + cdist 5 k 4 * cdist 5 (n - k) 4 = cdist 5 n 0

end TAOCP.S5_4_3.Ex5
