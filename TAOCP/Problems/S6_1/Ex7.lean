/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_1

/-!
# Exercise 6.1-7 [M20]

The records of a table are wanted with the binary probabilities `1/2, 1/4, ..., 2^(-n), 2^(-n)`, the last two being equal, and the table has `n + 1` records. What is the mean number of comparisons of a successful sequential search? The answer is `2 - 2^(-n)`, which is `2 - 2^(1 - N)` for `N = n + 1` records.

Kind: K3.
-/

namespace TAOCP.S6_1.Ex7

def statement : Prop :=
  ∀ n : ℕ,
    TAOCP.S6_1.expCost
        (fun i : Fin (n + 1) => if (i : ℕ) < n then (1 / 2 : ℚ) ^ ((i : ℕ) + 1) else (1 / 2) ^ n) =
      2 - (1 / 2) ^ n

end TAOCP.S6_1.Ex7
