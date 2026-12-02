/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_2

/-!
# Exercise 6.2.2-7 [25]

After `n` keys are inserted into the empty tree in random order, what is the mean number of comparisons that Algorithm T makes to find the `m`-th largest key? The answer is `H_m + H_{n+1-m} - 1`. The statement is for the keys `0, ..., n - 1` and all `n!` orders: the total number of comparisons of the search for the `m`-th largest key, `n - m`, over all the orders is `n!` times the answer.

Kind: K3.
-/

namespace TAOCP.S6_2_2.Ex7

open TAOCP.S6_2_2 BTree

open scoped Nat

/-- The subtractions `n - m` and `n + 1 - m` do not truncate, because `m ≤ n`. -/
def statement : Prop :=
  ∀ n m : ℕ, 1 ≤ m → m ≤ n →
    (∑ σ ∈ orders n, ((ofList σ).cost (n - m) : ℚ)) =
      n ! * (harmonic m + harmonic (n + 1 - m) - 1)

end TAOCP.S6_2_2.Ex7
