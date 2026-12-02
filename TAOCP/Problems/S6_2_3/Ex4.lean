/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_3

/-!
# Exercise 6.2.3-4 [M22]

Is it true that, among all balanced trees with the same number of internal nodes as the Fibonacci tree of order `k`, the Fibonacci tree has the greatest internal path length? The answer is no, and the statement is the denial of the claim. The Fibonacci tree of height `n` (order `n + 1`) is `fibTree n`, and the claim ranges over all heights `n` and all balanced trees of the same size. The first failure has 20 nodes and height 6.

Kind: K2.
-/

namespace TAOCP.S6_2_3.Ex4

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

def statement : Prop :=
  ¬ ∀ n : ℕ, ∀ t : BTree Unit, IsBalanced t → size t = size (fibTree n) →
    ipl t ≤ ipl (fibTree n)

end TAOCP.S6_2_3.Ex4
