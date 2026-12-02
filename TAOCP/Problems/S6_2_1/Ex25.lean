/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-25 [M25]

A binary tree has `aₖ` internal and `bₖ` external nodes on level `k`, with the root on level `0`. Let `A(z)` and `B(z)` be the generating functions of the two sequences. (a) What simple relation holds between them? (b) A successful search has the distribution with generating function `z A(z) / N` and an unsuccessful search `B(z) / (N + 1)`. How do the two variances compare? The statement says that `B = 1 + (2 z - 1) A` for every tree, and that for a tree with `N > 0` internal nodes the variance `var g` of the successful search equals `(N + 1) / N * var h - (N + 1) / N² * (mean h)² + 2`, where `h` is the unsuccessful distribution. The levels are given as lists of depths in `TAOCP.S6_2_1.BT`, and the distribution `g` is the list of depths plus one.

Kind: K3 for each part.
-/

namespace TAOCP.S6_2_1.Ex25

def statement : Prop :=
  (∀ t : BT, t.B = 1 + (2 * Polynomial.X - 1) * t.A) ∧
    ∀ t : BT, 0 < t.size →
      var (succDepths t) = ((t.size : ℚ) + 1) / t.size * var (BT.extDepths t) -
        ((t.size : ℚ) + 1) / (t.size : ℚ) ^ 2 * mean (BT.extDepths t) ^ 2 + 2

end TAOCP.S6_2_1.Ex25
