/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_1

/-!
# Exercise 6.1-10 [M20]

The best arrangement of the records of a sequential table puts the probabilities in decreasing order. What is the worst arrangement, and how does its mean number of comparisons relate to the best? The worst arrangement is the reversed one, and its mean is `N + 1` minus the best mean. The statement takes decreasing probabilities `p` that add up to `1`, and says that every arrangement costs at most the reversed arrangement, whose cost is `N + 1` minus the cost of `p`.

Kind: K3.
-/

namespace TAOCP.S6_1.Ex10

def statement : Prop :=
  ∀ (N : ℕ) (p : Fin N → ℚ), Antitone p → ∑ i, p i = 1 →
    (∀ σ : Equiv.Perm (Fin N),
      TAOCP.S6_1.expCost (p ∘ σ) ≤ TAOCP.S6_1.expCost (p ∘ Fin.rev)) ∧
    TAOCP.S6_1.expCost (p ∘ Fin.rev) = N + 1 - TAOCP.S6_1.expCost p

end TAOCP.S6_1.Ex10
