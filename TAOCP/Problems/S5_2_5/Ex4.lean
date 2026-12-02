/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_5

/-!
# Exercise 5.2.5-4 [23]

Algorithm R keeps the piles as queues. Replace the queues by stacks, each read from its top, so that the pile of a digit holds its records in the reverse of their order of arrival. Show that the piles can be hooked together in an order that makes this a valid sorting method. The order in the model `TAOCP.S5_2_5.stackRadix` is increasing on the last pass, decreasing on the pass before it, and so on in alternation. The statement is that for every radix `M > 0`, every number of passes `p` and every list of records with keys below `M ^ p`, the result is a permutation of the input and its keys are in increasing order. The question of whether this is simpler or faster is not a statement and is left out.

Kind: K5.
-/

namespace TAOCP.S5_2_5.Ex4

def statement : Prop :=
  ∀ (M p : ℕ), 0 < M → ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1 < M ^ p) →
    (TAOCP.S5_2_5.stackRadix M Prod.fst l p true).Perm l ∧
      TAOCP.S5_2_1.KSorted Prod.fst (TAOCP.S5_2_5.stackRadix M Prod.fst l p true)

end TAOCP.S5_2_5.Ex4
