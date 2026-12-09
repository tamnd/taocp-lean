/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-2 [10]

How should the serial test be extended from pairs to triples, quadruples and longer tuples? The answer is to cut the sequence into disjoint blocks of `t` values and count how often each of the `d ^ t` possible blocks occurs, each category having probability `1 / d ^ t`. The statement gives the facts behind this for a sequence of `n t` values in a finite type with `d` elements: every choice of the `n` blocks comes from exactly one sequence, so the blocks are independent, and each block equals a given `t`-tuple in `d ^ (n t) / d ^ t` sequences, written as a product.

Kind: K1.
-/

open Finset

namespace TAOCP.S3_3_2.Ex2

def statement : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (n t : ℕ),
    (∀ c : Fin n → Fin t → α,
      (univ.filter fun y : Fin (n * t) → α => blocks y = c).card = 1) ∧
    ∀ (j : Fin n) (x : Fin t → α),
      (univ.filter fun y : Fin (n * t) → α => blocks y j = x).card * Fintype.card α ^ t =
        Fintype.card α ^ (n * t)

end TAOCP.S3_3_2.Ex2
