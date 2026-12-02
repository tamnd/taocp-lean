/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_3

/-!
# Exercise 6.3-8 [20]

Algorithm D keeps a shifted copy of the argument to pick the branch. Drop the copy, shift the argument itself at each level, and compare the shifted argument with the stored key, so that a node stores the unused bits of its key (`Dst.searchS`, `Dst.insS`). The statement says that for keys of the same length `n`, a tree built by insertions of this kind finds exactly the keys that were inserted.

Kind: K2.
-/

namespace TAOCP.S6_3.Ex8

open TAOCP.S6_3

def statement : Prop :=
  ∀ (n : ℕ) (l : List (List Bool)), (∀ k ∈ l, k.length = n) →
    ∀ k : List Bool, k.length = n →
      (Dst.searchS (l.foldl Dst.insS Dst.nil) k = true ↔ k ∈ l)

end TAOCP.S6_3.Ex8
