/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-19 [M21]

A term `a_k` of a sequence is a left-to-right maximum when `a_k > a_j` for all `j < k`. Let `a` be a permutation of `1, ..., n` and `b` its inverse, so that `a_k = l` exactly when `b_l = k`. Show that `a_k` is a left-to-right maximum of `a` exactly when `k` is a right-to-left minimum of `b`, that is, when `k < b_j` for every `j` after the place `l = a_k` where `k` stands in `b`. The statement uses the places `0, ..., n - 1` in place of `1, ..., n`.

Kind: K1.
-/

namespace TAOCP.S1_2_10.Ex19

def statement : Prop :=
  ∀ (n : ℕ) (a : Equiv.Perm (Fin n)) (k : Fin n),
    (∀ j, j < k → a j < a k) ↔ (∀ j, a k < j → k < a.symm j)

end TAOCP.S1_2_10.Ex19
