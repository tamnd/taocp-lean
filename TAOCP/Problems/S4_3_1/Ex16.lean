/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_3_1

/-!
# Exercise 4.3.1-16 [20]

Short division: divide a nonnegative number of `n` radix-`b` digits by a single digit `v` with `0 < v < b`, from the top digit down, carrying the remainder along. The statement says that the quotient has `n` digits in range, that the remainder is below `v`, and that the number equals the quotient times `v` plus the remainder.

Kind: K3.
-/

namespace TAOCP.S4_3_1.Ex16

open TAOCP.S4_3_1

def statement : Prop :=
  ∀ (b v : ℕ), 0 < v → v < b → ∀ u : List ℕ, Digits b u →
    (divShort b v u).1.length = u.length ∧ Digits b (divShort b v u).1 ∧
      (divShort b v u).2 < v ∧
      val b u = val b (divShort b v u).1 * v + (divShort b v u).2

end TAOCP.S4_3_1.Ex16
