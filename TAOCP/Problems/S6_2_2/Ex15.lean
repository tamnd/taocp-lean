/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_2

/-!
# Exercise 6.2.2-15 [23]

Take a permutation `a₁ a₂ a₃ a₄` of `1, 2, 3, 4` and one of the places `j = 1, 2, 3`. Insert `a₁, a₂, a₃` into the empty tree by Algorithm T, delete `a_j` by Algorithm D, and insert `a₄` by Algorithm T. Of the `4! * 3 = 72` cases, how many give each of the five shapes I to V of Eq. (13)? The statement is the list of the five counts, `11, 13, 25, 11, 12`.

Kind: K1.
-/

namespace TAOCP.S6_2_2.Ex15

open TAOCP.S6_2_2 BTree

def statement : Prop :=
  [knottCount shapeI, knottCount shapeII, knottCount shapeIII, knottCount shapeIV,
    knottCount shapeV] = [11, 13, 25, 11, 12]

end TAOCP.S6_2_2.Ex15
