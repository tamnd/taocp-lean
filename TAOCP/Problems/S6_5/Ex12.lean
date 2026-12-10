/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-12 [M23]

A complemented quadruple system of order `v` arranges `2 v` objects `x_1, ..., x_v` and their complements into quadruples so that every pair lies in exactly one quadruple, except the pairs of an object and its complement, which lie in none. The exercise asks for such a system of order `7`.

The statement is its existence, with `IsComplemented` of the section file. One answer is the set of translates of `{0, 1, 9, 11}` modulo `14`, where `j` and `j + 7` are complements.

Kind: K3.
-/

namespace TAOCP.S6_5.Ex12

def statement : Prop :=
  ∃ B : Finset (Finset (Fin 7 × Bool)), IsComplemented 7 B 4

end TAOCP.S6_5.Ex12
