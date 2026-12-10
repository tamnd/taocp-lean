/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-13 [M25]

In the spirit of exercise 9, which builds Steiner triple systems on `3 ^ n` objects, the exercise asks for quadruple systems on `v = 4 ^ n` objects: sets of four objects such that every pair of distinct objects lies in exactly one of them.

The statement is their existence for every `n`, with `IsSteiner` of the section file. One construction takes the lines of the affine space of dimension `n` over the field of four elements.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex13

open Finset

def statement : Prop :=
  ∀ n : ℕ, ∃ B : Finset (Finset (Fin (4 ^ n))), IsSteiner univ B 4

end TAOCP.S6_5.Ex13
