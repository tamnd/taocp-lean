/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-11 [M25]

A complemented triple system of order `v` arranges `2 v` objects `x_1, ..., x_v` and their complements into triples so that every pair lies in exactly one triple, except the `v` pairs of an object and its complement, which lie in none. The exercise asks to prove that such a system exists for every `v ≥ 0` that is not of the form `3 k + 2`.

The objects are `Fin v × Bool`, the second component telling whether the object is complemented, and `IsComplemented v B 3` of the section file says that `B` is such a system. The section file checks a system of order `3` as `cts_three`.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex11

def statement : Prop :=
  ∀ v : ℕ, v % 3 ≠ 2 → ∃ B : Finset (Finset (Fin v × Bool)), IsComplemented v B 3

end TAOCP.S6_5.Ex11
