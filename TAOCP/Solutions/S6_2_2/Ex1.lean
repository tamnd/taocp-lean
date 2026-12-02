/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_2.Ex1

/-!
# Exercise 6.2.2-1: a solution

The functions `search` and `insert` of the section are defined by cases on the tree, and the case of the empty tree is the first one. So the claim holds by computation.
-/

namespace TAOCP.S6_2_2.Ex1

theorem solved : statement := fun _ => ⟨rfl, rfl⟩

end TAOCP.S6_2_2.Ex1
