/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_2.Ex15

/-!
# Exercise 6.2.2-15: a solution

The `72` cases are listed and the shapes are counted by evaluation in the kernel.
-/

namespace TAOCP.S6_2_2.Ex15

open TAOCP.S6_2_2 BTree

theorem solved : statement := by
  unfold statement
  decide +kernel

end TAOCP.S6_2_2.Ex15
