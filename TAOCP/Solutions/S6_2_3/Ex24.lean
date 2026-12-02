/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_2_3.Ex24

namespace TAOCP.S6_2_3.Ex24

open TAOCP.S6_2_3 TAOCP.S6_2_3.BTree

theorem solved : statement := fun t ht => by
  obtain ⟨n, rfl⟩ := eq_perfect_of_weightBalanced2 t ht
  exact ⟨n, rfl, weight_perfect n⟩

end TAOCP.S6_2_3.Ex24
